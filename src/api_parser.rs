// IDL parser. The IDL has one way to define a type (a prefix-free real
// struct/enum/handle) and one way to define an API (an `api <Domain>`
// direct-function block).

// Not every field and helper of the model is consumed yet; suppress dead-code
// noise rather than amputate the model.
#![allow(dead_code)]

use heck::{ToShoutySnakeCase, ToSnakeCase};
use pest::iterators::Pair;
use pest::Parser;
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::Read;
use std::path::Path;

const _GRAMMAR: &str = include_str!("api.pest");

/// Primitive scalar type names the IDL understands directly. char maps to C
/// char, not a fixed-width int; usize/isize to C size_t/ptrdiff_t.
const PRIMITIVE_TYPES: &[&str] = &[
    "void", "char", "i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64", "bool", "f32", "f64",
    "usize", "isize",
];

#[derive(PartialEq, Debug, Clone, Copy)]
pub enum VariableType {
    None,
    /// The self receiver of a method.
    SelfType,
    Enum,
    /// Struct / other named type.
    Regular,
    Str,
    Primitive,
    Reference,
}

#[derive(PartialEq, Debug, Clone, Default)]
pub enum ArrayType {
    /// Unsized array (pointer + length)
    #[default]
    Unsized,
    SizedArray(String),
}

/// One field / argument: name, type, and modifier flags.
#[derive(Debug, Clone)]
pub struct Variable {
    pub doc_comments: Vec<String>,
    pub def_file: String,
    pub name: String,
    pub vtype: VariableType,
    pub type_name: String,
    pub default_value: String,
    pub enum_type: EnumType,
    pub array: Option<ArrayType>,
    pub optional: bool,
    pub pointer: bool,
    pub const_pointer: bool,
    pub is_handle_type: bool,
    pub is_empty_struct: bool,
    /// true when this value's type is an extern opaque dependency: a
    /// pointer-only external type the generated code names verbatim (no Fl
    /// prefix) and never lays out by value. Set in [`second_pass`].
    pub is_extern_opaque: bool,
    /// The `#[view(<path>)]` on this value's extern opaque type, when it has
    /// one: the safe reference a consume-side wrapper takes. Set in
    /// [`second_pass`].
    pub opaque_view: Option<String>,
    /// true when this value's type is a `callback <Name>` construct - a named
    /// function-pointer typedef, not a by-value data struct. It crosses the API as
    /// the typedef itself (FlAppFrameFn). Set in [`second_pass`].
    pub is_callback: bool,
    /// Some when this field is an anonymous union { ... }. Holds the union's
    /// variant fields; name is the union field's name and type_name is unused.
    pub union_variants: Option<Vec<Variable>>,
    /// Some when this field is a tagged union (`union(<tag field>) { ... }`): the
    /// name of the sibling enum field that says which arm is live.
    pub union_tag: Option<String>,
    /// `[tag(<Variant>, ...)]` on a union arm: the tag enum's variants this arm
    /// carries the payload of. Empty on every other value.
    pub tags: Vec<String>,
    /// Some(T) when this api arg carries a `[slice(T)]` / `[slice_mut(T)]` marker:
    /// it is the data pointer of a (pointer, count) pair, and the Rust façade
    /// collapses it and the immediately-following count arg into a single `&[T]` /
    /// `&mut [T]` parameter. The arg keeps its raw pointer + count C / sys crossing;
    /// the marker steers the façade only.
    pub slice_elem: Option<String>,
    /// true for `[slice_mut(T)]` (a caller-writable `&mut [T]` out-buffer); false
    /// for the read-only `[slice(T)]`. Only meaningful when slice_elem is Some.
    pub slice_mut: bool,
    /// Some((T, N)) for an `[array(T, N)]` api arg: a `*const T` the callee reads
    /// exactly N of. The façade takes `&[T; N]`; the raw pointer C / sys crossing
    /// is unchanged.
    pub array_param: Option<(String, String)>,
    /// true when this api arg carries a bare `[transfer]` marker (service-consume
    /// wrapper): its owning newtype is moved into the callee (the wrapper hands C the
    /// raw pointer and forgets the newtype). The raw pointer crossing is unchanged.
    pub is_transfer: bool,
    /// Some when this value's type is a `#[attributes(Mirror)]` config struct:
    /// where its safe twin lives. The Rust façade takes the twin and lowers it at
    /// the call; the raw C / sys crossing is unchanged. Set in [`second_pass`].
    pub mirror: Option<MirrorRef>,
    /// True when this value's type is a struct carrying `#[attributes(Default)]`.
    /// Set in [`second_pass`].
    pub has_default: bool,
    /// `[from(<host name>)]`: the paired host field is named this instead of name.
    pub from_host: Option<String>,
    /// `[with(<helper path>)]`: a hand-written host helper marshals this field whole.
    pub with_helper: Option<String>,
    /// `[read_with(<helper path>)]`: the consume side reads this field through a
    /// hand-written helper instead of copying it.
    pub read_with: Option<String>,
    /// `[fixed(<value>)]`: the field has no host counterpart; every publish writes
    /// this value. The consume side still reads it.
    pub fixed: Option<String>,
}

/// The pairing annotations that precede one field, collected as they are parsed.
#[derive(Default)]
struct FieldAttrs {
    from_host: Option<String>,
    with_helper: Option<String>,
    read_with: Option<String>,
    fixed: Option<String>,
    label: Option<String>,
    reserved: bool,
}

impl FieldAttrs {
    /// Take one annotation. A repeat is refused rather than silently keeping the
    /// last of them.
    fn absorb(&mut self, rule: Pair<Rule>) {
        let text = rule.as_str().to_owned();
        if rule.as_rule() == Rule::reserved_attr {
            assert!(
                !self.reserved,
                "api_gen: one `{}` per field, and this one repeats it",
                text
            );
            self.reserved = true;
            return;
        }
        let (slot, value) = match rule.as_rule() {
            Rule::from_attr => (
                &mut self.from_host,
                ApiParser::first_child_str(rule, Rule::name),
            ),
            Rule::with_attr => (
                &mut self.with_helper,
                ApiParser::first_child_str(rule, Rule::path),
            ),
            Rule::read_with_attr => (
                &mut self.read_with,
                ApiParser::first_child_str(rule, Rule::path),
            ),
            Rule::fixed_attr => (
                &mut self.fixed,
                ApiParser::first_child_str(rule, Rule::name),
            ),
            Rule::label_attr => (
                &mut self.label,
                ApiParser::first_child_str(rule, Rule::label_text),
            ),
            other => unreachable!("not a field annotation: {:?}", other),
        };
        assert!(
            slot.is_none(),
            "api_gen: one `{}` per field, and this one repeats it",
            text
        );
        *slot = value;
    }
}

/// The host type a def type pairs with: `#[view(<path>)]`, plus the enum-only
/// `fallback = <variant>` arm a wrong value decodes to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ViewSpec {
    pub path: String,
    pub fallback: Option<String>,
}

/// The safe twin of a `#[attributes(Mirror)]` struct, as a referring value sees it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirrorRef {
    /// Façade module the twin is emitted into - the defining def's base filename.
    pub module: String,
    /// Whether the twin carries a borrow parameter (it has a &str, `Option<&T>`,
    /// or `Option<&mut Facade>` field, directly or transitively), so a referring
    /// signature spells it `Name<'_>`.
    pub lifetime: bool,
    /// Whether the twin contains an `Option<&mut Facade>` RAII handle field,
    /// directly or transitively (so it omits `Copy`/`Clone` and cannot cross a
    /// `[retained]` slot).
    pub has_mut_handle: bool,
}

impl Default for Variable {
    fn default() -> Self {
        Variable {
            name: String::new(),
            doc_comments: Vec::new(),
            def_file: String::new(),
            vtype: VariableType::None,
            type_name: String::new(),
            enum_type: EnumType::Regular,
            default_value: String::new(),
            array: None,
            optional: false,
            pointer: false,
            const_pointer: false,
            is_handle_type: false,
            is_empty_struct: false,
            is_extern_opaque: false,
            opaque_view: None,
            is_callback: false,
            union_variants: None,
            union_tag: None,
            tags: Vec::new(),
            slice_elem: None,
            slice_mut: false,
            array_param: None,
            is_transfer: false,
            mirror: None,
            has_default: false,
            from_host: None,
            with_helper: None,
            read_with: None,
            fixed: None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum FunctionType {
    /// Method with a self receiver.
    Regular,
    /// Free function.
    Static,
    /// Manually implemented - api_gen emits only the declaration.
    Manual,
}

/// Which frame-thread guard a `#[frame_context(...)]` block or `[frame(...)]` slot
/// requests on its generated Rust façade forwarders.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameGuardKind {
    /// Bare `#[frame_context]` / `[frame]`: uses `Config::facade_frame_guard`.
    Default,
    /// `#[frame_context(open_frame)]` / `[frame(open_frame)]`: uses
    /// `Config::facade_open_frame_guard`.
    OpenFrame,
    /// `#[frame_context(live_context)]` / `[frame(live_context)]`: uses
    /// `Config::facade_live_context_guard`.
    LiveContext,
}

#[derive(Debug, Clone)]
pub struct Function {
    pub doc_comments: Vec<String>,
    pub def_file: String,
    pub name: String,
    pub c_name: String,
    pub function_args: Vec<Variable>,
    pub return_val: Option<Variable>,
    pub func_type: FunctionType,
    /// true when the declaration ends in a C varargs marker (...). The body
    /// stays hand-written and the generator emits .. in the fn-pointer slot plus
    /// a call macro.
    pub has_varargs: bool,
    /// `[drop]`: this api slot is the RAII destructor of an opaque-handle domain.
    /// The Rust façade emits it as impl Drop (not an inherent method), and its
    /// sole `*void` arg names the handle every other slot in the block receives.
    /// C / sys output is unaffected.
    pub is_drop: bool,
    /// `[const]`: the generated RAII method takes &self rather than the default
    /// &mut self. Ignored outside the opaque-handle façade.
    pub is_const: bool,
    /// `[rename(<name>)]`: override the emitted Rust method name. The c_name keeps
    /// the original slot name, so C / sys output is unaffected.
    pub rename: Option<String>,
    /// `[rust_doc(<Type::name>)]`: the hand-written Rust item a doc comment
    /// reference to this function names in the Rust façade docs. C output is
    /// unaffected.
    pub rust_doc: Option<String>,
    /// `[scope_begin]`: this api slot opens a thread-local scope. The Rust façade
    /// emits it returning a `<Domain>Scope` guard (or `Option<Guard>` for `-> bool`,
    /// or `(Value, Guard)` for value-returning vtable scopes) whose Drop calls the
    /// paired `[scope_end]` slot, plus a panic-safe closure helper on `#[vtable]`
    /// façades. C / sys output is unaffected.
    pub is_scope_begin: bool,
    /// `[scope_begin(end = <slot>)]`: explicit paired `[scope_end]` slot name
    /// for many-to-one scope pairing. `None` infers the pair by naming convention.
    pub scope_end: Option<String>,
    /// `[scope_end]`: the paired close of a `[scope_begin]` slot. The Rust façade
    /// calls its c_name from the guard's Drop. Legacy unversioned `#[vtable]` and
    /// direct-link façades still emit an explicit close wrapper; versioned
    /// `#[vtable(..., version = N)]` façades omit it. C / sys output is unaffected.
    pub is_scope_end: bool,
    /// `[borrowed]`: the slot's String args lower to a borrowed FlString
    /// pointing straight at the caller's &str rather than the per-frame-arena copy.
    /// Only valid where the callee copies the bytes before returning. A String
    /// return stays a borrowed &str where a wrapper's &self anchors it, and is
    /// an owned copy on the receiverless façade. C / sys output is unaffected.
    pub is_borrowed: bool,
    /// `[c_only]`: every consumer of the slot is C, so the Rust binding and
    /// wrapper are not emitted. C prototype, call macro, and export entry are
    /// unchanged.
    pub is_c_only: bool,
    /// `[retained]`: the callee stores the slot's `*const T` pointer arg past the
    /// call, so the Rust façade must not pass the caller's borrow through. It copies
    /// the value into wrapper-owned static storage and hands C a pointer to that
    /// copy. In the service-consume wrapper the same marker instead demands a
    /// &'static T. C / sys unaffected.
    pub is_retained: bool,
    /// `[transfer(free = <slot>)]` on a slot's return (service-consume wrapper):
    /// the returned pointer's ownership crosses the ABI, so the wrapper emits an
    /// owning newtype whose Drop calls the named destroy slot. transfer_free
    /// holds that slot name. C / sys output is unaffected.
    pub is_transfer: bool,
    /// The destroy slot named by `[transfer(free = <slot>)]`; None for a bare
    /// `[transfer]` (which is a hard-fail on a return - the newtype needs a paired
    /// destroy slot). Only read by the service-consume wrapper emitter.
    pub transfer_free: Option<String>,
    /// `[status]` (service-consume wrapper): the slot's integer/bool status return
    /// maps to `Result<T, FlError>`, a trailing `*mut T` out-param becoming the
    /// Ok value. C / sys output is unaffected.
    pub is_status: bool,
    /// `[thread_safe]` (service-consume wrapper): this slot is safe to call from
    /// any thread. When a whole service is thread-safe the wrapper gains
    /// unsafe impl Send + Sync. C / sys output is unaffected.
    pub is_thread_safe: bool,
    /// `[frame]` / `[frame(open_frame)]` / `[frame(live_context)]`: overrides the block's
    /// `#[frame_context(...)]` guard kind for this slot's façade forwarder.
    pub frame_guard: Option<FrameGuardKind>,
    /// `[since(k)]`: LightWave-style additive vtable version that introduced this slot
    /// (`1 <= k <= version`). Validated monotonically non-decreasing across a versioned
    /// `#[vtable(..., version = N)]` block.
    pub since: Option<u32>,
    /// `from SourceApi::slot ...` projection resolved in [`ApiParser::second_pass`].
    pub projection: Option<ApiProjection>,
    /// Argument names promoted via `[out]` into the projected result struct, in order.
    /// Host trampolines preserve these incoming values in deny/panic/null-ctx fallbacks.
    pub projected_out_args: Vec<String>,
}

#[derive(Debug, Clone)]
pub enum StructProjItem {
    Omit(String),
    Replace(Box<Variable>),
}

#[derive(Debug, Clone)]
pub struct StructProjection {
    pub source: String,
    pub items: Vec<StructProjItem>,
}

#[derive(Debug, Clone)]
pub enum ApiProjArg {
    Out(String),
    Replace(Box<Variable>),
}

#[derive(Debug, Clone)]
pub struct ApiProjection {
    pub source_api: String,
    pub source_fn: String,
    pub args: Vec<ApiProjArg>,
    pub result_struct: Option<String>,
}

impl Default for Function {
    fn default() -> Self {
        Function {
            doc_comments: Vec::new(),
            name: String::new(),
            c_name: String::new(),
            def_file: String::new(),
            function_args: Vec::new(),
            return_val: None,
            func_type: FunctionType::Regular,
            has_varargs: false,
            is_drop: false,
            is_const: false,
            rename: None,
            rust_doc: None,
            is_scope_begin: false,
            scope_end: None,
            is_scope_end: false,
            is_borrowed: false,
            is_c_only: false,
            is_retained: false,
            is_transfer: false,
            transfer_free: None,
            is_status: false,
            is_thread_safe: false,
            frame_guard: None,
            since: None,
            projection: None,
            projected_out_args: Vec::new(),
        }
    }
}

/// Upper bound on LightWave-style `#[vtable(..., version = N)]` numbers so
/// generated `COMPAT_SERVICE_NAMES` lists stay bounded.
const MAX_VTABLE_VERSION: u32 = 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VtableSpec {
    pub service_name: String,
    pub macro_prefix: Option<String>,
    pub version: Option<u32>,
}

impl VtableSpec {
    /// Returns `<id>.v<N>` when `version` is set, else the verbatim `service_name`.
    pub fn full_service_name(&self) -> String {
        match self.version {
            Some(v) => format!("{}.v{}", self.service_name, v),
            None => self.service_name.clone(),
        }
    }
}

/// An `api <Domain> { ... }` block: a domain of free functions (no self) bound
/// to hand-written `fl_<domain>_<fn>` bodies. c_gen emits the direct C prototypes
/// and the call macros that route to them.
#[derive(Debug, Default)]
pub struct Api {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub def_file: String,
    pub functions: Vec<Function>,
    /// `#[attributes(service)]`: this block's slots are named with the domain
    /// already baked in (arena_create), so their raw slot name is the exported
    /// C symbol - c_gen emits the plain prototypes (no `fl_<domain>_` re-prefix, no
    /// convenience macros) and the Rust FFI links them directly. It also gates the
    /// Rust façade off for every slot. false => the ordinary `fl_<domain>_<fn>`
    /// direct path.
    pub is_service: bool,
    /// `#[attributes(service, thread_safe)]`: the whole service is safe to call from
    /// any thread, so the generated wrapper gains unsafe impl Send + Sync. false
    /// => the wrapper is !Send + !Sync unless every generated slot is individually
    /// `[thread_safe]`.
    pub is_thread_safe: bool,
    /// `#[frame_context]` / `#[frame_context(open_frame)]` / `#[frame_context(live_context)]`:
    /// every façade forwarder in this block opens with the matching configured frame guard
    /// unless a slot overrides it with `[frame(...)]`. None => forwarders are unchecked
    /// unless individually marked `[frame(...)]`.
    pub frame_context: Option<FrameGuardKind>,
    /// `#[vtable("<service.id>"[, prefix = "<macro_prefix>"][, version = N])]`: emit a
    /// service function-pointer struct (`void* ctx` + fn ptrs), C call macros, and a safe
    /// Rust wrapper instead of exported direct-link symbols.
    pub vtable: Option<VtableSpec>,
    /// `#[manual]`: suppress Rust façade struct/`Drop`/impl emission for this block while
    /// keeping C headers, linker exports, and raw `sys` bindings unchanged.
    pub is_manual: bool,
}

/// A `callback <Name>(args) -> ret` construct: a named C function-pointer typedef
/// for a fn-pointer used as an argument or struct-field type. c_gen emits
/// `typedef ret (*Fl<Name>)(args);`; rust_gen emits the matching nullable
/// fn-pointer alias. The args are ordinary named variables (no implicit self).
#[derive(Debug, Default, Clone)]
pub struct Callback {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub def_file: String,
    pub function_args: Vec<Variable>,
    pub return_val: Option<Variable>,
}

/// Marks a struct as a handle: an opaque integer the toolkit hands out
/// (`#[handle(u32, invalid = 0xFFFFFFFF)]`). int_type is the underlying integer
/// width (an IDL primitive like u32 / u64); invalid is the sentinel value
/// the generator emits as a `#define`.
#[derive(Debug, Clone)]
pub struct HandleSpec {
    pub int_type: String,
    pub invalid: String,
}

/// One field of a struct, in authored order - a reference into either
/// [`Struct::variables`] or [`Struct::functions`] by index. The .def may
/// interleave value fields and function-fields, and the generated C/Rust layout
/// must preserve that order to stay byte-identical to the hand-written struct.
#[derive(Debug, Clone, Copy)]
pub enum FieldRef {
    Var(usize),
    Func(usize),
}

/// A struct definition (plain, handle, or opaque).
#[derive(Debug, Default)]
pub struct Struct {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub def_file: String,
    pub variables: Vec<Variable>,
    pub functions: Vec<Function>,
    /// Value + function fields in authored .def order (see [`FieldRef`]). Built
    /// by the parser; empty for structs constructed directly (e.g. in tests), in
    /// which case [`Struct::ordered_fields`] falls back to variables-then-functions.
    pub field_order: Vec<FieldRef>,
    pub attributes: Vec<String>,
    pub is_handle_type: bool,
    /// Some when the struct carries a `#[handle(...)]` annotation: the underlying
    /// integer width + invalid sentinel value.
    pub handle: Option<HandleSpec>,
    /// `#[view(<path>)]`: the host type this struct pairs with, when the
    /// `<DefPrefix><Name>` -> `<Name>View` convention does not hold.
    pub view: Option<ViewSpec>,
    /// `#[read]`: emit a consume-side reader for this record and everything it
    /// nests.
    pub read: bool,
    /// `#[read(<Name>)]`: the owned type the reader answers, when the convention
    /// would build an unusable name.
    pub read_owned: Option<String>,
    /// `struct Foo from Bar { ... }` projection resolved in [`ApiParser::second_pass`].
    pub projection: Option<StructProjection>,
}

/// The variant a plain enum values zero, following C's sequential numbering: an
/// unvalued entry is one past the one before it. A value the parser cannot read as
/// a literal makes it and everything numbered from it unknown rather than assumed.
pub fn zero_variant(edef: &Enum) -> Option<&str> {
    let mut next = Some(0i64);
    for entry in &edef.entries {
        let value = match &entry.value {
            EnumValue::Value(v) => literal_value(v),
            EnumValue::None => next,
            EnumValue::OrList(_) => None,
        };
        if value == Some(0) {
            return Some(&entry.name);
        }
        next = value.map(|v| v + 1);
    }
    None
}

/// A def-spelled enum value as a number: decimal, or C's 0x hex.
fn literal_value(raw: &str) -> Option<i64> {
    let raw = raw.trim();
    match raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        Some(hex) => i64::from_str_radix(hex, 16).ok(),
        None => raw.parse().ok(),
    }
}

impl Struct {
    /// Fields in authored order, interleaving value and function fields. Falls back
    /// to all variables then all functions when field_order is empty (a struct
    /// built without the parser).
    pub fn ordered_fields(&self) -> Vec<FieldRef> {
        if self.field_order.is_empty() {
            self.variables
                .iter()
                .enumerate()
                .map(|(i, _)| FieldRef::Var(i))
                .chain((0..self.functions.len()).map(FieldRef::Func))
                .collect()
        } else {
            self.field_order.clone()
        }
    }
}

/// The flavor of an `extern <kind> <Name>` declaration. Only Opaque exists; an
/// `#include`-of-a-public-header dependency is named per-file by a `mod <name>`
/// directive instead (see [`ApiDef::mods`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternKind {
    /// `extern opaque <Name>` - a forward declaration only, for a pointer-only
    /// dependency the generated header never dereferences.
    Opaque,
}

/// An `extern <kind> <Name>` declaration: a type the IDL references but does not
/// define. name is the verbatim external C type (no Fl prefix applied).
#[derive(Debug, Clone)]
pub struct ExternType {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub kind: ExternKind,
    /// `#[view(<path>)]`: the safe reference type a consume-side wrapper takes
    /// in place of a pointer to this type.
    pub view: Option<String>,
}

#[derive(Debug)]
pub enum EnumValue {
    None,
    Value(String),
    OrList(Vec<String>),
}

#[derive(Debug)]
pub struct EnumEntry {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub value: EnumValue,
    /// `[from(<host variant>)]`: the paired host variant is named this.
    pub from_host: Option<String>,
    /// `[label("<text>")]`: the variant's canonical display text.
    pub label: Option<String>,
    /// `[reserved]`: the variant is reserved to the side that owns the enum.
    pub reserved: bool,
}

/// Whether an enum is a plain sequential enum or a bitflags set.
#[derive(Clone, Copy, Debug, PartialEq, Default)]
pub enum EnumType {
    #[default]
    Regular,
    Bitflags,
}

#[derive(Debug, Default)]
pub struct Enum {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub def_file: String,
    pub enum_type: EnumType,
    pub entries: Vec<EnumEntry>,
    /// `#[attributes(packed)]`: the C enum is __attribute__((packed)) (1 byte,
    /// like RP_PACKED_ENUM). Drives `#[repr(u8)]` and the size-1 layout.
    pub is_packed: bool,
    /// `#[attributes(error_enum)]`: this status enum also emits the shared
    /// FlError Rust error enum - one variant per non-success code plus an
    /// Unknown(i32) catch-all - with its decode impls, into the same generated
    /// module. Rust-side only; the C surface keeps the plain status enum.
    pub is_error_enum: bool,
    /// `#[attributes(serde)]`: the Rust enum also derives Serialize/Deserialize
    /// under the consuming crate's serde feature. For a type a host view carries
    /// by value, so a serialized fixture of that view can name the variant.
    pub is_serde: bool,
    /// `#[enumerators(<Stem>)]`: the C enumerator prefix stem. None falls back
    /// to [`name`], the common case (Key -> FlKey_A). Set only when the type
    /// name and constant prefix diverge (MouseEventType -> FlMouseEvent_Move).
    /// C-side only; Rust namespaces variants under the type.
    pub enumerator_override: Option<String>,
    /// `#[view(<path>, fallback = <variant>)]`: the host enum this one pairs with.
    pub view: Option<ViewSpec>,
}

/// Everything parsed out of one .def file.
#[derive(Debug, Default)]
pub struct ApiDef {
    /// Full path of the source file.
    pub filename: String,
    /// some_name for path/some_name.def.
    pub base_filename: String,
    pub structs: Vec<Struct>,
    pub enums: Vec<Enum>,
    /// `api <Domain> { ... }` direct-function blocks.
    pub apis: Vec<Api>,
    /// `extern opaque <Name>` declarations: pointer-only deps the generated header
    /// forward-declares but never defines.
    pub externs: Vec<ExternType>,
    /// `callback <Name>(args) -> ret` constructs: named C function-pointer
    /// typedefs (and the matching Rust fn-pointer alias).
    pub callbacks: Vec<Callback>,
    /// The public module this def's generated C header lands in
    /// (`flowi/include/flowi/<module>/`, cross-included as `<flowi/<module>/x.h>`).
    /// Set by a top-level `#[module(<name>)]` directive; defaults to ui when
    /// absent.
    pub module: String,
    /// `mod <name>` directives: hand-written public headers in this def's module
    /// that it depends on. The C header `#include`s each as
    /// `<flowi/<module>/<name>.h>` and the Rust binding emits `use crate::<name>::*;`.
    /// A type one of them defines is named by its IDL name like any other, and
    /// api_gen emits no body for it - the mod `#include` supplies the definition.
    pub mods: Vec<String>,
    /// True when loaded from `reference_dirs` (type-graph only; not emitted into
    /// this run's façade output).
    pub is_reference: bool,
    /// `#[views(<host module path>)]`: the host module this def's types pair with
    /// by convention (`<DefPrefix><Name>` -> `<path>::<Name>View`).
    pub views: Option<String>,
    /// `#[reads(<plugin module path>)]`: the consume-side module this def's types
    /// are read back into (`<DefPrefix><Name>` -> `<path>::<Name>`).
    pub reads: Option<String>,
    /// `#[const(<NAME> = <value>)]` directives: cross-language constants emitted as
    /// a Rust pub const and a C `#define` from this single source.
    pub consts: Vec<(String, String)>,
}

impl ApiDef {
    /// Whether this def authors any C type api_gen emits into the real-type header
    /// (`flowi/<module>/<name>.h`): a plain real struct, a handle (integer typedef +
    /// sentinel), an opaque forward-decl, or a real enum.
    pub fn has_real_types(&self) -> bool {
        self.structs.iter().any(Struct::emits_typedef_header)
            || self.enums.iter().any(Enum::is_real_type)
    }

    /// Whether this def authors any `api <Domain>` block - it then emits the direct
    /// `fl_<domain>_<fn>` prototypes (or, for a `#[attributes(service)]` block, the
    /// raw-named exported prototypes) plus the call macros that route to them.
    pub fn has_apis(&self) -> bool {
        !self.apis.is_empty()
    }

    /// Whether this def authors any `callback <Name>` construct - a def of callbacks
    /// alone still produces a C header.
    pub fn has_callbacks(&self) -> bool {
        !self.callbacks.is_empty()
    }

    /// Whether any api block in this def is `#[attributes(service)]`: its slots
    /// are named with the domain already baked in (arena_create), so the exported C
    /// symbol is the raw slot name rather than a second `fl_<domain>_` re-prefix.
    pub fn is_service(&self) -> bool {
        self.apis.iter().any(|a| a.is_service)
    }
}

pub(crate) fn is_primitive(name: &str) -> bool {
    PRIMITIVE_TYPES.contains(&name)
}

#[derive(Parser)]
#[grammar = "api.pest"]
pub struct ApiParser;

impl ApiParser {
    /// Strip a doc-comment line's /// marker and the single space the IDL
    /// conventionally puts after it. A bare /// (an empty line inside a
    /// multi-paragraph block) is accepted.
    fn strip_doc_marker(s: &str) -> String {
        let body = s.strip_prefix("///").unwrap_or(s);
        body.strip_prefix(' ').unwrap_or(body).to_owned()
    }

    /// The string of pair's first child matching rule, if any - the shared
    /// spelling for one-value markers that wrap a single meaningful token.
    fn first_child_str(pair: Pair<Rule>, rule: Rule) -> Option<String> {
        pair.into_inner()
            .find(|e| e.as_rule() == rule)
            .map(|e| e.as_str().to_owned())
    }

    fn parse_frame_guard_kind(entry: Pair<Rule>) -> FrameGuardKind {
        match Self::first_child_str(entry, Rule::frame_guard_kind).as_deref() {
            None => FrameGuardKind::Default,
            Some("open_frame") => FrameGuardKind::OpenFrame,
            Some("live_context") => FrameGuardKind::LiveContext,
            Some(other) => unreachable!("unexpected frame guard kind `{other}`"),
        }
    }

    /// One entry per mechanical offender that never legitimately appears in a `.def`
    /// comment, `///` or plain `//` alike: issue refs, ADR refs, source-file pointers,
    /// and the generator-meta phrase. Empty means the buffer is clean.
    fn comment_policy_violations(buffer: &str) -> Vec<String> {
        let mut violations = Vec::new();
        for (i, line) in buffer.lines().enumerate() {
            // Scan from the first `//` on the line, not the line start, so a trailing
            // comment is caught too.
            let Some(start) = line.find("//") else {
                continue;
            };
            let trimmed = line[start..].trim_end();
            let lineno = i + 1;
            if trimmed
                .as_bytes()
                .windows(2)
                .any(|w| w[0] == b'#' && w[1].is_ascii_digit())
            {
                violations.push(format!(
                    "  line {lineno}: issue reference (`#NNN`): {trimmed}"
                ));
            }
            if trimmed.contains("ADR") {
                violations.push(format!("  line {lineno}: ADR reference: {trimmed}"));
            }
            if trimmed.contains(".def)") || trimmed.contains(".h)") {
                violations.push(format!("  line {lineno}: source-file pointer: {trimmed}"));
            }
            if trimmed
                .to_ascii_lowercase()
                .contains("exposed to rust through the generated direct api")
            {
                violations.push(format!("  line {lineno}: generator-meta phrase: {trimmed}"));
            }
        }

        violations
    }

    /// Fail generation when the buffer trips [`Self::comment_policy_violations`].
    fn validate_comment_policy(buffer: &str, filename: &str) {
        let violations = Self::comment_policy_violations(buffer);
        if !violations.is_empty() {
            panic!(
                "api_gen: comment policy violation(s) in {} (ADR-0044 — a `.def` comment \
                 names no issue, ADR or source file; move rationale to an ADR):\n{}",
                filename,
                violations.join("\n")
            );
        }
    }

    pub fn parse_file<P: AsRef<Path>>(path: P, api_def: &mut ApiDef) {
        Self::parse_file_with_policy(path, api_def, false);
    }

    pub fn parse_file_with_policy<P: AsRef<Path>>(
        path: P,
        api_def: &mut ApiDef,
        enforce_comment_policy: bool,
    ) {
        let mut buffer = String::new();
        let pathname = path.as_ref().to_str().unwrap();

        let mut f = File::open(pathname)
            .unwrap_or_else(|e| panic!("ApiParser: Unable to open {}: {}", pathname, e));
        f.read_to_string(&mut buffer)
            .unwrap_or_else(|e| panic!("ApiParser: Unable to read from {}: {}", pathname, e));

        Self::parse_string_with_policy(&buffer, pathname, api_def, enforce_comment_policy);
    }

    pub fn parse_string(buffer: &str, filename: &str, api_def: &mut ApiDef) {
        Self::parse_string_with_policy(buffer, filename, api_def, false);
    }

    pub fn parse_string_with_policy(
        buffer: &str,
        filename: &str,
        api_def: &mut ApiDef,
        enforce_comment_policy: bool,
    ) {
        if enforce_comment_policy {
            Self::validate_comment_policy(buffer, filename);
        }

        let chunks = ApiParser::parse(Rule::chunk, buffer)
            .unwrap_or_else(|e| panic!("ApiParser: {} {}", filename, e));

        let base_filename = Path::new(filename).file_name().unwrap().to_str().unwrap();
        let base_filename = &base_filename[..base_filename.len() - 4];
        let mut current_comments = Vec::new();

        api_def.filename = filename.to_owned();
        api_def.base_filename = base_filename.to_owned();
        // Default module; a top-level `#[module(<name>)]` directive overrides it.
        api_def.module = "ui".to_owned();

        for chunk in chunks {
            match chunk.as_rule() {
                Rule::moduledef => {
                    for entry in chunk.into_inner() {
                        if entry.as_rule() == Rule::name {
                            api_def.module = entry.as_str().to_owned();
                        }
                    }
                }

                Rule::viewsdef => {
                    api_def.views = Self::first_child_str(chunk, Rule::path);
                }

                Rule::readsdef => {
                    api_def.reads = Self::first_child_str(chunk, Rule::path);
                }

                Rule::moddef => {
                    for entry in chunk.into_inner() {
                        if entry.as_rule() == Rule::name {
                            api_def.mods.push(entry.as_str().to_owned());
                        }
                    }
                }

                Rule::constdef => {
                    let mut inner = chunk.into_inner();
                    let name = inner.next().expect("const name").as_str().to_owned();
                    let value = inner.next().expect("const value").as_str().to_owned();
                    api_def.consts.push((name, value));
                }

                Rule::structdef => {
                    let sdef = Self::fill_struct(chunk, &current_comments, &api_def.base_filename);
                    current_comments.clear();
                    api_def.structs.push(sdef);
                }

                Rule::doc_comment => {
                    current_comments.push(Self::strip_doc_marker(chunk.as_str()));
                }

                Rule::apidef => {
                    let api = Self::fill_api(chunk, &current_comments, &api_def.base_filename);
                    current_comments.clear();
                    api_def.apis.push(api);
                }

                Rule::externdef => {
                    let ext = Self::fill_extern(chunk, &current_comments);
                    current_comments.clear();
                    api_def.externs.push(ext);
                }

                Rule::callbackdef => {
                    let cb = Self::fill_callback(chunk, &current_comments, &api_def.base_filename);
                    current_comments.clear();
                    api_def.callbacks.push(cb);
                }

                Rule::enumdef => {
                    let mut enum_def = Enum {
                        def_file: base_filename.to_owned(),
                        doc_comments: current_comments.to_owned(),
                        ..Default::default()
                    };
                    current_comments.clear();

                    let mut attributes = Vec::new();

                    for entry in chunk.into_inner() {
                        match entry.as_rule() {
                            Rule::name => enum_def.name = entry.as_str().to_owned(),
                            Rule::attributes => attributes = Self::get_attributes(entry),
                            Rule::enum_prefix => {
                                enum_def.enumerator_override =
                                    Self::first_child_str(entry, Rule::name);
                            }
                            Rule::view_attr => enum_def.view = Some(Self::get_view_attr(entry)),
                            Rule::fieldlist => enum_def.entries = Self::fill_field_list_enum(entry),
                            _ => (),
                        }
                    }

                    enum_def.enum_type = Self::determine_enum_type(&attributes);
                    enum_def.is_packed = attributes.iter().any(|a| a == "packed");
                    enum_def.is_error_enum = attributes.iter().any(|a| a == "error_enum");
                    enum_def.is_serde = attributes.iter().any(|a| a == "serde");
                    Self::validate_variant_attrs(&enum_def);
                    api_def.enums.push(enum_def);
                }

                _ => (),
            }
        }
    }

    /// A label set is all-or-nothing, so the lookups emitted from it are total;
    /// and a bitflags variant is a bit, not a value with a display text.
    fn validate_variant_attrs(enum_def: &Enum) {
        let labelled = enum_def
            .entries
            .iter()
            .filter(|e| e.label.is_some())
            .count();
        assert!(
            labelled == 0 || labelled == enum_def.entries.len(),
            "api_gen: enum `{}` labels {} of its {} variants; label every variant or none",
            enum_def.name,
            labelled,
            enum_def.entries.len()
        );
        let annotated = labelled > 0 || enum_def.entries.iter().any(|e| e.reserved);
        assert!(
            !(annotated && enum_def.enum_type == EnumType::Bitflags),
            "api_gen: bitflags enum `{}` cannot carry `[label(...)]` or `[reserved]`",
            enum_def.name
        );
    }

    fn determine_enum_type(attributes: &[String]) -> EnumType {
        if attributes.iter().any(|t| t == "bitflags") {
            EnumType::Bitflags
        } else {
            EnumType::Regular
        }
    }

    fn fill_struct(chunk: Pair<Rule>, doc_comments: &[String], def_file: &str) -> Struct {
        let mut sdef = Struct {
            doc_comments: doc_comments.to_owned(),
            def_file: def_file.to_owned(),
            ..Default::default()
        };

        for entry in chunk.into_inner() {
            match entry.as_rule() {
                Rule::name => sdef.name = entry.as_str().to_owned(),
                Rule::attributes => sdef.attributes = Self::get_attributes(entry),
                Rule::handle => sdef.handle = Some(Self::get_handle(entry)),
                Rule::view_attr => sdef.view = Some(Self::get_view_attr(entry)),
                Rule::read_attr => {
                    sdef.read = true;
                    sdef.read_owned = Self::first_child_str(entry, Rule::name);
                }
                Rule::struct_proj_body => {
                    sdef.projection = Some(Self::fill_struct_projection(entry));
                }
                Rule::fieldlist => {
                    let (var_entries, func_entries, field_order) = Self::fill_field_list(entry);
                    sdef.variables = var_entries;
                    sdef.functions = func_entries;
                    sdef.field_order = field_order;
                }
                _ => (),
            }
        }

        if sdef.view.as_ref().is_some_and(|v| v.fallback.is_some()) {
            panic!(
                "api_gen: `fallback` is an enum arm, not a struct one: drop it from `{}`",
                sdef.name
            );
        }

        sdef.is_handle_type = sdef.handle.is_some() || sdef.has_attribute("Handle");
        sdef
    }

    /// Parse a `#[handle(u32, invalid = 0xFFFFFFFF)]` annotation.
    fn get_handle(rule: Pair<Rule>) -> HandleSpec {
        let mut int_type = String::new();
        let mut invalid = String::new();

        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::vtype => int_type = entry.as_str().to_owned(),
                Rule::name_or_num => invalid = entry.as_str().to_owned(),
                _ => (),
            }
        }

        HandleSpec { int_type, invalid }
    }

    /// `[from(...)]` / `[with(...)]` / `[read_with(...)]` / `[fixed(...)]` pair a
    /// value field with a host one. On a union or a function-pointer field they
    /// would silently mean nothing, so they are refused.
    fn reject_pairing_attrs(attrs: &FieldAttrs, name: &str) {
        Self::reject_variant_attrs(attrs, name);
        if attrs.from_host.is_some()
            || attrs.with_helper.is_some()
            || attrs.read_with.is_some()
            || attrs.fixed.is_some()
        {
            panic!(
                "api_gen: pairing annotations apply to value fields only: drop them from `{}`",
                name
            );
        }
    }

    /// `[label(...)]` / `[reserved]` describe an enum variant; on a struct field
    /// nothing would read them, so they are refused.
    fn reject_variant_attrs(attrs: &FieldAttrs, name: &str) {
        if attrs.label.is_some() || attrs.reserved {
            panic!(
                "api_gen: `[label(...)]` and `[reserved]` apply to enum variants only: drop them \
                 from `{}`",
                name
            );
        }
    }

    /// Parse a `#[view(<path>)]` / `#[view(<path>, fallback = <variant>)]` annotation.
    fn get_view_attr(rule: Pair<Rule>) -> ViewSpec {
        let mut path = String::new();
        let mut fallback = None;

        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::path => path = entry.as_str().to_owned(),
                Rule::name => fallback = Some(entry.as_str().to_owned()),
                _ => (),
            }
        }

        ViewSpec { path, fallback }
    }

    /// The namelist inside `#[attributes(...)]`.
    fn get_attributes(rule: Pair<Rule>) -> Vec<String> {
        let mut attribs = Vec::new();
        for entry in rule.into_inner() {
            if entry.as_rule() == Rule::namelist {
                attribs = Self::get_namelist_list(entry);
            }
        }
        attribs
    }

    fn get_namelist_list(rule: Pair<Rule>) -> Vec<String> {
        rule.into_inner().map(|e| e.as_str().to_owned()).collect()
    }

    fn fill_field_list(rule: Pair<Rule>) -> (Vec<Variable>, Vec<Function>, Vec<FieldRef>) {
        let mut var_entries = Vec::new();
        let mut func_entries = Vec::new();
        let mut field_order = Vec::new();
        let mut doc_comments = Vec::new();

        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::field => {
                    // The pairing attributes precede the field they annotate.
                    let mut attrs = FieldAttrs::default();

                    for field in entry.into_inner() {
                        match field.as_rule() {
                            Rule::from_attr
                            | Rule::with_attr
                            | Rule::read_with_attr
                            | Rule::fixed_attr
                            | Rule::label_attr
                            | Rule::reserved_attr => attrs.absorb(field),
                            Rule::union_field => {
                                let var = Self::get_union_field(field, &doc_comments);
                                Self::reject_pairing_attrs(&attrs, &var.name);
                                field_order.push(FieldRef::Var(var_entries.len()));
                                var_entries.push(var);
                                doc_comments.clear();
                            }
                            Rule::var => {
                                let mut var = Self::get_variable(field, &doc_comments);
                                Self::reject_variant_attrs(&attrs, &var.name);
                                var.from_host = attrs.from_host.take();
                                var.with_helper = attrs.with_helper.take();
                                var.read_with = attrs.read_with.take();
                                var.fixed = attrs.fixed.take();
                                field_order.push(FieldRef::Var(var_entries.len()));
                                var_entries.push(var);
                                doc_comments.clear();
                            }
                            Rule::function => {
                                let func = Self::get_function(field, &doc_comments);
                                Self::reject_pairing_attrs(&attrs, &func.name);
                                field_order.push(FieldRef::Func(func_entries.len()));
                                func_entries.push(func);
                                doc_comments.clear();
                            }
                            _ => (),
                        }
                    }
                }

                Rule::doc_comment => {
                    doc_comments.push(Self::strip_doc_marker(entry.as_str()));
                }

                _ => (),
            }
        }

        (var_entries, func_entries, field_order)
    }

    /// Parse an anonymous name: union { variant: Type, ... } field. Variants are
    /// ordinary variables.
    fn get_union_field(rule: Pair<Rule>, doc_comments: &[String]) -> Variable {
        let mut var = Variable {
            doc_comments: doc_comments.to_owned(),
            vtype: VariableType::Regular,
            ..Variable::default()
        };
        let mut variants = Vec::new();

        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::name => var.name = entry.as_str().to_owned(),
                Rule::union_tag => {
                    var.union_tag =
                        Some(Self::first_child_str(entry, Rule::name).expect("tag name"));
                }
                Rule::union_varlist => {
                    for union_var in entry.into_inner() {
                        variants.push(Self::get_union_variant(union_var));
                    }
                }
                _ => (),
            }
        }

        var.union_variants = Some(variants);
        var
    }

    /// Parse one union arm: an ordinary variable, with the `[tag(...)]` names that
    /// precede it.
    fn get_union_variant(rule: Pair<Rule>) -> Variable {
        let mut tags = Vec::new();
        let mut variant = Variable::default();
        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::tag_attr => {
                    for namelist in entry.into_inner() {
                        tags.extend(namelist.into_inner().map(|n| n.as_str().to_owned()));
                    }
                }
                Rule::var => variant = Self::get_variable(entry, &[]),
                _ => (),
            }
        }
        variant.tags = tags;
        variant
    }

    fn get_function(rule: Pair<Rule>, doc_comments: &[String]) -> Function {
        let mut function = Function {
            doc_comments: doc_comments.to_owned(),
            ..Function::default()
        };

        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::name => function.name = entry.as_str().to_owned(),
                Rule::static_typ => function.func_type = FunctionType::Static,
                Rule::manual_typ => function.func_type = FunctionType::Manual,
                Rule::varlist => function.function_args = Self::get_variable_list(entry),
                Rule::retexp => function.return_val = Some(Self::get_variable(entry, &[])),
                _ => (),
            }
        }

        // Methods always carry an implicit leading self.
        if function.function_args.is_empty() {
            function.function_args.push(Variable {
                name: "self".to_owned(),
                vtype: VariableType::SelfType,
                type_name: "self".to_owned(),
                ..Variable::default()
            });
        }

        function
    }

    /// Fill an `extern opaque <Name>` declaration. The grammar only admits the
    /// opaque kind today, so the parsed kind is always Opaque.
    fn fill_extern(chunk: Pair<Rule>, doc_comments: &[String]) -> ExternType {
        let mut name = String::new();
        let mut view = None;
        for entry in chunk.into_inner() {
            match entry.as_rule() {
                Rule::name => name = entry.as_str().to_owned(),
                Rule::view_attr => view = Some(Self::get_view_attr(entry).path),
                _ => (),
            }
        }
        ExternType {
            doc_comments: doc_comments.to_owned(),
            name,
            kind: ExternKind::Opaque,
            view,
        }
    }

    /// Fill a `callback <Name>(args) -> ret` construct: its name, named args (no
    /// implicit self), and optional return. The arg/return type kinds resolve
    /// cross-file in [`second_pass`].
    fn fill_callback(chunk: Pair<Rule>, doc_comments: &[String], def_file: &str) -> Callback {
        let mut cb = Callback {
            doc_comments: doc_comments.to_owned(),
            def_file: def_file.to_owned(),
            ..Default::default()
        };

        for entry in chunk.into_inner() {
            match entry.as_rule() {
                Rule::name => cb.name = entry.as_str().to_owned(),
                // Plain named variables - no implicit self receiver, unlike a
                // struct method's varlist.
                Rule::varlist => {
                    for arg in entry.into_inner() {
                        cb.function_args.push(Self::get_variable(arg, &[]));
                    }
                }
                Rule::retexp => cb.return_val = Some(Self::get_variable(entry, &[])),
                _ => (),
            }
        }

        cb
    }

    fn fill_api(chunk: Pair<Rule>, doc_comments: &[String], def_file: &str) -> Api {
        let mut api = Api {
            doc_comments: doc_comments.to_owned(),
            def_file: def_file.to_owned(),
            ..Default::default()
        };

        for entry in chunk.into_inner() {
            match entry.as_rule() {
                Rule::name => api.name = entry.as_str().to_owned(),
                Rule::attributes => {
                    let attrs = Self::get_attributes(entry);
                    api.is_service = attrs.iter().any(|a| a == "service");
                    api.is_thread_safe = attrs.iter().any(|a| a == "thread_safe");
                }
                Rule::frame_context_attr => {
                    let kind = Self::parse_frame_guard_kind(entry);
                    if let Some(prev) = api.frame_context {
                        assert_eq!(
                            prev, kind,
                            "{}: conflicting #[frame_context] on api block",
                            def_file
                        );
                    }
                    api.frame_context = Some(kind);
                }
                Rule::manual_attr => {
                    assert!(
                        !api.is_manual,
                        "{}: duplicate #[manual] on api block",
                        def_file
                    );
                    api.is_manual = true;
                }
                Rule::vtable_attr => {
                    assert!(
                        api.vtable.is_none(),
                        "{}: duplicate #[vtable(...)] on api block",
                        def_file
                    );
                    let mut service_name = String::new();
                    let mut macro_prefix = None;
                    let mut version = None;
                    for inner in entry.into_inner() {
                        match inner.as_rule() {
                            Rule::vtable_quoted_id => {
                                if let Some(id) = inner.into_inner().next() {
                                    service_name = id.as_str().to_owned();
                                }
                            }
                            Rule::vtable_opt => {
                                let opt = inner.into_inner().next().expect("vtable option");
                                match opt.as_rule() {
                                    Rule::vtable_prefix_opt => {
                                        assert!(
                                            macro_prefix.is_none(),
                                            "{}: duplicate `prefix` option in #[vtable(...)]",
                                            def_file
                                        );
                                        let quoted =
                                            opt.into_inner().next().expect("vtable quoted prefix");
                                        if let Some(p) = quoted.into_inner().next() {
                                            macro_prefix = Some(p.as_str().to_owned());
                                        }
                                    }
                                    Rule::vtable_version_opt => {
                                        assert!(
                                            version.is_none(),
                                            "{}: duplicate `version` option in #[vtable(...)]",
                                            def_file
                                        );
                                        let v = Self::parse_positive_u32(
                                            opt,
                                            &format!("{def_file}: #[vtable(...)] `version`"),
                                        );
                                        assert!(
                                            v <= MAX_VTABLE_VERSION,
                                            "{}: #[vtable(...)] `version` must be <= {} (got {})",
                                            def_file,
                                            MAX_VTABLE_VERSION,
                                            v
                                        );
                                        version = Some(v);
                                    }
                                    _ => (),
                                }
                            }
                            _ => (),
                        }
                    }
                    api.vtable = Some(VtableSpec {
                        service_name,
                        macro_prefix,
                        version,
                    });
                }
                Rule::apifnlist => api.functions = Self::fill_api_fn_list(entry),
                _ => (),
            }
        }

        if api.is_manual {
            assert!(
                !api.is_service,
                "{}: api `{}` cannot combine #[manual] with #[attributes(service)]",
                def_file, api.name
            );
        }

        if api.vtable.is_some() {
            assert!(
                !api.is_service,
                "{}: api `{}` cannot combine #[vtable(...)] with #[attributes(service)]",
                def_file, api.name
            );
            for func in &api.functions {
                assert!(
                    !func.has_varargs,
                    "{}: vtable api `{}` slot `{}` cannot use C varargs `...`",
                    def_file, api.name, func.name
                );
            }
        } else {
            for func in &api.functions {
                assert!(
                    func.projection.is_none(),
                    "{}: api `{}` slot `{}` uses `from` projection, which is only supported on #[vtable(...)] api blocks",
                    def_file, api.name, func.name
                );
                assert!(
                    func.since.is_none(),
                    "{}: api `{}` slot `{}` uses [since(...)], which is only supported on #[vtable(..., version = N)] api blocks",
                    def_file, api.name, func.name
                );
                assert!(
                    func.scope_end.is_none(),
                    "{}: api `{}` slot `{}` uses [scope_begin(end = ...)], which is only supported on #[vtable(...)] api blocks",
                    def_file, api.name, func.name
                );
            }
        }

        api
    }

    fn fill_struct_projection(rule: Pair<Rule>) -> StructProjection {
        let mut source = String::new();
        let mut items = Vec::new();
        let mut doc_comments = Vec::new();
        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::name => source = entry.as_str().to_owned(),
                Rule::struct_proj_list => {
                    for item in entry.into_inner() {
                        match item.as_rule() {
                            Rule::doc_comment => {
                                doc_comments.push(Self::strip_doc_marker(item.as_str()));
                            }
                            Rule::struct_proj_item => {
                                let inner = item.into_inner().next().expect("struct proj item");
                                match inner.as_rule() {
                                    Rule::omit_item => {
                                        let field = Self::first_child_str(inner, Rule::name)
                                            .expect("omit field name");
                                        items.push(StructProjItem::Omit(field));
                                    }
                                    Rule::var => {
                                        items.push(StructProjItem::Replace(Box::new(
                                            Self::get_variable(inner, &doc_comments),
                                        )));
                                    }
                                    _ => (),
                                }
                                doc_comments.clear();
                            }
                            _ => (),
                        }
                    }
                }
                _ => (),
            }
        }
        StructProjection { source, items }
    }

    fn parse_positive_u32(rule: Pair<Rule>, context: &str) -> u32 {
        let raw = rule
            .into_inner()
            .next()
            .expect("positive integer token")
            .as_str();
        let v: u32 = raw
            .parse()
            .unwrap_or_else(|_| panic!("{context}: invalid integer `{raw}`"));
        assert!(v >= 1, "{context} must be >= 1 (got {v})");
        v
    }

    fn get_api_proj_function(rule: Pair<Rule>, doc_comments: &[String]) -> Function {
        let mut names = Vec::new();
        let mut args = Vec::new();
        let mut result_struct = None;
        let mut since = None;
        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::since_typ => {
                    since = Some(Self::parse_positive_u32(entry, "api_gen: `[since(...)]`"));
                }
                Rule::name => names.push(entry.as_str().to_owned()),
                Rule::proj_as => {
                    names.push(Self::first_child_str(entry, Rule::name).expect("as alias"));
                }
                Rule::api_proj_args => {
                    for arg in entry.into_inner() {
                        let inner = arg.into_inner().next().expect("api proj arg");
                        match inner.as_rule() {
                            Rule::out_proj_arg => {
                                let field = Self::first_child_str(inner, Rule::name)
                                    .expect("[out] arg name");
                                args.push(ApiProjArg::Out(field));
                            }
                            Rule::var => {
                                args.push(ApiProjArg::Replace(Box::new(Self::get_variable(
                                    inner,
                                    &[],
                                ))));
                            }
                            _ => (),
                        }
                    }
                }
                Rule::retexp => {
                    let ret = Self::get_variable(entry, &[]);
                    assert!(
                        ret.vtype == VariableType::Regular
                            && !ret.pointer
                            && !ret.const_pointer
                            && ret.array.is_none()
                            && !ret.optional,
                        "api_gen: projected slot return `-> {}` must be a by-value result struct name",
                        ret.type_name
                    );
                    result_struct = Some(ret.type_name);
                }
                _ => (),
            }
        }
        let source_api = names.remove(0);
        let source_fn = names.remove(0);
        let alias = names
            .into_iter()
            .next()
            .unwrap_or_else(|| source_fn.clone());
        Function {
            doc_comments: doc_comments.to_owned(),
            name: alias,
            func_type: FunctionType::Static,
            since,
            projection: Some(ApiProjection {
                source_api,
                source_fn,
                args,
                result_struct,
            }),
            ..Function::default()
        }
    }

    /// Parse the function list inside an api block, threading doc comments onto
    /// the following function. Unlike struct methods, api functions are free
    /// functions and take no implicit self.
    fn fill_api_fn_list(rule: Pair<Rule>) -> Vec<Function> {
        let mut functions = Vec::new();
        let mut doc_comments = Vec::new();

        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::doc_comment => doc_comments.push(Self::strip_doc_marker(entry.as_str())),
                Rule::api_proj_fn => {
                    functions.push(Self::get_api_proj_function(entry, &doc_comments));
                    doc_comments.clear();
                }
                Rule::apifn => {
                    functions.push(Self::get_api_function(entry, &doc_comments));
                    doc_comments.clear();
                }
                _ => (),
            }
        }

        functions
    }

    /// Parse one api free function (`name(args) -> ret`). No implicit self; a
    /// trailing ... sets has_varargs and is dropped from the explicit arg list.
    fn get_api_function(rule: Pair<Rule>, doc_comments: &[String]) -> Function {
        let mut function = Function {
            doc_comments: doc_comments.to_owned(),
            func_type: FunctionType::Static,
            ..Function::default()
        };

        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::manual_typ => function.func_type = FunctionType::Manual,
                Rule::since_typ => {
                    assert!(
                        function.since.is_none(),
                        "api_gen: duplicate `[since(...)]` on vtable slot"
                    );
                    function.since =
                        Some(Self::parse_positive_u32(entry, "api_gen: `[since(...)]`"));
                }
                Rule::drop_typ => function.is_drop = true,
                Rule::const_typ => function.is_const = true,
                Rule::scope_begin_typ => {
                    assert!(
                        !function.is_scope_begin,
                        "api_gen: duplicate `[scope_begin]` on slot"
                    );
                    function.is_scope_begin = true;
                    function.scope_end = Self::first_child_str(entry, Rule::name);
                }
                Rule::scope_end_typ => function.is_scope_end = true,
                Rule::borrowed_typ => function.is_borrowed = true,
                Rule::retained_typ => function.is_retained = true,
                Rule::c_only_typ => function.is_c_only = true,
                // A bare `[transfer]` leaves transfer_free None - a hard-fail
                // the wrapper emitter reports.
                Rule::transfer_typ => {
                    function.is_transfer = true;
                    for arg in entry.into_inner() {
                        if arg.as_rule() == Rule::transfer_args {
                            for kv in arg.into_inner() {
                                let mut names = kv.into_inner();
                                let key = names.next().map(|e| e.as_str().to_owned());
                                let val = names.next().map(|e| e.as_str().to_owned());
                                if key.as_deref() == Some("free") {
                                    function.transfer_free = val;
                                }
                            }
                        }
                    }
                }
                Rule::status_typ => function.is_status = true,
                Rule::thread_safe_typ => function.is_thread_safe = true,
                Rule::frame_typ => {
                    let kind = Self::parse_frame_guard_kind(entry);
                    if let Some(prev) = function.frame_guard {
                        assert_eq!(prev, kind, "api_gen: conflicting `[frame]` on slot");
                    }
                    function.frame_guard = Some(kind);
                }
                Rule::rename_typ => {
                    function.rename = Self::first_child_str(entry, Rule::name);
                }
                Rule::rust_doc_typ => {
                    function.rust_doc = Self::first_child_str(entry, Rule::path);
                }
                Rule::name if function.name.is_empty() => function.name = entry.as_str().to_owned(),
                Rule::apiargs => {
                    // Each apiarg wraps one of the apiarg grammar alternatives.
                    for arg in entry.into_inner() {
                        let inner = match arg.into_inner().next() {
                            Some(p) => p,
                            None => continue,
                        };
                        match inner.as_rule() {
                            Rule::varargs => function.has_varargs = true,
                            Rule::slice_arg => {
                                let mut elem = String::new();
                                let mut is_mut = false;
                                let mut var = None;
                                for p in inner.into_inner() {
                                    match p.as_rule() {
                                        Rule::slice_typ => elem = Self::slice_elem_type(p),
                                        Rule::slice_mut_typ => {
                                            elem = Self::slice_elem_type(p);
                                            is_mut = true;
                                        }
                                        Rule::var => var = Some(Self::get_variable(p, &[])),
                                        _ => (),
                                    }
                                }
                                let mut v = var.expect("slice_arg always wraps a var");
                                v.slice_elem = Some(elem);
                                v.slice_mut = is_mut;
                                function.function_args.push(v);
                            }
                            Rule::array_arg => {
                                let mut elem = String::new();
                                let mut len = String::new();
                                let mut var = None;
                                for p in inner.into_inner() {
                                    match p.as_rule() {
                                        Rule::array_typ => {
                                            for t in p.into_inner() {
                                                match t.as_rule() {
                                                    Rule::vtype => elem = t.as_str().to_owned(),
                                                    Rule::name_or_num => {
                                                        len = t.as_str().to_owned()
                                                    }
                                                    _ => (),
                                                }
                                            }
                                        }
                                        Rule::var => var = Some(Self::get_variable(p, &[])),
                                        _ => (),
                                    }
                                }
                                let mut v = var.expect("array_arg always wraps a var");
                                if len.is_empty()
                                    || !len.bytes().all(|b| b.is_ascii_digit())
                                    || len.bytes().all(|b| b == b'0')
                                {
                                    panic!(
                                        "api_gen: `[array({}, {})]` on `{}`: the length must be a positive integer literal",
                                        elem, len, v.name
                                    );
                                }
                                if !v.const_pointer || v.type_name != elem || v.array.is_some() {
                                    panic!(
                                        "api_gen: `[array({}, {})]` arg `{}` must be spelled `{}: *const {}`",
                                        elem, len, v.name, v.name, elem
                                    );
                                }
                                v.array_param = Some((elem, len));
                                function.function_args.push(v);
                            }
                            Rule::transfer_arg => {
                                let mut var = None;
                                for p in inner.into_inner() {
                                    if p.as_rule() == Rule::var {
                                        var = Some(Self::get_variable(p, &[]));
                                    }
                                }
                                let mut v = var.expect("transfer_arg always wraps a var");
                                v.is_transfer = true;
                                function.function_args.push(v);
                            }
                            _ => function.function_args.push(Self::get_variable(inner, &[])),
                        }
                    }
                }
                Rule::retexp => function.return_val = Some(Self::get_variable(entry, &[])),
                _ => (),
            }
        }

        function
    }

    fn slice_elem_type(rule: Pair<Rule>) -> String {
        Self::first_child_str(rule, Rule::vtype).unwrap_or_default()
    }

    fn get_variable_list(rule: Pair<Rule>) -> Vec<Variable> {
        let mut variables = vec![Variable {
            name: "self".to_owned(),
            vtype: VariableType::SelfType,
            ..Variable::default()
        }];

        for entry in rule.into_inner() {
            variables.push(Self::get_variable(entry, &[]));
        }

        variables
    }

    fn get_default_value(var: &mut Variable, rule: Pair<Rule>) {
        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::name_or_num | Rule::string => {
                    var.default_value = entry.as_str().to_owned();
                    break;
                }
                _ => (),
            }
        }
    }

    fn get_variable(rule: Pair<Rule>, doc_comments: &[String]) -> Variable {
        let mut vtype = Rule::var;
        let mut var = Variable::default();
        let mut type_name = String::new();

        var.doc_comments = doc_comments.to_owned();

        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::name => var.name = entry.as_str().to_owned(),
                Rule::refexp => vtype = Rule::refexp,
                Rule::pointer_exp => vtype = Rule::pointer_exp,
                Rule::const_ptr_exp => vtype = Rule::const_ptr_exp,
                Rule::optional => var.optional = true,
                Rule::vtype => type_name = entry.as_str().to_owned(),
                Rule::default_val => Self::get_default_value(&mut var, entry),

                Rule::array => {
                    var.array = Some(ArrayType::Unsized);
                    for entry in entry.into_inner() {
                        match entry.as_rule() {
                            Rule::vtype => type_name = entry.as_str().to_owned(),
                            Rule::refexp => vtype = Rule::refexp,
                            Rule::pointer_exp => vtype = Rule::pointer_exp,
                            Rule::const_ptr_exp => vtype = Rule::const_ptr_exp,
                            Rule::array_size => {
                                var.array = Some(ArrayType::SizedArray(
                                    entry.into_inner().as_str().to_owned(),
                                ));
                            }
                            _ => (),
                        }
                    }
                }

                _ => (),
            }
        }

        let var_type = match vtype {
            Rule::refexp => VariableType::Reference,
            _ => {
                if type_name == "String" {
                    VariableType::Str
                } else if is_primitive(&type_name) {
                    VariableType::Primitive
                } else {
                    VariableType::Regular
                }
            }
        };

        if vtype == Rule::pointer_exp {
            var.pointer = true;
        }
        if vtype == Rule::const_ptr_exp {
            var.const_pointer = true;
        }

        var.type_name = type_name;
        var.vtype = var_type;
        var
    }

    fn fill_field_list_enum(rule: Pair<Rule>) -> Vec<EnumEntry> {
        let mut entries = Vec::new();
        let mut doc_comments = Vec::new();
        let mut current_value = 0;

        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::field => {
                    let mut attrs = FieldAttrs::default();

                    for field in entry.into_inner() {
                        match field.as_rule() {
                            Rule::from_attr
                            | Rule::with_attr
                            | Rule::read_with_attr
                            | Rule::fixed_attr
                            | Rule::label_attr
                            | Rule::reserved_attr => attrs.absorb(field),
                            Rule::enum_type => {
                                let mut item =
                                    Self::get_enum(&doc_comments, &mut current_value, field);
                                let hatch = attrs
                                    .with_helper
                                    .as_ref()
                                    .map(|path| format!("[with({})]", path))
                                    .or_else(|| {
                                        attrs
                                            .read_with
                                            .as_ref()
                                            .map(|path| format!("[read_with({})]", path))
                                    })
                                    .or_else(|| {
                                        attrs.fixed.as_ref().map(|v| format!("[fixed({})]", v))
                                    });
                                if let Some(hatch) = hatch {
                                    panic!(
                                        "api_gen: `{}` is a struct-field annotation, not an enum \
                                         one: drop it from `{}`",
                                        hatch, item.name
                                    );
                                }
                                item.from_host = attrs.from_host.take();
                                item.label = attrs.label.take();
                                item.reserved = attrs.reserved;
                                entries.push(item);
                                doc_comments.clear();
                            }
                            _ => (),
                        }
                    }
                }

                Rule::doc_comment => {
                    doc_comments.push(Self::strip_doc_marker(entry.as_str()));
                }

                _ => (),
            }
        }

        entries
    }

    fn get_enum(doc_comments: &[String], current_value: &mut u64, rule: Pair<Rule>) -> EnumEntry {
        let mut name = String::new();
        let mut value = EnumValue::None;

        for entry in rule.into_inner() {
            match entry.as_rule() {
                Rule::name => name = entry.as_str().to_owned(),
                Rule::enum_assign => value = Self::get_enum_assign(entry),
                _ => (),
            }
        }

        match value {
            EnumValue::None => {
                value = EnumValue::Value(current_value.to_string());
                *current_value += 1;
            }
            EnumValue::Value(ref v) => {
                // An explicit = N fixes this entry's value and reseeds the
                // running counter so the next auto-numbered entry continues at
                // N + 1 (C enum semantics). Decimal and hex reseed alike.
                if let Some(v) = parse_enum_literal(v) {
                    *current_value = v + 1;
                }
            }
            _ => (),
        }

        EnumEntry {
            doc_comments: doc_comments.to_owned(),
            name,
            value,
            from_host: None,
            label: None,
            reserved: false,
        }
    }

    fn get_enum_assign(rule: Pair<Rule>) -> EnumValue {
        let mut strings = Vec::new();

        for entry in rule.into_inner() {
            if entry.as_rule() == Rule::or_namelist {
                for e in entry.into_inner() {
                    if e.as_rule() == Rule::string_to_end {
                        strings.push(e.as_str().trim().to_owned());
                    }
                }
            }
        }

        if strings.len() == 1 {
            EnumValue::Value(strings[0].to_owned())
        } else {
            EnumValue::OrList(strings)
        }
    }

    /// Check the `union(<tag>)` / `[tag(...)]` annotations of one struct: a tagged
    /// union names a sibling enum field before it, every arm names at least one of that
    /// enum's variants, and no variant is named twice. The enum variants no arm names
    /// are the ones without a payload. An arm tag on an untagged union is refused.
    fn validate_tagged_unions(
        s: &Struct,
        enum_variants: &HashMap<String, Vec<String>>,
        local_enums: &HashSet<String>,
    ) {
        let unions = s
            .variables
            .iter()
            .filter(|v| v.union_variants.is_some())
            .count();
        let tagged = s.variables.iter().any(|v| v.union_tag.is_some());
        assert!(
            !tagged || unions == 1,
            "api_gen: {}: a struct with a tagged union has no other union, but this one has {unions}",
            s.name
        );
        if tagged {
            // The safe struct spells the tag enum as `kind`, and the union is the `payload` field.
            for var in s.variables.iter().filter(|v| v.union_variants.is_none()) {
                assert!(
                    var.name != "kind" && var.name != "payload",
                    "api_gen: {}: a field of a struct with a tagged union cannot be named `{}`; the safe event uses that name",
                    s.name,
                    var.name
                );
            }
        }
        for (index, var) in s.variables.iter().enumerate() {
            let Some(arms) = &var.union_variants else {
                continue;
            };
            let where_ = &s.name;
            let Some(tag) = &var.union_tag else {
                assert!(
                    arms.iter().all(|arm| arm.tags.is_empty()),
                    "api_gen: {where_}: an arm has `[tag(...)]` but the union has no tag field; write `union(<tag field>) {{ ... }}`"
                );
                continue;
            };
            assert!(
                var.name.is_empty(),
                "api_gen: {where_}: a tagged union must be anonymous, but this one is named `{}`",
                var.name
            );
            let tag_var = s.variables[..index]
                .iter()
                .find(|v| v.name == *tag)
                .unwrap_or_else(|| {
                    panic!("api_gen: {where_}: the union's tag field `{tag}` is not a field before the union")
                });
            assert!(
                local_enums.contains(&tag_var.type_name) || !enum_variants.contains_key(&tag_var.type_name),
                "api_gen: {where_}: the tag enum `{}` must be defined in the same def as the struct",
                tag_var.type_name
            );
            let variants = enum_variants
                .get(&tag_var.type_name)
                .filter(|_| !tag_var.pointer && !tag_var.const_pointer && tag_var.array.is_none())
                .unwrap_or_else(|| {
                    panic!("api_gen: {where_}: the union's tag field `{tag}` must be a plain enum, not `{}`", tag_var.type_name)
                });
            let mut claimed: HashSet<&str> = HashSet::new();
            for arm in arms {
                assert!(
                    !arm.tags.is_empty(),
                    "api_gen: {where_}: arm `{}` of the tagged union has no `[tag(...)]`",
                    arm.name
                );
                for name in &arm.tags {
                    assert!(
                        variants.contains(name),
                        "api_gen: {where_}: `[tag({name})]` is not a variant of `{}`",
                        tag_var.type_name
                    );
                    assert!(
                        claimed.insert(name),
                        "api_gen: {where_}: variant `{name}` of `{}` is the tag of two arms",
                        tag_var.type_name
                    );
                }
            }
        }
    }

    fn resolve_struct_projections(api_defs: &mut [ApiDef]) {
        let mut defined_in: HashMap<String, String> = HashMap::new();
        for def in api_defs.iter() {
            for s in &def.structs {
                if let Some(prev) = defined_in.insert(s.name.clone(), def.base_filename.clone()) {
                    let has_proj = api_defs
                        .iter()
                        .flat_map(|d| d.structs.iter())
                        .any(|st| st.name == s.name && st.projection.is_some());
                    if has_proj {
                        panic!(
                            "{}: struct `{}` is ambiguous across `{}` and `{}`",
                            def.base_filename, s.name, prev, def.base_filename
                        );
                    }
                }
            }
        }
        loop {
            let pending: Vec<(usize, usize)> = api_defs
                .iter()
                .enumerate()
                .flat_map(|(di, d)| {
                    d.structs
                        .iter()
                        .enumerate()
                        .filter(|(_, s)| s.projection.is_some())
                        .map(move |(si, _)| (di, si))
                })
                .collect();
            if pending.is_empty() {
                return;
            }

            let mut progressed = false;
            for (di, si) in &pending {
                let proj = api_defs[*di].structs[*si]
                    .projection
                    .clone()
                    .expect("pending projection");
                let matches: Vec<&Struct> = api_defs
                    .iter()
                    .flat_map(|d| d.structs.iter())
                    .filter(|s| s.name == proj.source && s.projection.is_none())
                    .collect();
                if matches.is_empty() {
                    continue;
                }
                let target_name = api_defs[*di].structs[*si].name.clone();
                let target_file = api_defs[*di].base_filename.clone();
                assert!(
                    matches.len() == 1,
                    "{}: struct `{}` projection source `{}` is ambiguous across: {}",
                    target_file,
                    target_name,
                    proj.source,
                    matches
                        .iter()
                        .map(|s| s.def_file.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                );
                let source = matches[0];
                assert!(
                    !source.is_opaque()
                        && !source.is_handle_type
                        && source.functions.is_empty()
                        && source.variables.iter().all(|v| v.union_variants.is_none()),
                    "{}: struct `{}` cannot project from `{}` because it is opaque, a handle, or has function/union fields",
                    target_file,
                    target_name,
                    proj.source
                );
                let mut vars = source.variables.clone();
                let source_docs = source.doc_comments.clone();
                let mut touched: HashSet<String> = HashSet::new();
                for item in proj.items {
                    match item {
                        StructProjItem::Omit(field) => {
                            assert!(
                                touched.insert(field.clone()),
                                "{}: struct `{}` projection repeats field `{}`",
                                target_file,
                                target_name,
                                field
                            );
                            let idx =
                                vars.iter()
                                    .position(|v| v.name == field)
                                    .unwrap_or_else(|| {
                                        panic!(
                                        "{}: struct `{}` cannot omit unknown field `{}` from `{}`",
                                        target_file, target_name, field, proj.source
                                    )
                                    });
                            vars.remove(idx);
                        }
                        StructProjItem::Replace(new_var) => {
                            assert!(
                                touched.insert(new_var.name.clone()),
                                "{}: struct `{}` projection repeats field `{}`",
                                target_file,
                                target_name,
                                new_var.name
                            );
                            let idx = vars
                                .iter()
                                .position(|v| v.name == new_var.name)
                                .unwrap_or_else(|| {
                                    panic!(
                                        "{}: struct `{}` cannot replace unknown field `{}` from `{}`",
                                        target_file, target_name, new_var.name, proj.source
                                    )
                                });
                            let mut merged = *new_var;
                            if merged.doc_comments.is_empty() {
                                merged.doc_comments = vars[idx].doc_comments.clone();
                            }
                            if merged.default_value.is_empty() {
                                merged.default_value = vars[idx].default_value.clone();
                            }
                            vars[idx] = merged;
                        }
                    }
                }
                assert!(
                    !vars.is_empty(),
                    "{}: struct `{}` projection from `{}` omits all fields",
                    target_file,
                    target_name,
                    proj.source
                );
                let target = &mut api_defs[*di].structs[*si];
                if target.doc_comments.is_empty() {
                    target.doc_comments = source_docs;
                }
                target.field_order = (0..vars.len()).map(FieldRef::Var).collect();
                target.variables = vars;
                target.projection = None;
                progressed = true;
            }

            if !progressed {
                let unresolved: Vec<String> = pending
                    .iter()
                    .map(|(di, si)| {
                        let s = &api_defs[*di].structs[*si];
                        let src = &s.projection.as_ref().unwrap().source;
                        format!("{} from {}", s.name, src)
                    })
                    .collect();
                panic!(
                    "api_gen: unresolved or cyclic struct projection(s): {}",
                    unresolved.join(", ")
                );
            }
        }
    }

    fn resolve_api_projections(api_defs: &mut [ApiDef]) {
        struct SourceSlot {
            def_file: String,
            doc_comments: Vec<String>,
            args: Vec<Variable>,
            ret: Option<Variable>,
            has_varargs: bool,
            is_retained: bool,
            is_transfer: bool,
            is_status: bool,
            is_drop: bool,
            is_scope_begin: bool,
            is_scope_end: bool,
        }
        let mut sources: HashMap<(String, String), SourceSlot> = HashMap::new();
        let mut existing_types: HashSet<String> = HashSet::new();
        let mut opaque_types: HashSet<String> = HashSet::new();
        let mut callback_names: HashSet<String> = HashSet::new();
        let mut copy_types: HashSet<String> = HashSet::new();
        let mut enum_names: HashSet<String> = HashSet::new();

        for def in api_defs.iter() {
            for s in &def.structs {
                existing_types.insert(s.name.clone());
                if s.is_opaque() {
                    opaque_types.insert(s.name.clone());
                }
                if s.has_attribute("Copy") || s.is_handle_type {
                    copy_types.insert(s.name.clone());
                }
            }
            for e in &def.enums {
                existing_types.insert(e.name.clone());
                enum_names.insert(e.name.clone());
                copy_types.insert(e.name.clone());
            }
            for cb in &def.callbacks {
                existing_types.insert(cb.name.clone());
                callback_names.insert(cb.name.clone());
                copy_types.insert(cb.name.clone());
            }
            for ext in &def.externs {
                existing_types.insert(ext.name.clone());
                if ext.kind == ExternKind::Opaque {
                    opaque_types.insert(ext.name.clone());
                }
            }
            for api in &def.apis {
                if api.vtable.is_some() {
                    continue;
                }
                for func in &api.functions {
                    let key = (api.name.clone(), func.name.clone());
                    let slot = SourceSlot {
                        def_file: def.base_filename.clone(),
                        doc_comments: func.doc_comments.clone(),
                        args: func.function_args.clone(),
                        ret: func.return_val.clone(),
                        has_varargs: func.has_varargs,
                        is_retained: func.is_retained,
                        is_transfer: func.is_transfer,
                        is_status: func.is_status,
                        is_drop: func.is_drop,
                        is_scope_begin: func.is_scope_begin,
                        is_scope_end: func.is_scope_end,
                    };
                    if let Some(prev) = sources.insert(key, slot) {
                        panic!(
                            "{}: duplicate projection source `{}::{}` (also defined in `{}`)",
                            def.base_filename, api.name, func.name, prev.def_file
                        );
                    }
                }
            }
        }

        let is_copy_var = |v: &Variable| -> bool {
            if v.pointer || v.const_pointer {
                return true;
            }
            if matches!(v.array, Some(ArrayType::Unsized)) {
                return false;
            }
            match v.vtype {
                VariableType::Primitive | VariableType::Str | VariableType::Enum => true,
                VariableType::Regular => {
                    copy_types.contains(&v.type_name) || enum_names.contains(&v.type_name)
                }
                _ => false,
            }
        };

        for def in api_defs.iter_mut() {
            let def_file = def.base_filename.clone();
            let mut new_structs: Vec<Struct> = Vec::new();
            for api in &mut def.apis {
                for func in &mut api.functions {
                    let Some(proj) = func.projection.take() else {
                        continue;
                    };
                    let key = (proj.source_api.clone(), proj.source_fn.clone());
                    let source = sources.get(&key).unwrap_or_else(|| {
                        panic!(
                            "{}: vtable api `{}` slot `{}` projects unknown source `{}::{}`",
                            def_file, api.name, func.name, proj.source_api, proj.source_fn
                        )
                    });
                    assert!(
                        !source.has_varargs
                            && !source.is_retained
                            && !source.is_transfer
                            && !source.is_status
                            && !source.is_drop
                            && !source.is_scope_begin
                            && !source.is_scope_end,
                        "{}: vtable api `{}` slot `{}` cannot project `{}::{}` because it carries unsupported slot semantics (varargs/retained/transfer/status/drop/scope)",
                        def_file, api.name, func.name, proj.source_api, proj.source_fn
                    );
                    let src_docs = source.doc_comments.clone();
                    let mut args = source.args.clone();
                    let src_ret = source.ret.clone();
                    let mut touched: HashSet<String> = HashSet::new();
                    let mut out_fields: Vec<Variable> = Vec::new();
                    let mut out_arg_names: Vec<String> = Vec::new();
                    for arg_override in proj.args {
                        match arg_override {
                            ApiProjArg::Out(arg_name) => {
                                assert!(
                                    touched.insert(arg_name.clone()),
                                    "{}: vtable api `{}` slot `{}` repeats projection arg `{}`",
                                    def_file,
                                    api.name,
                                    func.name,
                                    arg_name
                                );
                                let idx = args
                                    .iter()
                                    .position(|a| a.name == arg_name)
                                    .unwrap_or_else(|| {
                                        panic!(
                                            "{}: vtable api `{}` slot `{}` marks unknown arg `{}` as [out]",
                                            def_file, api.name, func.name, arg_name
                                        )
                                    });
                                let arg = &mut args[idx];
                                assert!(
                                    arg.pointer
                                        && !arg.const_pointer
                                        && arg.array.is_none()
                                        && arg.slice_elem.is_none()
                                        && arg.array_param.is_none()
                                        && !arg.is_transfer
                                        && !arg.optional
                                        && arg.type_name != "void"
                                        && !opaque_types.contains(&arg.type_name)
                                        && !callback_names.contains(&arg.type_name),
                                    "{}: vtable api `{}` slot `{}` [out] arg `{}` must be a mutable non-opaque value pointer in `{}::{}`",
                                    def_file,
                                    api.name,
                                    func.name,
                                    arg_name,
                                    proj.source_api,
                                    proj.source_fn
                                );
                                arg.pointer = false;
                                out_arg_names.push(arg.name.clone());
                                out_fields.push(arg.clone());
                            }
                            ApiProjArg::Replace(new_arg) => {
                                assert!(
                                    touched.insert(new_arg.name.clone()),
                                    "{}: vtable api `{}` slot `{}` repeats projection arg `{}`",
                                    def_file,
                                    api.name,
                                    func.name,
                                    new_arg.name
                                );
                                let idx = args
                                    .iter()
                                    .position(|a| a.name == new_arg.name)
                                    .unwrap_or_else(|| {
                                        panic!(
                                            "{}: vtable api `{}` slot `{}` replaces unknown arg `{}` in `{}::{}`",
                                            def_file,
                                            api.name,
                                            func.name,
                                            new_arg.name,
                                            proj.source_api,
                                            proj.source_fn
                                        )
                                    });
                                let mut merged = *new_arg;
                                if merged.doc_comments.is_empty() {
                                    merged.doc_comments = args[idx].doc_comments.clone();
                                }
                                args[idx] = merged;
                            }
                        }
                    }

                    if out_fields.is_empty() {
                        assert!(
                            proj.result_struct.is_none(),
                            "{}: vtable api `{}` slot `{}` declares `-> {}` without any [out] args",
                            def_file,
                            api.name,
                            func.name,
                            proj.result_struct.as_deref().unwrap_or("")
                        );
                        func.return_val = src_ret;
                    } else {
                        let result_name = proj.result_struct.unwrap_or_else(|| {
                            panic!(
                                "{}: vtable api `{}` slot `{}` uses [out] args and must declare `-> ResultStruct`",
                                def_file, api.name, func.name
                            )
                        });
                        assert!(
                            existing_types.insert(result_name.clone()),
                            "{}: vtable api `{}` slot `{}` result struct `{}` collides with an existing type",
                            def_file, api.name, func.name, result_name
                        );
                        let mut result_fields: Vec<Variable> = Vec::new();
                        let mut seen_fields: HashSet<String> = HashSet::new();
                        if let Some(mut ret) = src_ret {
                            let ret_field_name = if ret.vtype == VariableType::Regular {
                                ret.type_name.to_snake_case()
                            } else {
                                "value".to_owned()
                            };
                            assert!(
                                !Self::is_c_keyword(&ret_field_name),
                                "{}: result struct `{}` synthesized field `{}` is a C/C++ keyword",
                                def_file,
                                result_name,
                                ret_field_name
                            );
                            assert!(
                                seen_fields.insert(ret_field_name.clone()),
                                "{}: result struct `{}` has duplicate field `{}`",
                                def_file,
                                result_name,
                                ret_field_name
                            );
                            ret.name = ret_field_name;
                            result_fields.push(ret);
                        }
                        for out in out_fields {
                            assert!(
                                !Self::is_c_keyword(&out.name),
                                "{}: result struct `{}` synthesized field `{}` is a C/C++ keyword",
                                def_file,
                                result_name,
                                out.name
                            );
                            assert!(
                                seen_fields.insert(out.name.clone()),
                                "{}: result struct `{}` has duplicate field `{}`",
                                def_file,
                                result_name,
                                out.name
                            );
                            result_fields.push(out);
                        }
                        let attrs = if result_fields.iter().all(is_copy_var) {
                            vec!["Copy".to_owned()]
                        } else {
                            Vec::new()
                        };
                        let field_order = (0..result_fields.len()).map(FieldRef::Var).collect();
                        new_structs.push(Struct {
                            doc_comments: vec![format!(
                                "Result returned by `{}::{}`.",
                                api.name, func.name
                            )],
                            name: result_name.clone(),
                            def_file: def_file.clone(),
                            variables: result_fields,
                            field_order,
                            attributes: attrs,
                            ..Default::default()
                        });
                        func.return_val = Some(Variable {
                            vtype: VariableType::Regular,
                            type_name: result_name,
                            ..Variable::default()
                        });
                    }

                    if func.doc_comments.is_empty() {
                        func.doc_comments = src_docs;
                    }
                    func.function_args = args;
                    func.projected_out_args = out_arg_names;
                    func.func_type = FunctionType::Static;
                }
            }
            def.structs.extend(new_structs);
        }
    }

    /// Second pass: resolve cross-file type kinds (enum/handle/empty-struct) on
    /// function args/returns and assign each function its C name.
    pub fn second_pass(api_defs: &mut [ApiDef], naming: &crate::naming::Naming) {
        Self::resolve_struct_projections(api_defs);
        Self::resolve_api_projections(api_defs);
        let mut enum_names = HashSet::new();
        let mut empty_structs = HashSet::new();
        let mut handle_types = HashSet::new();
        let mut extern_opaque = HashSet::new();
        let mut opaque_views: HashMap<String, String> = HashMap::new();
        let mut callback_names = HashSet::new();
        // `#[attributes(Mirror)]` struct -> the façade module its safe twin is emitted
        // into.
        let mut mirror_defs: Vec<(&Struct, &str)> = Vec::new();
        let mut default_structs = HashSet::new();
        let mut enums_without_zero = HashSet::new();
        let mut opaque_structs = HashSet::new();
        // Regular enum -> its variant names, for checking a tagged union's `[tag(...)]`.
        let mut enum_variants: HashMap<String, Vec<String>> = HashMap::new();

        for api_def in api_defs.iter() {
            for s in &api_def.structs {
                if s.is_handle_type {
                    handle_types.insert(s.name.to_owned());
                }
                if s.is_opaque() {
                    opaque_structs.insert(s.name.to_owned());
                }
                if s.variables.is_empty() && !s.is_handle_type {
                    empty_structs.insert(s.name.to_owned());
                }
                if s.is_mirror() {
                    mirror_defs.push((s, &api_def.base_filename));
                }
                if s.has_attribute("Default") {
                    default_structs.insert(s.name.to_owned());
                }
            }
            for e in &api_def.enums {
                enum_names.insert(e.name.to_owned());
                if e.enum_type == EnumType::Regular {
                    enum_variants.insert(
                        e.name.to_owned(),
                        e.entries
                            .iter()
                            .map(|entry| entry.name.to_owned())
                            .collect(),
                    );
                }
                if e.enum_type == EnumType::Regular && !Self::enum_has_zero_value(e) {
                    enums_without_zero.insert(e.name.to_owned());
                }
            }
            for ext in &api_def.externs {
                if ext.kind == ExternKind::Opaque {
                    extern_opaque.insert(ext.name.to_owned());
                    if let Some(view) = &ext.view {
                        opaque_views.insert(ext.name.to_owned(), view.to_owned());
                    }
                }
            }
            for cb in &api_def.callbacks {
                callback_names.insert(cb.name.to_owned());
            }
        }

        let raii_handles = if mirror_defs.is_empty() {
            HashMap::new()
        } else {
            crate::rust_gen::RustGen::raii_handle_facades(api_defs)
        };
        let mirrors = Self::resolve_mirrors(&mirror_defs, &raii_handles);

        for api_def in api_defs.iter_mut() {
            let local_enums: HashSet<String> =
                api_def.enums.iter().map(|e| e.name.to_owned()).collect();
            for s in &mut api_def.structs {
                // A struct value field typed by an extern opaque dep must spell
                // verbatim too, so flag it the same way as a function-field arg.
                for var in &mut s.variables {
                    if extern_opaque.contains(&var.type_name) {
                        var.is_extern_opaque = true;
                    }
                }
                Self::validate_tagged_unions(s, &enum_variants, &local_enums);
                // Must run after the extern opaque annotation above, which the
                // validation reads to reject a pointer to an uninhabited host type.
                if s.is_mirror() {
                    // A by-value field that is itself a mirrored config records its twin.
                    for var in &mut s.variables {
                        if !var.pointer && !var.const_pointer {
                            if let Some(nested) = mirrors.get(&var.type_name) {
                                var.mirror = Some(nested.clone());
                            }
                        }
                    }
                    Self::validate_mirror_struct(s, &enums_without_zero, &opaque_structs);
                }
                for func in &mut s.functions {
                    Self::reject_bare_sized_arrays(func);
                    func.c_name = naming.c_func(&s.name.to_snake_case(), &func.name);
                    Self::resolve_function_kinds(
                        func,
                        &enum_names,
                        &handle_types,
                        &empty_structs,
                        &extern_opaque,
                        &callback_names,
                    );
                }
            }
            // An `api <Domain>` block's free functions are spelled `fl_<domain>_<fn>`.
            // A `#[attributes(service)]` block is the exception: its slot name is
            // the exported C symbol, so no second `fl_<domain>_` re-prefix.
            for api in &mut api_def.apis {
                let is_service = api.is_service;
                for func in &mut api.functions {
                    Self::reject_bare_sized_arrays(func);
                    func.c_name = if is_service {
                        func.name.clone()
                    } else {
                        naming.c_api_func(&api.name.to_snake_case(), &func.name)
                    };
                    Self::resolve_function_kinds(
                        func,
                        &enum_names,
                        &handle_types,
                        &empty_structs,
                        &extern_opaque,
                        &callback_names,
                    );
                    // A slot arg typed by a `#[attributes(Mirror)]` struct records the
                    // façade module holding the safe twin.
                    for arg in &mut func.function_args {
                        if let Some(mirror) = mirrors.get(&arg.type_name) {
                            arg.mirror = Some(mirror.clone());
                        }
                        arg.has_default = default_structs.contains(&arg.type_name);
                    }
                }
            }
            // A callback's args/return resolve cross-file exactly like a function's;
            // callbacks have no C name to assign.
            for cb in &mut api_def.callbacks {
                Self::reject_sized_array_values(
                    &cb.name,
                    &cb.function_args,
                    cb.return_val.as_ref(),
                );
                Self::resolve_arg_ret_kinds(
                    &mut cb.function_args,
                    cb.return_val.as_mut(),
                    &enum_names,
                    &handle_types,
                    &empty_structs,
                    &extern_opaque,
                    &callback_names,
                );
            }
        }

        for api_def in api_defs.iter_mut() {
            for api in &mut api_def.apis {
                for func in &mut api.functions {
                    for arg in &mut func.function_args {
                        arg.opaque_view = opaque_views.get(&arg.type_name).cloned();
                    }
                }
            }
        }

        Self::validate_vtable_apis(api_defs, naming);
    }

    fn is_c_keyword(ident: &str) -> bool {
        matches!(
            ident,
            // C11/C23 keywords & underscore keywords
            "auto"
                | "break"
                | "case"
                | "char"
                | "const"
                | "continue"
                | "default"
                | "do"
                | "double"
                | "else"
                | "enum"
                | "extern"
                | "float"
                | "for"
                | "goto"
                | "if"
                | "inline"
                | "int"
                | "long"
                | "register"
                | "restrict"
                | "return"
                | "short"
                | "signed"
                | "sizeof"
                | "static"
                | "struct"
                | "switch"
                | "typedef"
                | "union"
                | "unsigned"
                | "void"
                | "volatile"
                | "while"
                | "bool"
                | "true"
                | "false"
                | "nullptr"
                | "alignas"
                | "alignof"
                | "constexpr"
                | "static_assert"
                | "thread_local"
                | "typeof"
                | "typeof_unqual"
                | "_Alignas"
                | "_Alignof"
                | "_Atomic"
                | "_BitInt"
                | "_Bool"
                | "_Complex"
                | "_Decimal32"
                | "_Decimal64"
                | "_Decimal128"
                | "_Generic"
                | "_Imaginary"
                | "_Noreturn"
                | "_Static_assert"
                | "_Thread_local"
                // Standard header macros pulled into generated headers
                | "assert"
                | "offsetof"
                | "NULL"
                | "EOF"
                // C++ keywords (headers carry extern "C" for C++ consumers)
                | "and"
                | "and_eq"
                | "asm"
                | "bitand"
                | "bitor"
                | "catch"
                | "char8_t"
                | "char16_t"
                | "char32_t"
                | "class"
                | "co_await"
                | "co_return"
                | "co_yield"
                | "compl"
                | "concept"
                | "const_cast"
                | "consteval"
                | "constinit"
                | "decltype"
                | "delete"
                | "dynamic_cast"
                | "explicit"
                | "export"
                | "friend"
                | "mutable"
                | "namespace"
                | "new"
                | "noexcept"
                | "not"
                | "not_eq"
                | "operator"
                | "or"
                | "or_eq"
                | "private"
                | "protected"
                | "public"
                | "reinterpret_cast"
                | "requires"
                | "static_cast"
                | "template"
                | "this"
                | "throw"
                | "try"
                | "typeid"
                | "typename"
                | "using"
                | "virtual"
                | "wchar_t"
                | "xor"
                | "xor_eq"
        )
    }

    pub(crate) fn vtable_scope_end<'a>(api: &'a Api, begin_fn: &Function) -> Option<&'a Function> {
        let ends: Vec<&Function> = api
            .functions
            .iter()
            .filter(|f| f.is_scope_end && f.function_args.is_empty() && f.return_val.is_none())
            .collect();
        if ends.is_empty() {
            return None;
        }
        if let Some(explicit_end) = begin_fn.scope_end.as_deref() {
            return ends.into_iter().find(|f| f.name == explicit_end);
        }
        let begin_base = begin_fn
            .name
            .strip_suffix("_impl")
            .unwrap_or(&begin_fn.name);
        if let Some(stem) = begin_base.strip_prefix("begin_") {
            let expected = format!("end_{}", stem);
            return ends
                .into_iter()
                .find(|f| f.name.strip_suffix("_impl").unwrap_or(&f.name) == expected);
        }
        if let Some(stem) = begin_base.strip_prefix("push_") {
            let expected = format!("pop_{}", stem);
            return ends
                .into_iter()
                .find(|f| f.name.strip_suffix("_impl").unwrap_or(&f.name) == expected);
        }
        if begin_base == "begin" {
            return ends
                .into_iter()
                .find(|f| f.name.strip_suffix("_impl").unwrap_or(&f.name) == "end");
        }
        None
    }

    fn validate_vtable_apis(api_defs: &[ApiDef], naming: &crate::naming::Naming) {
        let mut c_names: HashMap<String, String> = HashMap::new();
        let mut type_names: HashMap<String, String> = HashMap::new();
        for def in api_defs {
            for s in &def.structs {
                type_names.insert(s.name.clone(), format!("struct `{}`", s.name));
            }
            for e in &def.enums {
                type_names.insert(e.name.clone(), format!("enum `{}`", e.name));
            }
            for cb in &def.callbacks {
                type_names.insert(cb.name.clone(), format!("callback `{}`", cb.name));
            }
            for ext in &def.externs {
                type_names.insert(ext.name.clone(), format!("extern `{}`", ext.name));
            }
            for api in &def.apis {
                if api.vtable.is_some() {
                    continue;
                }
                type_names.insert(api.name.clone(), format!("api `{}`", api.name));
                for func in &api.functions {
                    let owner = format!("{}::{}", api.name, func.name);
                    c_names.insert(func.c_name.clone(), owner.clone());
                    let call_name = crate::c_gen::c_call_name(api, func);
                    c_names.insert(call_name, owner.clone());
                    if let Some(typed_macro) = crate::c_gen::direct_typed_macro_name(api, func) {
                        c_names.insert(typed_macro, owner);
                    }
                }
            }
        }

        let mut service_names: HashMap<String, (String, bool)> = HashMap::new();
        for def in api_defs {
            for api in &def.apis {
                let Some(spec) = &api.vtable else {
                    continue;
                };
                if let Some(version) = spec.version {
                    assert!(
                        version <= MAX_VTABLE_VERSION,
                        "{}: vtable api `{}` `version` must be <= {} (got {})",
                        def.filename,
                        api.name,
                        MAX_VTABLE_VERSION,
                        version
                    );
                    let has_version_suffix =
                        spec.service_name
                            .rsplit_once(".v")
                            .is_some_and(|(_, suffix)| {
                                !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit())
                            });
                    assert!(
                        !has_version_suffix,
                        "{}: versioned vtable api `{}` service id `{}` must not already end in `.v<digits>`",
                        def.filename, api.name, spec.service_name
                    );
                    for v in 1..=version {
                        let compat = format!("{}.v{}", spec.service_name, v);
                        if let Some((prev_api, _)) =
                            service_names.insert(compat.clone(), (api.name.clone(), true))
                        {
                            panic!(
                                "{}: vtable api `{}` service name `{}` collides with `{}`",
                                def.filename, api.name, compat, prev_api
                            );
                        }
                    }
                } else if let Some((prev_api, prev_versioned)) =
                    service_names.insert(spec.service_name.clone(), (api.name.clone(), false))
                {
                    if prev_versioned {
                        panic!(
                            "{}: vtable api `{}` service name `{}` collides with versioned `{}`",
                            def.filename, api.name, spec.service_name, prev_api
                        );
                    }
                }
                if let Some(prev) =
                    type_names.insert(api.name.clone(), format!("vtable api `{}`", api.name))
                {
                    panic!(
                        "{}: vtable api `{}` collides with {}",
                        def.filename, api.name, prev
                    );
                }
                assert!(
                    api.frame_context.is_none(),
                    "{}: vtable api `{}` does not support #[frame_context]",
                    def.filename,
                    api.name
                );
                assert!(
                    !api.is_thread_safe,
                    "{}: vtable api `{}` does not support #[attributes(thread_safe)]",
                    def.filename, api.name
                );

                let prefix = spec
                    .macro_prefix
                    .as_deref()
                    .unwrap_or(naming.func_prefix.as_ref());
                let struct_stem = naming.c_type(&api.name).to_shouty_snake_case();
                let meta_macros: Vec<String> = if spec.version.is_some() {
                    vec![
                        format!("{struct_stem}_VERSION"),
                        format!("{struct_stem}_SERVICE"),
                    ]
                } else {
                    vec![format!("{struct_stem}_SERVICE_NAME")]
                };
                for meta in meta_macros {
                    if let Some(prev) =
                        c_names.insert(meta.clone(), format!("{} metadata", api.name))
                    {
                        panic!(
                            "{}: vtable C metadata macro `{}` for `{}` collides with `{}`",
                            def.filename, meta, api.name, prev
                        );
                    }
                }
                let inline_stem = format!("{}_call", naming.c_type(&api.name).to_snake_case());
                let facade_emits = crate::rust_gen::RustGen::facade_emits_api(api);
                let mut rust_fields: HashSet<String> = ["ctx".to_owned()].into_iter().collect();
                let mut rust_methods =
                    crate::rust_gen::RustGen::vtable_reserved_method_names(spec.version.is_some());
                let mut guard_names: HashMap<String, &str> = HashMap::new();
                let mut guard_ends: HashSet<&str> = HashSet::new();
                let mut paired_ends: HashSet<&str> = HashSet::new();

                let borrowed = crate::vtable_host_gen::borrowed_structs(def, api_defs);
                let borrowed_refs: HashSet<&str> =
                    borrowed.iter().map(|s| s.name.as_str()).collect();
                let mut prev_since = 1u32;
                for func in &api.functions {
                    if let Some(version) = spec.version {
                        let slot_since = func.since.unwrap_or(1);
                        assert!(
                            slot_since >= 1 && slot_since <= version,
                            "{}: vtable api `{}` slot `{}` has out-of-range [since({})] for version = {}",
                            def.filename, api.name, func.name, slot_since, version
                        );
                        assert!(
                            slot_since >= prev_since,
                            "{}: vtable api `{}` slot `{}` has out-of-order [since({})] after [since({})]; slots must be append-only",
                            def.filename, api.name, func.name, slot_since, prev_since
                        );
                        prev_since = slot_since;
                    } else {
                        assert!(
                            func.since.is_none(),
                            "{}: vtable api `{}` slot `{}` uses [since({})], which requires `version = N` on #[vtable(...)]",
                            def.filename, api.name, func.name, func.since.unwrap()
                        );
                    }
                    assert!(
                        func.name != "ctx",
                        "{}: vtable api `{}` slot cannot be named `ctx` (reserved for vtable context pointer)",
                        def.filename, api.name
                    );
                    assert!(
                        !Self::is_c_keyword(&func.name),
                        "{}: vtable api `{}` slot `{}` is a C keyword",
                        def.filename,
                        api.name,
                        func.name
                    );
                    assert!(
                        func.frame_guard.is_none(),
                        "{}: vtable api `{}` slot `{}` does not support [frame]",
                        def.filename,
                        api.name,
                        func.name
                    );
                    assert!(
                        !func.is_drop,
                        "{}: vtable api `{}` slot `{}` does not support [drop]",
                        def.filename, api.name, func.name
                    );
                    assert!(
                        !func.is_retained,
                        "{}: vtable api `{}` slot `{}` does not support [retained]",
                        def.filename, api.name, func.name
                    );
                    assert!(
                        !func.is_status,
                        "{}: vtable api `{}` slot `{}` does not support [status]",
                        def.filename, api.name, func.name
                    );
                    assert!(
                        !func.is_transfer && func.transfer_free.is_none(),
                        "{}: vtable api `{}` slot `{}` does not support [transfer]",
                        def.filename,
                        api.name,
                        func.name
                    );
                    assert!(
                        func.is_scope_begin || !crate::rust_gen::RustGen::is_option_shape(func),
                        "{}: vtable api `{}` slot `{}` does not support bool+out-param Option lowering",
                        def.filename, api.name, func.name
                    );

                    for arg in &func.function_args {
                        assert!(
                            arg.name != "ctx",
                            "{}: vtable api `{}` slot `{}` parameter cannot be named `ctx` (collides with leading `void* ctx`)",
                            def.filename, api.name, func.name
                        );
                        assert!(
                            arg.name != "_fl_vtable__" && arg.name != "vtable__",
                            "{}: vtable api `{}` slot `{}` parameter `{}` collides with generated vtable receiver `_fl_vtable__`",
                            def.filename, api.name, func.name, arg.name
                        );
                        assert!(
                            !arg.is_transfer,
                            "{}: vtable api `{}` slot `{}` parameter `{}` does not support [transfer]",
                            def.filename, api.name, func.name, arg.name
                        );
                        assert!(
                            arg.mirror.is_none(),
                            "{}: vtable api `{}` slot `{}` parameter `{}` cannot use #[attributes(Mirror)] (requires direct-link frame arena); use a plain ABI struct with #[attributes(Default)]",
                            def.filename, api.name, func.name, arg.name
                        );
                        assert!(
                            !(arg.vtype == VariableType::Str && arg.array.is_some()),
                            "{}: vtable api `{}` slot `{}` parameter `{}` cannot use a string array (requires direct-link frame arena)",
                            def.filename, api.name, func.name, arg.name
                        );
                    }

                    if func.is_scope_begin {
                        let end_fn = Self::vtable_scope_end(api, func).unwrap_or_else(|| {
                            panic!(
                                "{}: vtable api `{}` [scope_begin] slot `{}` has no matching 0-arg void [scope_end] slot",
                                def.filename, api.name, func.name
                            )
                        });
                        paired_ends.insert(end_fn.name.as_str());
                        if spec.version.is_some() {
                            let begin_since = func.since.unwrap_or(1);
                            let end_since = end_fn.since.unwrap_or(1);
                            assert!(
                                end_since <= begin_since,
                                "{}: vtable api `{}` [scope_begin] slot `{}` ([since({})]) requires paired [scope_end] slot `{}` ([since({})]) at or before version {}",
                                def.filename, api.name, func.name, begin_since, end_fn.name, end_since, begin_since
                            );
                        }
                        if facade_emits
                            && crate::rust_gen::RustGen::facade_generates(func)
                            && guard_ends.insert(end_fn.name.as_str())
                        {
                            let guard_name =
                                crate::rust_gen::RustGen::vtable_scope_guard_name(api, end_fn);
                            if let Some(prev_end) =
                                guard_names.insert(guard_name.clone(), end_fn.name.as_str())
                            {
                                panic!(
                                    "{}: vtable api `{}` generates duplicate scope guard `{}` (for `{}` and `{}`)",
                                    def.filename,
                                    api.name,
                                    guard_name,
                                    prev_end,
                                    end_fn.name
                                );
                            }
                        }
                    }

                    if func.is_scope_end {
                        assert!(
                            func.function_args.is_empty() && func.return_val.is_none(),
                            "{}: vtable api `{}` [scope_end] slot `{}` must take no arguments and return void",
                            def.filename, api.name, func.name
                        );
                    }

                    let helper_name = format!("{}_{}", inline_stem, func.name);
                    let macro_name = format!("{}_{}", prefix, func.name);
                    let owner = format!("{}::{}", api.name, func.name);
                    if let Some(prev) = c_names.insert(helper_name.clone(), owner.clone()) {
                        panic!(
                            "{}: vtable C helper `{}` for `{}` collides with `{}`",
                            def.filename, helper_name, owner, prev
                        );
                    }
                    if let Some(prev) = c_names.insert(macro_name.clone(), owner.clone()) {
                        panic!(
                            "{}: vtable C macro `{}` for `{}` collides with `{}`; set `prefix = \"...\"` on #[vtable]",
                            def.filename, macro_name, owner, prev
                        );
                    }
                    if crate::c_gen::has_vtable_convenience_macro(api, func) {
                        let short_macro =
                            format!("{}_{}", prefix, func.name.strip_suffix("_impl").unwrap());
                        if let Some(prev) = c_names.insert(short_macro.clone(), owner.clone()) {
                            panic!(
                                "{}: vtable C macro `{}` for `{}` collides with `{}`; set `prefix = \"...\"` on #[vtable]",
                                def.filename, short_macro, owner, prev
                            );
                        }
                    }

                    let raw_field = crate::rust_gen::RustGen::rust_ident(&func.name);
                    assert!(
                        rust_fields.insert(raw_field.clone()),
                        "{}: vtable api `{}` generates duplicate raw Rust field `{}`",
                        def.filename,
                        api.name,
                        raw_field
                    );

                    if facade_emits && crate::rust_gen::RustGen::facade_generates(func) {
                        let omit_scope_end = spec.version.is_some()
                            && crate::rust_gen::RustGen::vtable_scope_end_has_guard(api, func);
                        if !omit_scope_end {
                            let has_shorthand =
                                crate::rust_gen::RustGen::has_vtable_default_shorthand(
                                    func,
                                    &borrowed_refs,
                                );
                            let mut register_method = |name: String| {
                                assert!(
                                    rust_methods.insert(name.clone()),
                                    "{}: vtable api `{}` generates duplicate Rust method `{}`",
                                    def.filename,
                                    api.name,
                                    name
                                );
                            };
                            let base = crate::rust_gen::RustGen::facade_method_name(&func.name);
                            register_method(crate::rust_gen::RustGen::rust_ident(base));
                            if has_shorthand {
                                register_method(crate::rust_gen::RustGen::rust_ident(&format!(
                                    "{base}_with"
                                )));
                            }
                        }
                    }
                }

                for func in &api.functions {
                    if func.is_scope_end {
                        assert!(
                            paired_ends.contains(func.name.as_str()),
                            "{}: vtable api `{}` [scope_end] slot `{}` has no matching [scope_begin] slot",
                            def.filename, api.name, func.name
                        );
                    }
                }
            }
        }
    }

    /// Reject a bare sized array in a signature (param or return): Rust would pass
    /// `[T; N]` by value while C decays it to a pointer and drops const - an ABI
    /// mismatch nothing else diagnoses. Struct fields are fine.
    fn reject_bare_sized_arrays(func: &Function) {
        Self::reject_sized_array_values(&func.name, &func.function_args, func.return_val.as_ref());
    }

    fn reject_sized_array_values(owner: &str, args: &[Variable], ret: Option<&Variable>) {
        for var in args.iter().chain(ret) {
            if matches!(var.array, Some(ArrayType::SizedArray(_))) {
                panic!(
                    "api_gen: `{}`: sized-array value `{}` is ABI-broken in a signature \
                     (Rust passes `[T; N]` by value, C a decayed pointer); spell a read \
                     buffer `[array(T, N)] {}: *const T`",
                    owner, var.name, var.name
                );
            }
        }
    }

    /// Whether a mirrored struct's field lowers to a borrow on its own (&str for
    /// a string, `Option<&T>` for an optional pointer, or `Option<&mut Facade>` for
    /// a mutable pointer to an opaque RAII handle). A nested mirrored field borrows
    /// only transitively, which [`resolve_mirrors`] resolves.
    fn mirror_field_borrows(var: &Variable, raii_handles: &HashMap<&str, (&str, &str)>) -> bool {
        var.vtype == VariableType::Str
            || var.const_pointer
            || crate::rust_gen::RustGen::mirror_field_mut_handle(var, raii_handles).is_some()
    }

    /// Resolve every `#[attributes(Mirror)]` struct into the [`MirrorRef`] a referring
    /// value needs: the façade module its twin is emitted into, whether that twin
    /// carries a lifetime, and whether it contains a mutable RAII handle borrow.
    ///
    /// Both flags are transitive through by-value nested mirrored configs, so this
    /// takes a monotone fixpoint over the finite set of mirrors.
    fn resolve_mirrors(
        mirror_defs: &[(&Struct, &str)],
        raii_handles: &HashMap<&str, (&str, &str)>,
    ) -> HashMap<String, MirrorRef> {
        Self::reject_mirror_cycles(mirror_defs);

        let mut flags: HashMap<&str, (bool, bool)> = mirror_defs
            .iter()
            .map(|(sdef, _)| {
                let mut_handle = sdef.variables.iter().any(|var| {
                    crate::rust_gen::RustGen::mirror_field_mut_handle(var, raii_handles).is_some()
                });
                let borrows = mut_handle
                    || sdef
                        .variables
                        .iter()
                        .any(|var| Self::mirror_field_borrows(var, raii_handles));
                (sdef.name.as_str(), (borrows, mut_handle))
            })
            .collect();

        let mut changed = true;
        while changed {
            changed = false;
            for (sdef, _) in mirror_defs {
                let (mut borrows, mut mut_handle) = flags[sdef.name.as_str()];
                if borrows && mut_handle {
                    continue;
                }
                for var in &sdef.variables {
                    if !var.pointer && !var.const_pointer {
                        if let Some(&(nb, nm)) = flags.get(var.type_name.as_str()) {
                            borrows |= nb;
                            mut_handle |= nm;
                        }
                    }
                }
                if (borrows, mut_handle) != flags[sdef.name.as_str()] {
                    flags.insert(sdef.name.as_str(), (borrows, mut_handle));
                    changed = true;
                }
            }
        }

        mirror_defs
            .iter()
            .map(|(sdef, module)| {
                let (lifetime, has_mut_handle) = flags[sdef.name.as_str()];
                (
                    sdef.name.to_owned(),
                    MirrorRef {
                        module: (*module).to_owned(),
                        lifetime,
                        has_mut_handle,
                    },
                )
            })
            .collect()
    }

    /// Reject a mirrored config that contains itself, directly or through other
    /// mirrors, naming the cycle - otherwise it surfaces as a rustc "recursive type
    /// has infinite size" on generated code.
    fn reject_mirror_cycles(mirror_defs: &[(&Struct, &str)]) {
        let by_name: HashMap<&str, &Struct> = mirror_defs
            .iter()
            .map(|(sdef, _)| (sdef.name.as_str(), *sdef))
            .collect();
        // Depth-first with the active path as the cycle witness; done keeps the walk
        // linear in the number of fields across all mirrors.
        let mut done: HashSet<&str> = HashSet::new();
        for (root, _) in mirror_defs {
            let mut path: Vec<&str> = Vec::new();
            Self::walk_mirror_cycle(root, &by_name, &mut path, &mut done);
        }
    }

    fn walk_mirror_cycle<'a>(
        sdef: &'a Struct,
        by_name: &HashMap<&'a str, &'a Struct>,
        path: &mut Vec<&'a str>,
        done: &mut HashSet<&'a str>,
    ) {
        if done.contains(sdef.name.as_str()) {
            return;
        }
        if let Some(at) = path.iter().position(|n| *n == sdef.name) {
            panic!(
                "api_gen: `#[attributes(Mirror)]` struct `{}` contains itself by value \
                 ({} -> {}); a mirrored config cannot be recursive",
                sdef.name,
                path[at..].join(" -> "),
                sdef.name
            );
        }
        path.push(sdef.name.as_str());
        for var in &sdef.variables {
            if var.pointer || var.const_pointer {
                continue;
            }
            if let Some(nested) = by_name.get(var.type_name.as_str()) {
                Self::walk_mirror_cycle(nested, by_name, path, done);
            }
        }
        path.pop();
        done.insert(sdef.name.as_str());
    }

    /// Whether a plain enum declares a variant with the value 0. An enum that does
    /// not cannot appear by value in a mirrored config struct: the mirror's
    /// Default is the C zero value, and a zero bit pattern that names no variant
    /// is not a legal value of the Rust type.
    fn enum_has_zero_value(edef: &Enum) -> bool {
        zero_variant(edef).is_some()
    }

    /// Reject a `#[attributes(Mirror)]` struct whose fields have no safe spelling,
    /// with a diagnostic naming the field - the generator emits the mirror on the
    /// strength of this check.
    ///
    /// The shapes a mirrored field may take are the ones the emitter lowers: a scalar
    /// string, an optional const pointer, a mutable pointer to an opaque type, a
    /// nested mirrored config, and a plain by-value field.
    fn validate_mirror_struct(
        sdef: &Struct,
        enums_without_zero: &HashSet<String>,
        opaque_structs: &HashSet<String>,
    ) {
        let reject = |field: &str, why: &str| -> ! {
            panic!(
                "api_gen: `#[attributes(Mirror)]` struct `{}`: field `{}` {}",
                sdef.name, field, why
            )
        };
        if !sdef.functions.is_empty() {
            reject(
                &sdef.functions[0].name,
                "is a function field; a mirrored struct carries data only",
            );
        }
        for var in &sdef.variables {
            if var.union_variants.is_some() {
                reject(&var.name, "is a union; no safe mirror spelling exists");
            }
            if var.array.is_some() {
                reject(&var.name, "is an array; no safe mirror spelling exists");
            }
            if var.vtype == VariableType::Str {
                if var.pointer || var.const_pointer {
                    reject(
                        &var.name,
                        "is a string pointer; only a scalar string mirrors",
                    );
                }
                continue;
            }
            if var.const_pointer {
                if var.type_name == "void"
                    || var.is_extern_opaque
                    || opaque_structs.contains(&var.type_name)
                {
                    reject(
                        &var.name,
                        "is an untyped or opaque pointer; no safe reference to it exists",
                    );
                }
                if var.type_name == "char" {
                    // A `*const char` is a NUL-terminated C string, not a reference to
                    // one char, so the optional-pointer lowering (`Option<&c_char>`)
                    // would be safe but meaningless.
                    reject(
                        &var.name,
                        "is a `*const char` C string; mirror it as `String` or lower it \
                         by hand",
                    );
                }
                continue;
            }
            if var.pointer {
                // An `#[attributes(Opaque)]` pointee is the exception: it generates as
                // an uninhabited enum, so there is no safe &mut to the raw pointee. If a
                // unique emitted RAII façade owns it, the twin lowers it to
                // `Option<&'a mut Facade>`; otherwise it passes the raw pointer through
                // and defaults it to null.
                if !opaque_structs.contains(&var.type_name) {
                    reject(
                        &var.name,
                        "is a mutable pointer; a mirrored config is passed by value, so a \
                         caller-writable field has no meaning",
                    );
                }
                continue;
            }
            if enums_without_zero.contains(&var.type_name) {
                reject(
                    &var.name,
                    "is an enum with no 0-valued variant, so the C zero default the \
                     mirror's `Default` reproduces is not a legal value",
                );
            }
        }
    }

    /// Resolve a function's arg/return type kinds against the cross-file type
    /// sets: an enum arg becomes Enum, and a handle/empty-struct arg or return
    /// is flagged. Return values do not take the Enum kind (a returned enum is
    /// spelled like any named type).
    fn resolve_function_kinds(
        func: &mut Function,
        enum_names: &HashSet<String>,
        handle_types: &HashSet<String>,
        empty_structs: &HashSet<String>,
        extern_opaque: &HashSet<String>,
        callback_names: &HashSet<String>,
    ) {
        Self::resolve_arg_ret_kinds(
            &mut func.function_args,
            func.return_val.as_mut(),
            enum_names,
            handle_types,
            empty_structs,
            extern_opaque,
            callback_names,
        );
    }

    /// Resolve cross-file type kinds on a bare arg list + optional return - the
    /// shared core of [`resolve_function_kinds`], reused by callback constructs.
    fn resolve_arg_ret_kinds(
        args: &mut [Variable],
        ret: Option<&mut Variable>,
        enum_names: &HashSet<String>,
        handle_types: &HashSet<String>,
        empty_structs: &HashSet<String>,
        extern_opaque: &HashSet<String>,
        callback_names: &HashSet<String>,
    ) {
        for arg in args {
            if enum_names.contains(&arg.type_name) {
                arg.vtype = VariableType::Enum;
            }
            if callback_names.contains(&arg.type_name) {
                arg.is_callback = true;
            }
            if handle_types.contains(&arg.type_name) {
                arg.is_handle_type = true;
            }
            if empty_structs.contains(&arg.type_name) {
                arg.is_empty_struct = true;
            }
            if extern_opaque.contains(&arg.type_name) {
                arg.is_extern_opaque = true;
            }
        }

        if let Some(ret_var) = ret {
            if handle_types.contains(&ret_var.type_name) {
                ret_var.is_handle_type = true;
            }
            if empty_structs.contains(&ret_var.type_name) {
                ret_var.is_empty_struct = true;
            }
            if extern_opaque.contains(&ret_var.type_name) {
                ret_var.is_extern_opaque = true;
            }
        }
    }
}

impl Struct {
    pub fn has_attribute(&self, attrib: &str) -> bool {
        self.attributes.iter().any(|s| s == attrib)
    }

    /// An opaque struct (`#[attributes(Opaque)]`): api_gen emits only a
    /// forward-declaration; the real body lives in a hand-written internal header.
    /// Used behind a pointer, never laid out by value.
    pub fn is_opaque(&self) -> bool {
        self.has_attribute("Opaque")
    }

    /// A mirrored config struct (`#[attributes(Mirror)]`): besides the raw
    /// `#[repr(C)]` ABI mirror in flowi_sys, api_gen emits a safe twin in the
    /// ergonomic flowi crate - &str where the ABI struct carries an FlString,
    /// `Option<&T>` where it carries an optional const pointer, and
    /// `Option<&mut Facade>` where it carries a mutable pointer to a uniquely
    /// owned emitted RAII opaque handle - and every generated façade slot taking
    /// this struct takes the safe twin instead, lowering it at the call. C-side
    /// emission is unaffected.
    pub fn is_mirror(&self) -> bool {
        self.has_attribute("Mirror")
    }

    /// Whether api_gen emits a C definition/declaration for this struct in the
    /// real-type header: a plain real typedef struct, a handle (integer typedef +
    /// sentinel), or an opaque forward-decl. Every struct the IDL defines is one of
    /// these.
    pub fn emits_typedef_header(&self) -> bool {
        true
    }

    /// A plain real data struct: api_gen owns a full typedef struct { ... }
    /// with a computed field layout. Excludes handles (an integer typedef) and
    /// opaque types (a forward-decl), which emit headers but have no field layout.
    pub fn is_real_type(&self) -> bool {
        !self.is_handle_type && !self.is_opaque()
    }
}

impl Enum {
    /// A real enum: api_gen owns its C definition and emits a real
    /// typedef enum. Every enum the IDL defines is real.
    pub fn is_real_type(&self) -> bool {
        true
    }

    /// Each variant paired with its `[label(...)]`, or None when the enum is not
    /// labelled. The parser admits only all-or-none label sets.
    pub fn labelled_entries(&self) -> Option<Vec<(&EnumEntry, &str)>> {
        if self.entries.is_empty() {
            return None;
        }
        self.entries
            .iter()
            .map(|e| e.label.as_deref().map(|label| (e, label)))
            .collect()
    }

    /// The `[reserved]` variants, or None when the enum reserves none.
    pub fn reserved_entries(&self) -> Option<Vec<&EnumEntry>> {
        let reserved: Vec<&EnumEntry> = self.entries.iter().filter(|e| e.reserved).collect();
        (!reserved.is_empty()).then_some(reserved)
    }

    /// The literal a generator prints for this entry's `= <value>`, or None
    /// when the entry has no value to emit.
    ///
    /// A plain [`EnumValue::Value`] is returned verbatim so its authored spelling
    /// survives (a hex literal stays hex, a bare name stays the name, which C
    /// accepts). An [`EnumValue::OrList`] (All = A | B) is resolved within this
    /// enum and emitted as the combined integer. [`EnumValue::None`] never survives
    /// parsing (auto-numbering fills it in).
    ///
    /// Returns Err when an or-list references an enumerator that is neither a
    /// literal nor a defined name in this enum, or when references form a cycle.
    pub fn entry_value_literal(&self, entry: &EnumEntry) -> Result<Option<String>, String> {
        match &entry.value {
            EnumValue::None => Ok(None),
            EnumValue::Value(v) => Ok(Some(v.clone())),
            EnumValue::OrList(names) => {
                let mut acc = 0u64;
                for name in names {
                    acc |= self.resolve_ref(name, &mut Vec::new())?;
                }
                Ok(Some(acc.to_string()))
            }
        }
    }

    /// Resolve a single or-list reference to its integer value: a numeric
    /// literal parses directly; otherwise it names another enumerator whose
    /// value is resolved recursively (a nested or-list ORs its own members).
    /// visiting tracks the active resolution chain to detect cycles.
    fn resolve_ref(&self, reference: &str, visiting: &mut Vec<String>) -> Result<u64, String> {
        if let Some(v) = parse_enum_literal(reference) {
            return Ok(v);
        }
        if visiting.iter().any(|n| n == reference) {
            return Err(format!(
                "enum `{}`: cyclic reference while resolving enumerator `{}`",
                self.name, reference
            ));
        }
        let entry = self
            .entries
            .iter()
            .find(|e| e.name == reference)
            .ok_or_else(|| {
                format!(
                    "enum `{}`: entry references undefined enumerator `{}`",
                    self.name, reference
                )
            })?;
        match &entry.value {
            EnumValue::None => Ok(0),
            EnumValue::Value(v) => {
                visiting.push(reference.to_owned());
                let resolved = self.resolve_ref(v, visiting);
                visiting.pop();
                resolved
            }
            EnumValue::OrList(names) => {
                visiting.push(reference.to_owned());
                let mut acc = 0u64;
                for name in names {
                    match self.resolve_ref(name, visiting) {
                        Ok(v) => acc |= v,
                        Err(e) => {
                            visiting.pop();
                            return Err(e);
                        }
                    }
                }
                visiting.pop();
                Ok(acc)
            }
        }
    }
}

/// C spelling for an IDL primitive scalar name (stdint widths, for deterministic
/// output). f32/f64/bool/void map to their C keywords; u32/i16/... map
/// to the matching `uint*_t`/`int*_t`.
pub fn c_primitive(type_name: &str) -> Cow<'_, str> {
    match type_name {
        "f32" => "float".into(),
        "f64" => "double".into(),
        "bool" => "bool".into(),
        "void" => "void".into(),
        "char" => "char".into(),
        "usize" => "size_t".into(),
        "isize" => "ptrdiff_t".into(),
        _ => {
            if let Some(width) = type_name.strip_prefix('u') {
                format!("uint{}_t", width).into()
            } else if let Some(width) = type_name.strip_prefix('i') {
                format!("int{}_t", width).into()
            } else {
                type_name.to_owned().into()
            }
        }
    }
}

/// Parse an enum-value literal to its numeric value for auto-number reseeding.
/// Accepts decimal (256) and hex (0x10 / 0X10); returns None for anything
/// the reseed can't interpret (a symbolic reference, or an out-of-range literal).
fn parse_enum_literal(v: &str) -> Option<u64> {
    let v = v.trim();
    if let Some(hex) = v.strip_prefix("0x").or_else(|| v.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        v.parse::<u64>().ok()
    }
}

impl Variable {
    pub fn get_c_primitive_type(&self) -> Cow<'_, str> {
        c_primitive(&self.type_name)
    }
}

/// Structs that own functions (and aren't context markers) - the set the
/// function/handle generators iterate. Sorted for deterministic output.
pub fn get_structs_with_functions(api_defs: &[ApiDef]) -> Vec<&Struct> {
    let mut data: Vec<&Struct> = api_defs
        .iter()
        .flat_map(|api_def| api_def.structs.iter())
        .filter(|s| !s.functions.is_empty())
        .collect();

    data.sort_by(|a, b| a.name.cmp(&b.name));
    data
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_primitive_ok() {
        assert!(is_primitive("i32"));
    }

    #[test]
    fn test_primitive_false() {
        assert!(!is_primitive("dummy"));
    }

    #[test]
    fn char_is_a_primitive() {
        assert!(is_primitive("char"));
        assert_eq!(c_primitive("char"), "char");
        assert_eq!(c_primitive("void"), "void");
        assert_eq!(c_primitive("u32"), "uint32_t");
    }

    #[test]
    fn handle_and_opaque_annotations_parse() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "#[handle(u32, invalid = 0xFFFFFFFF)]\n\
             struct ImageHandle {}\n\
             #[attributes(Opaque)]\n\
             struct TextInputState {}",
            "image_handle.def",
            &mut api_def,
        );

        let handle = api_def
            .structs
            .iter()
            .find(|s| s.name == "ImageHandle")
            .expect("handle parsed");
        assert!(handle.is_handle_type, "#[handle(...)] sets is_handle_type");
        let spec = handle.handle.as_ref().expect("handle spec");
        assert_eq!(spec.int_type, "u32");
        assert_eq!(spec.invalid, "0xFFFFFFFF");
        assert!(handle.emits_typedef_header());
        assert!(!handle.is_real_type());

        let opaque = api_def
            .structs
            .iter()
            .find(|s| s.name == "TextInputState")
            .expect("opaque parsed");
        assert!(opaque.is_opaque(), "#[attributes(Opaque)] marks it opaque");
        assert!(opaque.emits_typedef_header());
        assert!(!opaque.is_real_type());
    }

    #[test]
    fn service_attribute_and_scope_markers_parse() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "struct Arena {}\n\
             struct TempArena { arena: *Arena, pos: u64 }\n\
             #[attributes(service)]\n\
             api Arena {\n\
                 arena_create(reserved_size: u64, file: *const char, line: i32) -> *Arena\n\
                 arena_alloc_raw(arena: *Arena, size: u64, alignment: u64) -> *void\n\
                 [scope_begin] arena_temp_begin(arena: *Arena) -> TempArena\n\
                 [scope_end] arena_temp_end(temp: TempArena)\n\
             }",
            "arena.def",
            &mut api_def,
        );

        assert!(
            api_def.is_service(),
            "#[attributes(service)] sets is_service"
        );
        assert!(api_def.apis[0].is_service);

        let funcs = &api_def.apis[0].functions;
        assert!(funcs[2].is_scope_begin);
        assert!(funcs[3].is_scope_end);

        let mut plain = ApiDef::default();
        ApiParser::parse_string(
            "api Cursor { set_visible(visible: bool) }",
            "cursor.def",
            &mut plain,
        );
        assert!(!plain.is_service());
        assert_eq!(
            plain.module, "ui",
            "non-service defs keep the default module"
        );
    }

    #[test]
    fn ownership_annotations_parse() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "struct Widget {}\n\
             #[attributes(service, thread_safe)]\n\
             api Blob {\n\
                 [transfer(free = widget_free)] widget_new(size: u64) -> *Widget\n\
                 widget_free([transfer] w: *Widget)\n\
                 [status] parse(text: String, out: *u64) -> i32\n\
                 [thread_safe] ping()\n\
             }",
            "blob.def",
            &mut api_def,
        );

        assert!(api_def.apis[0].is_service);
        assert!(
            api_def.apis[0].is_thread_safe,
            "the block `thread_safe` attribute threads onto the api"
        );

        let funcs = &api_def.apis[0].functions;
        assert!(funcs[0].is_transfer);
        assert_eq!(funcs[0].transfer_free.as_deref(), Some("widget_free"));
        assert!(
            funcs[1].function_args[0].is_transfer,
            "the param-level [transfer] marks the arg for move"
        );
        assert!(
            !funcs[1].is_transfer,
            "a param marker is not a return marker"
        );
        assert!(funcs[2].is_status);
        assert!(funcs[3].is_thread_safe);
    }

    /// A bare `[transfer]` on a return parses with no free slot - the wrapper
    /// emitter turns that into a hard-fail, but the parser records it faithfully.
    #[test]
    fn bare_transfer_return_has_no_free_slot() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "struct Widget {}\n\
             #[attributes(service)]\n\
             api Blob { [transfer] widget_new() -> *Widget }",
            "blob.def",
            &mut api_def,
        );
        let f = &api_def.apis[0].functions[0];
        assert!(f.is_transfer);
        assert_eq!(f.transfer_free, None);
    }

    #[test]
    fn pointer_primitive_fields_parse() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "struct Span { text: *const char, blob: *const void, scratch: *void }",
            "span.def",
            &mut api_def,
        );
        let s = &api_def.structs[0];
        assert_eq!(s.variables[0].type_name, "char");
        assert!(s.variables[0].const_pointer && !s.variables[0].pointer);
        assert_eq!(s.variables[1].type_name, "void");
        assert!(s.variables[1].const_pointer);
        assert_eq!(s.variables[2].type_name, "void");
        assert!(s.variables[2].pointer && !s.variables[2].const_pointer);
        assert!(s
            .variables
            .iter()
            .all(|v| v.vtype == VariableType::Primitive));
    }

    #[test]
    fn def_classification_routes_domains() {
        let mut real = ApiDef::default();
        ApiParser::parse_string(
            "enum CursorShape { Arrow = 0, Hand = 1, }\n\
             #[attributes(Copy)]\nstruct Cursor { shape: CursorShape }",
            "cursor.def",
            &mut real,
        );
        assert!(real.has_real_types(), "a prefix-free type is a real type");
        assert!(!real.has_apis(), "this def authors no api block");

        let mut api = ApiDef::default();
        ApiParser::parse_string(
            "api Cursor { set_visible(visible: bool) }",
            "cursor.def",
            &mut api,
        );
        assert!(api.has_apis(), "an api block authors a direct API");
    }

    #[test]
    fn hex_enum_value_reseeds_auto_number_counter() {
        assert_eq!(parse_enum_literal("256"), Some(256));
        assert_eq!(parse_enum_literal("0x10"), Some(16));
        assert_eq!(parse_enum_literal("0X10"), Some(16));
        assert_eq!(parse_enum_literal("Foo"), None);

        let value_of = |entry: &EnumEntry| match &entry.value {
            EnumValue::Value(v) => v.clone(),
            other => panic!("expected a scalar enum value, got {other:?}"),
        };

        let mut hex_def = ApiDef::default();
        ApiParser::parse_string("enum Foo { A, B = 0x10, C, }", "foo.def", &mut hex_def);
        let foo = &hex_def.enums[0].entries;
        assert_eq!(value_of(&foo[0]), "0", "A auto-numbers from 0");
        assert_eq!(
            value_of(&foo[1]),
            "0x10",
            "B keeps its explicit hex literal"
        );
        assert_eq!(value_of(&foo[2]), "17", "C continues at hex_value + 1");

        let mut dec_def = ApiDef::default();
        ApiParser::parse_string(
            "enum RpKey { Space = 32, Escape = 256, Enter, }",
            "rpkey.def",
            &mut dec_def,
        );
        let keys = &dec_def.enums[0].entries;
        assert_eq!(value_of(&keys[1]), "256", "Escape keeps its decimal value");
        assert_eq!(value_of(&keys[2]), "257", "Enter continues at 256 + 1");

        let mut seq_def = ApiDef::default();
        ApiParser::parse_string(
            "enum Shape { Arrow = 0, Hand = 1, Beam, }",
            "shape.def",
            &mut seq_def,
        );
        let shapes = &seq_def.enums[0].entries;
        assert_eq!(value_of(&shapes[0]), "0");
        assert_eq!(value_of(&shapes[1]), "1");
        assert_eq!(
            value_of(&shapes[2]),
            "2",
            "sequential auto-number unaffected"
        );
    }

    #[test]
    fn api_block_parses_free_functions_and_varargs() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "/// Cursor control.\n\
             api Cursor {\n\
                 /// Request a shape.\n\
                 set(cursor: Cursor)\n\
                 get_requested() -> Cursor\n\
                 set_visible(visible: bool)\n\
                 get_visible() -> bool\n\
             }\n\
             api Format {\n\
                 frame_string(fmt: *const char, ...) -> String\n\
             }",
            "cursor.def",
            &mut api_def,
        );
        ApiParser::second_pass(std::slice::from_mut(&mut api_def), &crate::naming::FL);

        assert!(api_def.has_apis(), "the def authors api blocks");
        assert_eq!(api_def.apis.len(), 2);

        let cursor = api_def
            .apis
            .iter()
            .find(|a| a.name == "Cursor")
            .expect("Cursor api");
        assert_eq!(cursor.doc_comments, vec!["Cursor control."]);
        assert_eq!(cursor.functions.len(), 4);

        let set = &cursor.functions[0];
        assert_eq!(set.name, "set");
        assert_eq!(set.c_name, "fl_cursor_set", "body spelled fl_<domain>_<fn>");
        assert_eq!(set.doc_comments, vec!["Request a shape."]);
        assert_eq!(set.function_args.len(), 1);
        assert_eq!(set.function_args[0].name, "cursor");
        assert_eq!(set.function_args[0].type_name, "Cursor");
        assert!(!set.has_varargs);

        let get = &cursor.functions[1];
        assert!(
            get.function_args.is_empty(),
            "a no-arg api fn has zero args, not a self"
        );
        assert_eq!(get.return_val.as_ref().expect("ret").type_name, "Cursor");

        let format = api_def
            .apis
            .iter()
            .find(|a| a.name == "Format")
            .expect("Format api");
        let fs = &format.functions[0];
        assert_eq!(fs.c_name, "fl_format_frame_string");
        assert!(fs.has_varargs, "the trailing ... sets has_varargs");
        assert_eq!(
            fs.function_args.len(),
            1,
            "varargs is dropped from explicit args"
        );
        assert_eq!(fs.function_args[0].type_name, "char");
        assert!(fs.function_args[0].const_pointer);
        assert_eq!(
            fs.return_val.as_ref().expect("ret").vtype,
            VariableType::Str
        );
    }

    #[test]
    fn the_zero_variant_follows_c_sequential_numbering() {
        let zero_of = |src: &str| {
            let mut api_def = ApiDef::default();
            ApiParser::parse_string(src, "t.def", &mut api_def);
            zero_variant(&api_def.enums[0]).map(str::to_owned)
        };

        assert_eq!(zero_of("enum A {\n Any,\n One,\n}").as_deref(), Some("Any"));
        assert_eq!(
            zero_of("enum A {\n Loud = 1,\n Quiet = 0,\n}").as_deref(),
            Some("Quiet")
        );
        // B is 2 by sequence, not 0 by position.
        assert_eq!(zero_of("enum A {\n A = 1,\n B,\n}"), None);
        assert_eq!(zero_of("enum A {\n A = 1,\n B = 2,\n}"), None);
        assert_eq!(
            zero_of("enum A {\n A = 0x0,\n B = 0x10000,\n}").as_deref(),
            Some("A")
        );
    }

    #[test]
    fn an_extern_opaque_view_reaches_the_args_naming_it() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "#[view(flowi::Arena)]\n\
             extern opaque FlArena\n\
             extern opaque UiCtx\n\
             api Demozoo { get(id: u32, arena: *FlArena, ui: *UiCtx) -> u32 }",
            "demozoo.def",
            &mut api_def,
        );
        ApiParser::second_pass(std::slice::from_mut(&mut api_def), &crate::naming::FL);

        assert_eq!(api_def.externs[0].view.as_deref(), Some("flowi::Arena"));
        assert_eq!(api_def.externs[1].view, None);

        let args = &api_def.apis[0].functions[0].function_args;
        assert_eq!(args[1].opaque_view.as_deref(), Some("flowi::Arena"));
        assert_eq!(args[2].opaque_view, None);
    }

    #[test]
    fn extern_opaque_parses_and_resolves_on_fn_fields() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "extern opaque UiCtx\n\
             extern opaque FlArena\n\
             enum Device { Keyboard, Mouse }\n\
             struct Backend {\n\
                 ctx: *void,\n\
                 home: *UiCtx,\n\
                 poll(ctx: *void, ui: *UiCtx) -> bool,\n\
                 clip(ctx: *void, arena: *FlArena) -> Device,\n\
             }",
            "backend.def",
            &mut api_def,
        );
        ApiParser::second_pass(std::slice::from_mut(&mut api_def), &crate::naming::FL);

        assert_eq!(api_def.externs.len(), 2);
        assert_eq!(api_def.externs[0].name, "UiCtx");
        assert_eq!(api_def.externs[0].kind, ExternKind::Opaque);
        assert_eq!(api_def.externs[1].name, "FlArena");

        let backend = api_def
            .structs
            .iter()
            .find(|s| s.name == "Backend")
            .expect("struct");
        assert_eq!(backend.variables.len(), 2, "ctx + home are value fields");
        assert_eq!(
            backend.functions.len(),
            2,
            "poll + clip are function-fields"
        );

        let home = backend
            .variables
            .iter()
            .find(|v| v.name == "home")
            .expect("home field");
        assert!(home.is_extern_opaque, "*UiCtx value field is extern-opaque");
        let ctx_field = backend
            .variables
            .iter()
            .find(|v| v.name == "ctx")
            .expect("ctx field");
        assert!(
            !ctx_field.is_extern_opaque,
            "void* value field is not extern-opaque"
        );

        let poll = &backend.functions[0];
        let ui_arg = poll
            .function_args
            .iter()
            .find(|a| a.name == "ui")
            .expect("ui arg");
        assert!(ui_arg.is_extern_opaque, "*UiCtx arg is extern-opaque");
        let ctx_arg = poll
            .function_args
            .iter()
            .find(|a| a.name == "ctx")
            .expect("ctx arg");
        assert!(!ctx_arg.is_extern_opaque, "void* ctx is not extern-opaque");
        let clip = &backend.functions[1];
        assert!(
            clip.function_args
                .iter()
                .find(|a| a.name == "arena")
                .unwrap()
                .is_extern_opaque
        );
        let ret = clip.return_val.as_ref().expect("ret");
        assert!(
            !ret.is_extern_opaque,
            "a generated enum return is not extern-opaque"
        );
        assert_eq!(ret.vtype, VariableType::Regular);
    }

    #[test]
    fn mod_directives_collect_into_mods() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "#[module(render)]\n\
             mod render_ir\n\
             mod image\n\
             struct Backend { frame: *RenderFrame }",
            "backend.def",
            &mut api_def,
        );
        ApiParser::second_pass(std::slice::from_mut(&mut api_def), &crate::naming::FL);

        assert_eq!(api_def.module, "render", "#[module] sets the output module");
        assert_eq!(
            api_def.mods,
            vec!["render_ir", "image"],
            "mods in declaration order"
        );

        // The referenced-but-unauthored payload stays an ordinary named type; the
        // mod include supplies the definition.
        let frame = &api_def.structs[0].variables[0];
        assert_eq!(frame.type_name, "RenderFrame");
        assert_eq!(frame.vtype, VariableType::Regular);
        assert!(
            !frame.is_extern_opaque,
            "a mod-provided type is not extern-opaque"
        );
    }

    #[test]
    fn callback_parses_with_named_args_and_resolves() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "extern opaque FlVfsEntry\n\
             /// List one entry.\n\
             callback VfsListingCallback(user_data: *void, entry: *const FlVfsEntry) -> bool",
            "vfs_listing.def",
            &mut api_def,
        );
        ApiParser::second_pass(std::slice::from_mut(&mut api_def), &crate::naming::FL);

        assert!(api_def.has_callbacks(), "a callback-only def has callbacks");
        assert_eq!(api_def.callbacks.len(), 1);
        let cb = &api_def.callbacks[0];
        assert_eq!(cb.name, "VfsListingCallback");
        assert_eq!(cb.doc_comments, vec!["List one entry."]);
        assert_eq!(cb.function_args.len(), 2);
        assert!(
            cb.function_args
                .iter()
                .all(|a| a.vtype != VariableType::SelfType),
            "no self receiver"
        );

        let user_data = &cb.function_args[0];
        assert_eq!(user_data.name, "user_data");
        assert_eq!(user_data.type_name, "void");
        assert!(user_data.pointer && !user_data.const_pointer, "*void");

        let entry = &cb.function_args[1];
        assert_eq!(entry.name, "entry");
        assert_eq!(entry.type_name, "FlVfsEntry");
        assert!(entry.const_pointer, "*const FlVfsEntry");
        assert!(
            entry.is_extern_opaque,
            "the extern-opaque arg is flagged by the cross-file pass"
        );

        let ret = cb.return_val.as_ref().expect("bool return");
        assert_eq!(ret.vtype, VariableType::Primitive);
        assert_eq!(ret.type_name, "bool");
    }

    #[test]
    fn manual_marker_on_api_fn_parses() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "api TextInput {\n\
                 [manual] create(capacity: u32) -> u32\n\
                 set(font: u32)\n\
             }",
            "text_input.def",
            &mut api_def,
        );
        ApiParser::second_pass(std::slice::from_mut(&mut api_def), &crate::naming::FL);

        let api = api_def
            .apis
            .iter()
            .find(|a| a.name == "TextInput")
            .expect("api");
        let create = api
            .functions
            .iter()
            .find(|f| f.name == "create")
            .expect("create");
        assert_eq!(
            create.func_type,
            FunctionType::Manual,
            "[manual] marks it Manual"
        );
        assert_eq!(create.c_name, "fl_text_input_create");
        let set = api.functions.iter().find(|f| f.name == "set").expect("set");
        assert_eq!(
            set.func_type,
            FunctionType::Static,
            "unmarked api fn stays Static"
        );
    }

    #[test]
    fn raii_markers_on_api_fn_parse() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "api SelectionSet {\n\
                 [drop] destroy(set: *void)\n\
                 [const] contains(set: *void, id: u64) -> bool\n\
                 [rename(clear)] clear_all(set: *void)\n\
                 set(set: *void, id: u64, selected: bool)\n\
             }",
            "ui_selection.def",
            &mut api_def,
        );
        ApiParser::second_pass(std::slice::from_mut(&mut api_def), &crate::naming::FL);

        let api = api_def
            .apis
            .iter()
            .find(|a| a.name == "SelectionSet")
            .expect("api");

        let destroy = api
            .functions
            .iter()
            .find(|f| f.name == "destroy")
            .expect("destroy");
        assert!(destroy.is_drop, "[drop] flags the destructor");
        assert_eq!(
            destroy.c_name, "fl_selection_set_destroy",
            "c_name unaffected by [drop]"
        );

        let contains = api
            .functions
            .iter()
            .find(|f| f.name == "contains")
            .expect("contains");
        assert!(contains.is_const, "[const] flags the &self slot");
        assert!(!contains.is_drop && contains.rename.is_none());

        let clear = api
            .functions
            .iter()
            .find(|f| f.name == "clear_all")
            .expect("clear_all");
        assert_eq!(
            clear.rename.as_deref(),
            Some("clear"),
            "[rename(clear)] overrides the method name"
        );
        assert_eq!(
            clear.c_name, "fl_selection_set_clear_all",
            "c_name keeps the original slot name"
        );

        let set = api.functions.iter().find(|f| f.name == "set").expect("set");
        assert!(
            !set.is_drop && !set.is_const && set.rename.is_none(),
            "an unmarked slot carries no RAII markers"
        );
    }

    /// Parse one def source through the cross-file pass.
    fn resolved(src: &str, file: &str) -> ApiDef {
        let mut def = ApiDef::default();
        ApiParser::parse_string(src, file, &mut def);
        ApiParser::second_pass(std::slice::from_mut(&mut def), &crate::naming::FL);
        def
    }

    #[test]
    fn mirror_attribute_annotates_referring_slot_args() {
        let def = resolved(
            "#[attributes(Mirror)]\n\
             struct WidgetConfig { id_override: String, tab_index: i32, }\n\
             struct PlainConfig { z: i16, }\n\
             api Button {\n\
                 new_impl(config: WidgetConfig, other: PlainConfig) -> bool\n\
             }",
            "widget_config.def",
        );

        let args = &def.apis[0].functions[0].function_args;
        assert_eq!(
            args[0].mirror,
            Some(MirrorRef {
                module: "widget_config".to_owned(),
                lifetime: true,
                has_mut_handle: false,
            }),
            "a mirrored config arg records its twin's module, and the string field gives it a borrow"
        );
        assert_eq!(
            args[1].mirror, None,
            "an unmirrored config arg is untouched"
        );
    }

    #[test]
    fn mirror_without_borrowed_fields_carries_no_lifetime() {
        let def = resolved(
            "#[attributes(Mirror)]\n\
             struct PlainConfig { z: i16, }\n\
             api Popup { open(config: PlainConfig) }",
            "plain_config.def",
        );
        let mirror = def.apis[0].functions[0].function_args[0]
            .mirror
            .as_ref()
            .expect("mirrored");
        assert!(!mirror.lifetime, "no string or pointer field, no borrow");
    }

    #[test]
    #[should_panic(expected = "no 0-valued variant")]
    fn mirror_rejects_enum_field_without_a_zero_variant() {
        resolved(
            "enum Align { Left = 1, Right = 2, }\n\
             #[attributes(Mirror)]\n\
             struct BadConfig { align: Align, }",
            "bad_config.def",
        );
    }

    #[test]
    fn mirror_field_records_the_nested_twin() {
        let def = resolved(
            "#[attributes(Mirror)]\n\
             struct WidgetConfig { id_override: String, }\n\
             #[attributes(Mirror)]\n\
             struct CheckboxConfig { label_on_left: bool, widget: WidgetConfig, }",
            "widget_config.def",
        );
        let checkbox = def
            .structs
            .iter()
            .find(|s| s.name == "CheckboxConfig")
            .expect("parsed");
        assert_eq!(
            checkbox.variables[1].mirror,
            Some(MirrorRef {
                module: "widget_config".to_owned(),
                lifetime: true,
                has_mut_handle: false,
            }),
            "the nested field records the twin's module, and the twin borrows"
        );
        assert_eq!(
            checkbox.variables[0].mirror, None,
            "a plain by-value field is untouched"
        );
    }

    #[test]
    fn mirror_lifetime_propagates_through_a_nested_twin() {
        let def = resolved(
            "#[attributes(Mirror)]\n\
             struct WidgetConfig { id_override: String, }\n\
             #[attributes(Mirror)]\n\
             struct ProgressConfig { widget: WidgetConfig, }\n\
             #[attributes(Mirror)]\n\
             struct GaugeConfig { progress: ProgressConfig, }\n\
             api Gauge {\n\
             show(config: GaugeConfig)\n\
             }",
            "widget_config.def",
        );
        let arg = &def.apis[0].functions[0].function_args[0];
        assert!(
            arg.mirror.as_ref().expect("mirrored").lifetime,
            "the borrow reaches GaugeConfig two levels up from the string"
        );
    }

    #[test]
    #[should_panic(expected = "contains itself by value")]
    fn mirror_rejects_a_containment_cycle() {
        resolved(
            "#[attributes(Mirror)]\n\
             struct AConfig { b: BConfig, }\n\
             #[attributes(Mirror)]\n\
             struct BConfig { a: AConfig, }",
            "bad_config.def",
        );
    }

    #[test]
    #[should_panic(expected = "mutable pointer")]
    fn mirror_rejects_a_mutable_pointer_field() {
        resolved(
            "#[attributes(Mirror)]\n\
             struct BadConfig { state: *TextInputState, }",
            "bad_config.def",
        );
    }

    #[test]
    fn mirror_admits_a_mutable_pointer_to_an_opaque_type() {
        let def = resolved(
            "#[attributes(Opaque)]\n\
             struct TextInputState {}\n\
             #[attributes(Mirror)]\n\
             struct DropdownConfig { search_state: *TextInputState, }",
            "widget_config.def",
        );
        let dropdown = def
            .structs
            .iter()
            .find(|s| s.name == "DropdownConfig")
            .expect("parsed");
        assert!(
            dropdown.variables[0].pointer,
            "the handle field keeps its raw pointer crossing"
        );
    }

    #[test]
    #[should_panic(expected = "C string")]
    fn mirror_rejects_a_c_string_pointer_field() {
        resolved(
            "#[attributes(Mirror)]\n\
             struct BadConfig { format: *const char, }",
            "bad_config.def",
        );
    }

    #[test]
    #[should_panic(expected = "is a function field")]
    fn mirror_rejects_a_function_field() {
        resolved(
            "#[attributes(Mirror)]\n\
             struct BadConfig { on_click(ud: *void) -> bool, }",
            "bad_config.def",
        );
    }

    #[test]
    #[should_panic(expected = "is a union")]
    fn mirror_rejects_a_union_field() {
        resolved(
            "#[attributes(Mirror)]\n\
             struct BadConfig { payload: union { a: f32, b: i32 }, }",
            "bad_config.def",
        );
    }

    #[test]
    #[should_panic(expected = "is an array")]
    fn mirror_rejects_an_array_field() {
        resolved(
            "#[attributes(Mirror)]\n\
             struct BadConfig { corners: [f32; 4], }",
            "bad_config.def",
        );
    }

    #[test]
    #[should_panic(expected = "is a string pointer")]
    fn mirror_rejects_a_string_pointer_field() {
        resolved(
            "#[attributes(Mirror)]\n\
             struct BadConfig { label: *const String, }",
            "bad_config.def",
        );
    }

    #[test]
    #[should_panic(expected = "untyped or opaque pointer")]
    fn mirror_rejects_a_void_pointer_field() {
        resolved(
            "#[attributes(Mirror)]\n\
             struct BadConfig { user_data: *const void, }",
            "bad_config.def",
        );
    }

    #[test]
    #[should_panic(expected = "untyped or opaque pointer")]
    fn mirror_rejects_an_extern_opaque_pointer_field() {
        resolved(
            "extern opaque FlArena\n\
             #[attributes(Mirror)]\n\
             struct BadConfig { arena: *const FlArena, }",
            "bad_config.def",
        );
    }

    #[test]
    fn array_param_marker_parses() {
        let def = resolved(
            "api Hash { lookup([array(u8, 16)] md5: *const u8, subsong: u16) -> u32 }",
            "hash.def",
        );
        let arg = &def.apis[0].functions[0].function_args[0];
        assert_eq!(arg.array_param, Some(("u8".to_owned(), "16".to_owned())));
        assert!(arg.const_pointer && arg.type_name == "u8" && arg.array.is_none());
    }

    /// The marker only adds the length the pointer type cannot carry.
    #[test]
    #[should_panic(expected = "must be spelled `md5: *const u8`")]
    fn array_param_rejects_a_mismatched_pointer() {
        resolved(
            "api Hash { lookup([array(u8, 16)] md5: *const u16) -> u32 }",
            "hash.def",
        );
    }

    #[test]
    #[should_panic(expected = "positive integer literal")]
    fn array_param_rejects_a_named_length() {
        resolved(
            "api Hash { lookup([array(u8, MD5_LEN)] md5: *const u8) -> u32 }",
            "hash.def",
        );
    }

    #[test]
    #[should_panic(expected = "ABI-broken")]
    fn bare_sized_array_param_is_rejected() {
        resolved("api Hash { lookup(md5: [u8; 16]) -> u32 }", "hash.def");
    }

    #[test]
    #[should_panic(expected = "ABI-broken")]
    fn bare_sized_array_callback_param_is_rejected() {
        resolved("callback HashSink(md5: [u8; 16])", "hash.def");
    }

    #[test]
    fn pairing_annotations_parse() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "#[module(demozoo)]\n\
             #[views(crate::demoscene::data)]\n\
             #[view(crate::demoscene::query::SortOrder, fallback = TitleAz)]\n\
             enum Sort { NameAsc, [from(TitleZa)] NameDesc, }\n\
             #[view(crate::demoscene::catalog::QueryView)]\n\
             #[read(Held)]\n\
             struct Query {\n\
                 [from(entities)] entity_mask: u32,\n\
                 [from(tree)] [with(crate::demozoo_abi::read_tree)] expr: *const u32,\n\
                 expr_count: u32,\n\
                 [fixed(Ready)] status: Status,\n\
             }",
            "demozoo.def",
            &mut api_def,
        );

        assert_eq!(api_def.views.as_deref(), Some("crate::demoscene::data"));

        let sort = &api_def.enums[0];
        let view = sort.view.as_ref().expect("enum view");
        assert_eq!(view.path, "crate::demoscene::query::SortOrder");
        assert_eq!(view.fallback.as_deref(), Some("TitleAz"));
        assert_eq!(sort.entries[0].from_host, None);
        assert_eq!(sort.entries[1].from_host.as_deref(), Some("TitleZa"));

        let query = &api_def.structs[0];
        let view = query.view.as_ref().expect("struct view");
        assert_eq!(view.path, "crate::demoscene::catalog::QueryView");
        assert_eq!(view.fallback, None);
        assert_eq!(query.variables[0].from_host.as_deref(), Some("entities"));
        assert_eq!(query.variables[1].from_host.as_deref(), Some("tree"));
        assert_eq!(
            query.variables[1].with_helper.as_deref(),
            Some("crate::demozoo_abi::read_tree")
        );
        assert_eq!(query.variables[2].name, "expr_count");
        assert_eq!(query.variables[3].fixed.as_deref(), Some("Ready"));
        assert!(query.read);
        assert_eq!(query.read_owned.as_deref(), Some("Held"));
    }

    /// A path is `name(::name)*` and nothing else.
    #[test]
    #[should_panic(expected = "ApiParser: demozoo.def")]
    fn a_trailing_path_separator_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string("#[views(crate::)]", "demozoo.def", &mut api_def);
    }

    #[test]
    #[should_panic(expected = "ApiParser: demozoo.def")]
    fn a_digit_leading_path_segment_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string("#[views(crate::2data)]", "demozoo.def", &mut api_def);
    }

    #[test]
    #[should_panic(expected = "ApiParser: demozoo.def")]
    fn a_quoted_view_path_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "#[view(\"crate::data\")]\nstruct Query { id: u32 }",
            "demozoo.def",
            &mut api_def,
        );
    }

    /// The field attributes live on the struct-field rule only: an api parameter
    /// shares the var rule and stays untouched.
    #[test]
    #[should_panic(expected = "ApiParser: demozoo.def")]
    fn a_field_attribute_on_a_parameter_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "api Demozoo { get([from(id)] work_id: u32) -> u32 }",
            "demozoo.def",
            &mut api_def,
        );
    }

    #[test]
    fn doc_comments_survive_pairing_annotations() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "/// Which orderings exist.\n\
             enum Sort {\n\
                 /// A to Z.\n\
                 [from(TitleAz)] NameAsc,\n\
                 /// Z to A.\n\
                 NameDesc,\n\
             }\n\
             struct Query {\n\
                 /// What to match.\n\
                 text: String,\n\
                 /// Which kinds.\n\
                 [from(entities)] entity_mask: u32,\n\
             }",
            "demozoo.def",
            &mut api_def,
        );

        let sort = &api_def.enums[0];
        assert_eq!(sort.entries[0].doc_comments, ["A to Z."]);
        assert_eq!(sort.entries[0].from_host.as_deref(), Some("TitleAz"));
        assert_eq!(sort.entries[1].doc_comments, ["Z to A."]);

        let query = &api_def.structs[0];
        assert_eq!(query.variables[0].doc_comments, ["What to match."]);
        assert_eq!(query.variables[1].doc_comments, ["Which kinds."]);
        assert_eq!(query.variables[1].from_host.as_deref(), Some("entities"));
    }

    #[test]
    #[should_panic(expected = "pairing annotations apply to value fields only")]
    fn a_pairing_annotation_on_a_union_field_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "struct Event { [from(payload)] body: union { x: u32, y: u32 } }",
            "demozoo.def",
            &mut api_def,
        );
    }

    #[test]
    #[should_panic(expected = "pairing annotations apply to value fields only")]
    fn a_pairing_annotation_on_a_function_field_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "struct Ops { [from(reader)] read(size: u32) -> u32 }",
            "demozoo.def",
            &mut api_def,
        );
    }

    #[test]
    #[should_panic(expected = "is a struct-field annotation, not an enum one")]
    fn a_fixed_annotation_on_an_enum_variant_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "enum Sort { [fixed(Ready)] NameAsc, }",
            "demozoo.def",
            &mut api_def,
        );
    }

    #[test]
    #[should_panic(expected = "pairing annotations apply to value fields only")]
    fn a_fixed_annotation_on_a_union_field_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "struct Event { [fixed(Ready)] body: union { x: u32, y: u32 } }",
            "demozoo.def",
            &mut api_def,
        );
    }

    #[test]
    #[should_panic(expected = "is a struct-field annotation, not an enum one")]
    fn a_with_annotation_on_an_enum_variant_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "enum Sort { [with(crate::read_sort)] NameAsc, }",
            "demozoo.def",
            &mut api_def,
        );
    }

    #[test]
    #[should_panic(expected = "`fallback` is an enum arm")]
    fn a_fallback_on_a_struct_view_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "#[view(crate::data::QueryView, fallback = Empty)]\nstruct Query { id: u32 }",
            "demozoo.def",
            &mut api_def,
        );
    }

    #[test]
    #[should_panic(expected = "one `[from(b)]` per field")]
    fn a_repeated_field_annotation_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "struct Query { [from(a)] [from(b)] id: u32 }",
            "demozoo.def",
            &mut api_def,
        );
    }

    #[test]
    #[should_panic(expected = "one `[read_with(b::c)]` per field")]
    fn a_repeated_read_with_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "struct Query { [read_with(a::b)] [read_with(b::c)] id: u32 }",
            "demozoo.def",
            &mut api_def,
        );
    }

    #[test]
    fn field_annotations_combine_in_any_order() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "struct Query {\n\
                 [from(a)] [read_with(x::y)] id: u32,\n\
                 [read_with(p::q)] [from(b)] [with(m::n)] tag: u32,\n\
             }",
            "demozoo.def",
            &mut api_def,
        );

        let fields = &api_def.structs[0].variables;
        assert_eq!(fields[0].from_host.as_deref(), Some("a"));
        assert_eq!(fields[0].read_with.as_deref(), Some("x::y"));
        assert_eq!(fields[1].from_host.as_deref(), Some("b"));
        assert_eq!(fields[1].with_helper.as_deref(), Some("m::n"));
        assert_eq!(fields[1].read_with.as_deref(), Some("p::q"));
    }

    #[test]
    #[should_panic(expected = "`[read_with(a::b)]` is a struct-field annotation")]
    fn a_read_with_on_an_enum_variant_is_rejected() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "enum Sort { [read_with(a::b)] NameAsc }",
            "demozoo.def",
            &mut api_def,
        );
    }

    #[test]
    fn reads_directive_and_read_marker_parse() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "#[reads(crate::services::demozoo)]\n\
             struct Party { id: u32 }\n\
             #[read]\n\
             struct PartyDetail { id: u32 }",
            "demozoo.def",
            &mut api_def,
        );

        assert_eq!(api_def.reads.as_deref(), Some("crate::services::demozoo"));
        assert!(!api_def.structs[0].read);
        assert!(api_def.structs[1].read);
    }

    #[test]
    fn every_banned_token_is_caught_in_a_plain_comment() {
        let cases = [
            ("// Pointer-only dep (ADR-0035).", "ADR reference"),
            ("extern opaque FlArena // see #123", "issue reference"),
            (
                "// The driver side (vfs_plugin.def).",
                "source-file pointer",
            ),
            (
                "// The hand-written leaf (vfs_api.h).",
                "source-file pointer",
            ),
            (
                "// Exposed to Rust through the generated direct API.",
                "generator-meta phrase",
            ),
            (
                "/// Still caught behind three slashes (ADR-0044).",
                "ADR reference",
            ),
        ];

        for (source, expected) in cases {
            let violations = ApiParser::comment_policy_violations(source);
            assert!(
                violations.iter().any(|v| v.contains(expected)),
                "{source:?} should report {expected:?}, got {violations:?}"
            );
        }
    }

    #[test]
    fn a_clean_plain_comment_parses() {
        assert!(ApiParser::comment_policy_violations("// The scratch arena.").is_empty());

        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "// The scratch arena.\n\
             extern opaque FlArena",
            "demozoo.def",
            &mut api_def,
        );

        assert_eq!(api_def.externs[0].name, "FlArena");
    }

    #[test]
    #[should_panic(expected = "comment policy violation(s) in demozoo.def")]
    fn a_banned_token_in_a_plain_comment_fails_generation() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string_with_policy(
            "// Pointer-only dep (ADR-0035).\n\
             extern opaque FlArena",
            "demozoo.def",
            &mut api_def,
            true,
        );
    }

    #[test]
    fn label_and_reserved_annotate_their_enum_variants() {
        let def = resolved(
            "enum Act {\n    [label(\"Shoulder L\")] ShoulderL = 0,\n    \
             [reserved] [label(\"Menu\")] Menu = 1,\n}",
            "act.def",
        );
        let edef = &def.enums[0];
        let labels: Vec<(&str, &str)> = edef
            .labelled_entries()
            .expect("labelled")
            .into_iter()
            .map(|(e, label)| (e.name.as_str(), label))
            .collect();
        assert_eq!(labels, [("ShoulderL", "Shoulder L"), ("Menu", "Menu")]);
        let reserved: Vec<&str> = edef
            .reserved_entries()
            .expect("reserved")
            .into_iter()
            .map(|e| e.name.as_str())
            .collect();
        assert_eq!(reserved, ["Menu"]);
    }

    #[test]
    fn plain_enum_has_no_labels_and_reserves_nothing() {
        let def = resolved("enum Plain { A = 0, B = 1, }", "plain.def");
        assert!(def.enums[0].labelled_entries().is_none());
        assert!(def.enums[0].reserved_entries().is_none());
    }

    #[test]
    #[should_panic(expected = "labels 1 of its 2 variants")]
    fn enum_labelling_only_some_variants_is_refused() {
        resolved("enum Act { [label(\"Up\")] Up = 0, Down = 1, }", "act.def");
    }

    #[test]
    #[should_panic(expected = "apply to enum variants only")]
    fn label_on_a_struct_field_is_refused() {
        resolved("struct S { [label(\"X\")] x: u32, }", "s.def");
    }

    #[test]
    #[should_panic(expected = "cannot carry")]
    fn reserved_on_a_bitflags_variant_is_refused() {
        resolved(
            "#[attributes(bitflags)]\nenum F { [reserved] A = 1, B = 2, }",
            "f.def",
        );
    }

    #[test]
    fn vtable_attribute_parses_service_name_and_optional_prefix() {
        let def = resolved(
            "#[vtable(\"flowi.ui.v1\")]\n\
             api UiV1 { text(label: String) }\n\
             #[vtable(\"flowi.canvas.v1\", prefix = \"fl_canvas\")]\n\
             api CanvasV1 { rect(x: f32, y: f32) }",
            "ui_v1.def",
        );
        assert_eq!(
            def.apis[0].vtable,
            Some(VtableSpec {
                service_name: "flowi.ui.v1".to_owned(),
                macro_prefix: None,
                version: None,
            })
        );
        assert_eq!(
            def.apis[1].vtable,
            Some(VtableSpec {
                service_name: "flowi.canvas.v1".to_owned(),
                macro_prefix: Some("fl_canvas".to_owned()),
                version: None,
            })
        );
    }

    #[test]
    #[should_panic(expected = "cannot combine #[vtable(...)] with #[attributes(service)]")]
    fn vtable_rejects_service_attribute() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\n#[attributes(service)]\napi UiV1 { ping() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "cannot use C varargs")]
    fn vtable_rejects_varargs() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { log(fmt: *const char, ...) }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "does not support #[frame_context]")]
    fn vtable_rejects_frame_context() {
        resolved(
            "#[frame_context]\n#[vtable(\"flowi.ui.v1\")]\napi UiV1 { ping() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "does not support [status]")]
    fn vtable_rejects_status_slot() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { [status] check() -> i32 }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "does not support [transfer]")]
    fn vtable_rejects_transfer_slot() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { [transfer] make() -> *void }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "cannot use #[attributes(Mirror)]")]
    fn vtable_rejects_mirror_config_arg() {
        resolved(
            "#[attributes(Mirror)]\nstruct BtnConfig { label: String }\n\
             #[vtable(\"flowi.ui.v1\")]\napi UiV1 { button(cfg: BtnConfig) }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "cannot be named `ctx`")]
    fn vtable_rejects_ctx_slot() {
        resolved("#[vtable(\"flowi.ui.v1\")]\napi UiV1 { ctx() }", "bad.def");
    }

    #[test]
    #[should_panic(expected = "parameter cannot be named `ctx`")]
    fn vtable_rejects_ctx_param() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { draw(ctx: f32) }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "is a C keyword")]
    fn vtable_rejects_c_keyword_slot() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { default() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "no matching 0-arg void [scope_end]")]
    fn vtable_rejects_unpaired_scope_begin() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { [scope_begin] begin_row() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "no matching [scope_begin]")]
    fn vtable_rejects_unpaired_scope_end() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { [scope_end] end_row() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "collides with")]
    fn vtable_rejects_colliding_c_macros() {
        resolved(
            "#[vtable(\"flowi.a.v1\")]\napi A { rect() }\n\
             #[vtable(\"flowi.b.v1\")]\napi B { rect() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "expected vtable_service_id")]
    fn vtable_rejects_spaces_in_service_name() {
        resolved(
            "#[vtable(\" flowi.ui.v1 \")]\napi UiV1 { ping() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "does not support [frame]")]
    fn vtable_rejects_frame_slot() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { [frame] ping() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "does not support [drop]")]
    fn vtable_rejects_drop_slot() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { [drop] destroy(h: *void) }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "does not support [retained]")]
    fn vtable_rejects_retained_slot() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { [retained] pin(x: *const u32) }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "cannot use a string array")]
    fn vtable_rejects_string_array_arg() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { tabs(items: [*const String]) }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "does not support bool+out-param Option lowering")]
    fn vtable_rejects_bool_out_param_option_shape() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { try_get(out: *u32) -> bool }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "generates duplicate Rust method `from_raw`")]
    fn vtable_rejects_inherent_method_name_collision() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { from_raw() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "generates duplicate scope guard `UiV1RowScope`")]
    fn vtable_rejects_duplicate_scope_guard_names() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 {\n\
                 [scope_begin] begin_row()\n\
                 [scope_end] end_row()\n\
                 [scope_begin] push_row()\n\
                 [scope_end] pop_row()\n\
             }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "collides with")]
    fn vtable_rejects_macro_collision_with_direct_api() {
        resolved(
            "api Direct { ping() }\n\
             #[vtable(\"flowi.ui.v1\")]\napi UiV1 { direct_ping() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "is a C keyword")]
    fn vtable_rejects_assert_macro_slot() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { assert() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "is a C keyword")]
    fn vtable_rejects_c11_and_cpp_keywords_and_null() {
        for bad in ["_Bool", "class", "NULL"] {
            let result = std::panic::catch_unwind(|| {
                resolved(
                    &format!("#[vtable(\"flowi.ui.v1\")]\napi UiV1 {{ {}() }}", bad),
                    "bad.def",
                );
            });
            assert!(result.is_err(), "expected `{bad}` to be rejected");
        }
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { _Bool() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "collides with generated vtable receiver")]
    fn vtable_rejects_reserved_receiver_param_names() {
        let r = std::panic::catch_unwind(|| {
            resolved(
                "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { ping(vtable__: u32) }",
                "bad.def",
            );
        });
        assert!(r.is_err(), "expected `vtable__` param to be rejected");
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { ping(_fl_vtable__: u32) }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "collides with struct `UiV1`")]
    fn vtable_rejects_api_name_colliding_with_struct() {
        resolved(
            "struct UiV1 { x: u32 }\n#[vtable(\"flowi.ui.v1\")]\napi UiV1 { ping() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "vtable C helper `fl_foo_call_bar`")]
    fn vtable_rejects_helper_collision_with_direct_api() {
        resolved(
            "api FooCall { bar() }\n#[vtable(\"flowi.foo.v1\", prefix = \"fl_foo\")]\napi Foo { bar() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "generates duplicate raw Rust field `self_`")]
    fn vtable_rejects_normalized_rust_ident_collision() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { self()\n self_() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "collides with api `UiV1`")]
    fn vtable_rejects_api_name_colliding_with_direct_api() {
        resolved(
            "api UiV1 { ping() }\n#[vtable(\"flowi.ui.v1\")]\napi UiV1 { pong() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "collides with")]
    fn vtable_rejects_collision_with_direct_typed_call_macro() {
        resolved(
            "struct BarConfig { x: u32 }\n\
             api Foo { bar(cfg: BarConfig) }\n\
             #[vtable(\"flowi.svc.v1\")]\napi Svc { foo_bar_impl() }",
            "bad.def",
        );
    }

    #[test]
    fn struct_and_api_projection_expand_from_reference_defs() {
        let mut upstream = ApiDef::default();
        ApiParser::parse_string(
            "struct Signal { clicked: bool }\n\
             /// Shared widget settings.\n\
             struct WidgetConfig {\n\
                 /// Custom id.\n\
                 id_override: String,\n\
                 tab_index: i32,\n\
                 theme_override: *const u8,\n\
             }\n\
             struct CheckboxConfig {\n\
                 label_on_left: bool,\n\
                 widget: WidgetConfig,\n\
             }\n\
             api Checkbox {\n\
                 /// Draws a checkbox.\n\
                 new_impl(label: String, checked: *bool, config: CheckboxConfig) -> Signal\n\
             }\n\
             api Text {\n\
                 /// Draws text.\n\
                 emit(text: String)\n\
             }",
            "upstream.def",
            &mut upstream,
        );
        let mut plugin = ApiDef::default();
        ApiParser::parse_string(
            "struct PluginWidgetConfig from WidgetConfig {\n\
                 omit theme_override\n\
             }\n\
             struct PluginCheckboxConfig from CheckboxConfig {\n\
                 widget: PluginWidgetConfig,\n\
             }\n\
             #[vtable(\"flowi.widgets.v1\", prefix = \"fl_w1\")]\n\
             api WidgetsV1 {\n\
                 from Checkbox::new_impl as checkbox(\n\
                     [out] checked,\n\
                     config: PluginCheckboxConfig,\n\
                 ) -> CheckboxResult\n\
                 from Text::emit\n\
             }",
            "widgets_v1.def",
            &mut plugin,
        );
        let mut defs = vec![upstream, plugin];
        ApiParser::second_pass(&mut defs, &crate::naming::FL);
        let plugin = &defs[1];

        let pw = plugin
            .structs
            .iter()
            .find(|s| s.name == "PluginWidgetConfig")
            .expect("PluginWidgetConfig");
        assert_eq!(pw.doc_comments, vec!["Shared widget settings."]);
        assert_eq!(
            pw.variables
                .iter()
                .map(|v| v.name.as_str())
                .collect::<Vec<_>>(),
            vec!["id_override", "tab_index"]
        );
        assert_eq!(pw.variables[0].doc_comments, vec!["Custom id."]);

        let pc = plugin
            .structs
            .iter()
            .find(|s| s.name == "PluginCheckboxConfig")
            .expect("PluginCheckboxConfig");
        assert_eq!(pc.variables[1].type_name, "PluginWidgetConfig");

        let res = plugin
            .structs
            .iter()
            .find(|s| s.name == "CheckboxResult")
            .expect("CheckboxResult");
        assert_eq!(
            res.variables
                .iter()
                .map(|v| (v.name.as_str(), v.type_name.as_str()))
                .collect::<Vec<_>>(),
            vec![("signal", "Signal"), ("checked", "bool")]
        );

        let api = &plugin.apis[0];
        let cb = &api.functions[0];
        assert_eq!(cb.name, "checkbox");
        assert_eq!(cb.doc_comments, vec!["Draws a checkbox."]);
        assert!(!cb.function_args[1].pointer);
        assert_eq!(cb.function_args[2].type_name, "PluginCheckboxConfig");
        assert_eq!(cb.return_val.as_ref().unwrap().type_name, "CheckboxResult");

        let emit = &api.functions[1];
        assert_eq!(emit.name, "emit");
        assert_eq!(emit.doc_comments, vec!["Draws text."]);
        assert_eq!(emit.function_args[0].vtype, VariableType::Str);
    }

    #[test]
    #[should_panic(expected = "only supported on #[vtable(...)]")]
    fn api_projection_is_rejected_outside_vtable_blocks() {
        resolved(
            "api Base { ping() }\napi Direct { from Base::ping }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "cannot omit unknown field `missing`")]
    fn struct_projection_rejects_unknown_omit_field() {
        resolved(
            "struct Base { a: i32 }\nstruct Sub from Base { omit missing }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "unresolved or cyclic struct projection")]
    fn struct_projection_rejects_cycles() {
        resolved("struct A from B {}\nstruct B from A {}", "bad.def");
    }

    #[test]
    #[should_panic(expected = "must be a mutable non-opaque value pointer")]
    fn api_projection_rejects_non_mut_ptr_out_arg() {
        resolved(
            "api Base { f(x: *const i32) }\n#[vtable(\"test.v1\")]\napi Svc { from Base::f([out] x) -> R }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "without any [out] args")]
    fn api_projection_rejects_result_struct_without_out_args() {
        resolved(
            "api Base { f(x: i32) }\n#[vtable(\"test.v1\")]\napi Svc { from Base::f -> R }",
            "bad.def",
        );
    }

    #[test]
    fn struct_projection_accepts_field_starting_with_omit() {
        let def = resolved(
            "struct Base { omit_header: bool, count: i32 }\n\
             struct Sub from Base { omit_header: i32 }",
            "ok.def",
        );
        let sub = def.structs.iter().find(|s| s.name == "Sub").unwrap();
        assert_eq!(sub.variables[0].name, "omit_header");
        assert_eq!(sub.variables[0].type_name, "i32");
    }

    #[test]
    fn api_projection_followed_by_slot_starting_with_as() {
        let def = resolved(
            "api Base { ping()\n assign() }\n\
             #[vtable(\"test.v1\")]\n\
             api Svc {\n\
                 from Base::ping\n\
                 assign()\n\
             }",
            "ok.def",
        );
        let names: Vec<&str> = def.apis[1]
            .functions
            .iter()
            .map(|f| f.name.as_str())
            .collect();
        assert_eq!(names, vec!["ping", "assign"]);
    }

    #[test]
    #[should_panic(expected = "must be a mutable non-opaque value pointer")]
    fn api_projection_rejects_local_opaque_out_arg() {
        resolved(
            "#[attributes(Opaque)]\nstruct App {}\n\
             api Base { f(app: *App) }\n\
             #[vtable(\"test.v1\")]\n\
             api Svc { from Base::f([out] app) -> R }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "omits all fields")]
    fn struct_projection_rejects_omitting_all_fields() {
        resolved(
            "struct Base { only: i32 }\nstruct Sub from Base { omit only }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "opaque, a handle, or has function/union fields")]
    fn struct_projection_rejects_opaque_source() {
        resolved(
            "#[attributes(Opaque)]\nstruct Opaque {}\nstruct Sub from Opaque {}",
            "bad.def",
        );
    }

    #[test]
    fn api_projection_omits_copy_for_non_copy_result_field() {
        let def = resolved(
            "struct NonCopy { x: i32 }\n\
             api Base { f(out: *NonCopy) }\n\
             #[vtable(\"test.v1\")]\n\
             api Svc { from Base::f([out] out) -> Res }",
            "ok.def",
        );
        let res = def.structs.iter().find(|s| s.name == "Res").unwrap();
        assert!(!res.has_attribute("Copy"));
    }

    #[test]
    #[should_panic(expected = "unsupported slot semantics")]
    fn api_projection_rejects_retained_source_slot() {
        resolved(
            "api Base { [retained] f(x: *const i32) }\n\
             #[vtable(\"test.v1\")]\n\
             api Svc { from Base::f }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "duplicate projection source")]
    fn api_projection_rejects_duplicate_source_slots() {
        let mut a = ApiDef::default();
        ApiParser::parse_string("api Base { ping() }", "a.def", &mut a);
        let mut b = ApiDef::default();
        ApiParser::parse_string("api Base { ping() }", "b.def", &mut b);
        let mut defs = vec![a, b];
        ApiParser::second_pass(&mut defs, &crate::naming::FL);
    }

    #[test]
    #[should_panic(expected = "is ambiguous across")]
    fn struct_projection_rejects_ambiguous_source() {
        let mut a = ApiDef::default();
        ApiParser::parse_string("struct Base { x: i32 }", "a.def", &mut a);
        let mut b = ApiDef::default();
        ApiParser::parse_string("struct Base { x: i32 }", "b.def", &mut b);
        let mut c = ApiDef::default();
        ApiParser::parse_string("struct Sub from Base {}", "c.def", &mut c);
        let mut defs = vec![a, b, c];
        ApiParser::second_pass(&mut defs, &crate::naming::FL);
    }

    #[test]
    #[should_panic(expected = "is ambiguous across")]
    fn struct_projection_rejects_duplicate_pending_source() {
        let mut a = ApiDef::default();
        ApiParser::parse_string("struct Base { x: i32 }", "a.def", &mut a);
        let mut b = ApiDef::default();
        ApiParser::parse_string("struct Target from Base {}", "b.def", &mut b);
        let mut c = ApiDef::default();
        ApiParser::parse_string(
            "struct Other { y: i32 }\nstruct Base from Other {}",
            "c.def",
            &mut c,
        );
        let mut defs = vec![a, b, c];
        ApiParser::second_pass(&mut defs, &crate::naming::FL);
    }

    #[test]
    #[should_panic(expected = "unsupported slot semantics")]
    fn api_projection_rejects_status_source_slot() {
        resolved(
            "api Base { [status] open() -> bool }\n\
             #[vtable(\"test.v1\")]\n\
             api Svc { from Base::open }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "is a C/C++ keyword")]
    fn api_projection_rejects_c_keyword_result_field() {
        resolved(
            "struct Default { x: i32 }\n\
             api Base { f(a: *i32) -> Default }\n\
             #[vtable(\"test.v1\")]\n\
             api Svc { from Base::f([out] a) -> Res }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "parameter cannot be named `ctx`")]
    fn api_projection_rejects_ctx_out_arg() {
        resolved(
            "api Base { f(ctx: *i32) }\n\
             #[vtable(\"test.v1\")]\n\
             api Svc { from Base::f([out] ctx) -> Res }",
            "bad.def",
        );
    }

    #[test]
    fn hex_color_comments_pass_by_default_and_trip_opt_in_policy() {
        let src = "// Accent green #00FF00 and #123456\nstruct Color { rgba: u32 }";
        let mut def = ApiDef::default();
        ApiParser::parse_string(src, "color.def", &mut def);
        assert_eq!(def.structs[0].name, "Color");

        let mut strict = ApiDef::default();
        let err = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            ApiParser::parse_string_with_policy(src, "color.def", &mut strict, true);
        }));
        assert!(err.is_err(), "opt-in policy should still flag `#NNN`");
    }

    #[test]
    fn versioned_vtable_parses_version_prefix_and_monotonic_since() {
        let def = resolved(
            "api Base { ping(x: i32) }\n\
             #[vtable(\"prodbg.ui.core\", version = 2, prefix = \"pd\")]\n\
             api UiCore {\n\
                 text(label: String)\n\
                 [since(1)] heading(label: String)\n\
                 [since(2)] button(label: String) -> bool\n\
                 [since(2)] from Base::ping\n\
             }\n\
             #[vtable(\"prodbg.ui.alt\", prefix = \"pda\", version = 1)]\n\
             api UiAlt { noop() }",
            "ui_core.def",
        );
        assert_eq!(
            def.apis[1].vtable,
            Some(VtableSpec {
                service_name: "prodbg.ui.core".to_owned(),
                macro_prefix: Some("pd".to_owned()),
                version: Some(2),
            })
        );
        assert_eq!(
            def.apis[1].vtable.as_ref().unwrap().full_service_name(),
            "prodbg.ui.core.v2"
        );
        assert_eq!(def.apis[1].functions[0].since, None);
        assert_eq!(def.apis[1].functions[1].since, Some(1));
        assert_eq!(def.apis[1].functions[2].since, Some(2));
        assert_eq!(def.apis[1].functions[3].since, Some(2));
        assert_eq!(def.apis[2].vtable.as_ref().unwrap().version, Some(1));
    }

    #[test]
    #[should_panic(expected = "out-of-order [since(1)]")]
    fn versioned_vtable_rejects_out_of_order_since() {
        resolved(
            "#[vtable(\"prodbg.ui.core\", version = 2)]\n\
             api UiCore {\n\
                 [since(2)] second()\n\
                 [since(1)] first()\n\
             }",
            "ui_core.def",
        );
    }

    #[test]
    #[should_panic(expected = "out-of-order [since(1)]")]
    fn versioned_vtable_rejects_unannotated_slot_after_since_2() {
        resolved(
            "#[vtable(\"prodbg.ui.core\", version = 2)]\n\
             api UiCore {\n\
                 [since(2)] second()\n\
                 first()\n\
             }",
            "ui_core.def",
        );
    }

    #[test]
    #[should_panic(expected = "out-of-range [since(3)]")]
    fn versioned_vtable_rejects_out_of_range_since() {
        resolved(
            "#[vtable(\"prodbg.ui.core\", version = 2)]\n\
             api UiCore { [since(3)] future() }",
            "ui_core.def",
        );
    }

    #[test]
    #[should_panic(expected = "must be >= 1")]
    fn versioned_vtable_rejects_zero_version_and_since() {
        resolved(
            "#[vtable(\"prodbg.ui.core\", version = 0)]\n\
             api UiCore { text(s: String) }",
            "ui_core.def",
        );
    }

    #[test]
    #[should_panic(expected = "must be >= 1")]
    fn versioned_vtable_rejects_since_zero() {
        resolved(
            "#[vtable(\"prodbg.ui.core\", version = 1)]\n\
             api UiCore { [since(0)] text(s: String) }",
            "ui_core.def",
        );
    }

    #[test]
    #[should_panic(expected = "requires `version = N`")]
    fn unversioned_vtable_rejects_since() {
        resolved(
            "#[vtable(\"prodbg.ui.core\")]\n\
             api UiCore { [since(1)] text(s: String) }",
            "ui_core.def",
        );
    }

    #[test]
    #[should_panic(expected = "only supported on #[vtable(..., version = N)]")]
    fn non_vtable_api_rejects_since() {
        resolved("api Core { [since(1)] text(s: String) }", "core.def");
    }

    #[test]
    #[should_panic(expected = "collides with")]
    fn versioned_vtable_rejects_overlapping_unversioned_alias() {
        resolved(
            "#[vtable(\"demo.v1\")]\n\
             api DemoOld { a() }\n\
             #[vtable(\"demo\", version = 2)]\n\
             api DemoNew { a()\n [since(2)] b() }",
            "demo.def",
        );
    }

    #[test]
    #[should_panic(expected = "collides with")]
    fn versioned_vtable_rejects_overlapping_versioned_service_id() {
        resolved(
            "#[vtable(\"demo\", version = 2)]\n\
             api DemoA { a()\n [since(2)] b() }\n\
             #[vtable(\"demo\", version = 1)]\n\
             api DemoB { a() }",
            "demo.def",
        );
    }

    #[test]
    #[should_panic(expected = "must not already end in `.v<digits>`")]
    fn versioned_vtable_rejects_pre_versioned_base_id() {
        resolved(
            "#[vtable(\"flowi.ui.v1\", version = 1)]\n\
             api UiV1 { a() }",
            "ui.def",
        );
    }

    #[test]
    #[should_panic(expected = "must be <= 1024")]
    fn versioned_vtable_rejects_excessive_version() {
        resolved(
            "#[vtable(\"demo\", version = 99999)]\n\
             api Demo { a() }",
            "demo.def",
        );
    }

    #[test]
    #[should_panic(expected = "requires paired [scope_end]")]
    fn versioned_vtable_rejects_scope_end_after_scope_begin_version() {
        resolved(
            "#[vtable(\"demo\", version = 2)]\n\
             api Demo {\n\
                 [scope_begin] begin_box()\n\
                 [since(2)] [scope_end] end_box()\n\
             }",
            "demo.def",
        );
    }

    #[test]
    #[should_panic(expected = "collides with `UiCore metadata`")]
    fn versioned_vtable_rejects_metadata_macro_collision() {
        resolved(
            "#[vtable(\"demo\", version = 1, prefix = \"FL_UI_CORE\")]\n\
             api UiCore { VERSION() }",
            "ui_core.def",
        );
    }

    #[test]
    fn scope_begin_explicit_end_allows_many_to_one_pairing() {
        let def = resolved(
            "#[vtable(\"demo.ui\", version = 1)]\n\
             api Ui {\n\
                 [scope_begin] begin_popover()\n\
                 [scope_begin(end = end_popover)] begin_popover_at(x: f32, y: f32)\n\
                 [scope_begin(end = end_popover)] popover_menu(id: u32) -> bool\n\
                 [scope_end] end_popover()\n\
             }",
            "ui.def",
        );
        let api = &def.apis[0];
        assert_eq!(api.functions[0].scope_end, None);
        assert_eq!(api.functions[1].scope_end.as_deref(), Some("end_popover"));
        assert_eq!(api.functions[2].scope_end.as_deref(), Some("end_popover"));
        assert_eq!(
            ApiParser::vtable_scope_end(api, &api.functions[1]).map(|f| f.name.as_str()),
            Some("end_popover")
        );
        assert_eq!(
            ApiParser::vtable_scope_end(api, &api.functions[2]).map(|f| f.name.as_str()),
            Some("end_popover")
        );
    }

    #[test]
    #[should_panic(expected = "has no matching 0-arg void [scope_end] slot")]
    fn scope_begin_explicit_end_rejects_unknown_end_slot() {
        resolved(
            "#[vtable(\"demo.ui\", version = 1)]\n\
             api Ui {\n\
                 [scope_begin(end = end_missing)] begin_popover()\n\
                 [scope_end] end_popover()\n\
             }",
            "ui.def",
        );
    }

    #[test]
    #[should_panic(expected = "duplicate `[scope_begin]`")]
    fn scope_begin_rejects_duplicate_attribute() {
        resolved(
            "#[vtable(\"demo.ui\", version = 1)]\n\
             api Ui {\n\
                 [scope_begin] [scope_begin(end = end_popover)] begin_popover()\n\
                 [scope_end] end_popover()\n\
             }",
            "ui.def",
        );
    }

    #[test]
    #[should_panic(expected = "requires paired [scope_end]")]
    fn versioned_vtable_checks_since_order_for_many_to_one_scope_end() {
        resolved(
            "#[vtable(\"demo.ui\", version = 2)]\n\
             api Ui {\n\
                 [scope_begin(end = end_popover)] begin_popover()\n\
                 [since(2)] [scope_begin(end = end_popover)] begin_popover_at(x: f32)\n\
                 [since(2)] [scope_end] end_popover()\n\
             }",
            "ui.def",
        );
    }

    #[test]
    #[should_panic(expected = "only supported on #[vtable(...)] api blocks")]
    fn non_vtable_api_rejects_scope_begin_explicit_end() {
        resolved(
            "api Legacy {\n\
                 [scope_begin(end = end_popover)] begin_popover()\n\
                 [scope_end] end_popover()\n\
             }",
            "legacy.def",
        );
    }

    #[test]
    fn vtable_preserves_existing_method_when_scope_closure_name_collides() {
        let def = resolved(
            "#[vtable(\"demo.ui\", version = 1)]\n\
             api Ui {\n\
                 row()\n\
                 [scope_begin] begin_row()\n\
                 [scope_end] end_row()\n\
             }",
            "ui.def",
        );
        let api = &def.apis[0];
        let empty = HashSet::new();
        let names = crate::rust_gen::RustGen::resolve_vtable_scope_names(api, true, &empty, &empty);
        assert_eq!(
            names.get("begin_row").map(|n| n.closure_base.as_str()),
            Some("with_row")
        );
    }

    #[test]
    fn vtable_preserves_explicit_begin_card_with_for_borrowed_config_scope() {
        let def = resolved(
            "struct PanelConfig { title: String }\n\
             #[vtable(\"demo.ui\", version = 1)]\n\
             api Ui {\n\
                 begin_card_with()\n\
                 [scope_begin] begin_card_impl(config: PanelConfig)\n\
                 [scope_end] end_card()\n\
             }",
            "ui_card.def",
        );
        let api = &def.apis[0];
        let borrowed = crate::vtable_host_gen::borrowed_structs(&def, std::slice::from_ref(&def));
        let borrowed_refs: HashSet<&str> = borrowed.iter().map(|s| s.name.as_str()).collect();
        let defaultable_borrowed = crate::vtable_host_gen::defaultable_borrowed_structs(
            &borrowed,
            &borrowed_refs,
            std::slice::from_ref(&def),
        );
        let names = crate::rust_gen::RustGen::resolve_vtable_scope_names(
            api,
            true,
            &borrowed_refs,
            &defaultable_borrowed,
        );
        let card = names.get("begin_card_impl").expect("card scope names");
        assert!(!card.borrowed_shorthand);
        assert_eq!(card.closure_base, "card");
    }

    #[test]
    fn vtable_allows_conditional_scope_begin_with_mut_bool_param() {
        let def = resolved(
            "#[vtable(\"demo.ui\", version = 1)]\n\
             api Ui {\n\
                 [scope_begin] begin_panel(open: *bool) -> bool\n\
                 [scope_end] end_panel()\n\
             }",
            "ui.def",
        );
        assert!(def.apis[0].functions[0].is_scope_begin);
    }

    #[test]
    fn frame_guard_kinds_parse_on_blocks_and_slots() {
        let def = resolved(
            "#[frame_context] api DefaultBlock { a() [frame(open_frame)] b() [frame(live_context)] c() }\n\
             #[frame_context(open_frame)] api OpenBlock { a() [frame(live_context)] b() [frame] c() }\n\
             #[frame_context(live_context)] api LiveBlock { a() [frame(open_frame)] b() }\n\
             api PlainBlock { a() [frame] b() [frame(open_frame)] c() [frame(live_context)] d() }",
            "guards.def",
        );

        assert_eq!(def.apis[0].frame_context, Some(FrameGuardKind::Default));
        assert_eq!(def.apis[0].functions[0].frame_guard, None);
        assert_eq!(
            def.apis[0].functions[1].frame_guard,
            Some(FrameGuardKind::OpenFrame)
        );
        assert_eq!(
            def.apis[0].functions[2].frame_guard,
            Some(FrameGuardKind::LiveContext)
        );

        assert_eq!(def.apis[1].frame_context, Some(FrameGuardKind::OpenFrame));
        assert_eq!(def.apis[1].functions[0].frame_guard, None);
        assert_eq!(
            def.apis[1].functions[1].frame_guard,
            Some(FrameGuardKind::LiveContext)
        );
        assert_eq!(
            def.apis[1].functions[2].frame_guard,
            Some(FrameGuardKind::Default)
        );

        assert_eq!(def.apis[2].frame_context, Some(FrameGuardKind::LiveContext));
        assert_eq!(
            def.apis[2].functions[1].frame_guard,
            Some(FrameGuardKind::OpenFrame)
        );

        assert_eq!(def.apis[3].frame_context, None);
        assert_eq!(def.apis[3].functions[0].frame_guard, None);
        assert_eq!(
            def.apis[3].functions[1].frame_guard,
            Some(FrameGuardKind::Default)
        );
        assert_eq!(
            def.apis[3].functions[2].frame_guard,
            Some(FrameGuardKind::OpenFrame)
        );
        assert_eq!(
            def.apis[3].functions[3].frame_guard,
            Some(FrameGuardKind::LiveContext)
        );
    }

    #[test]
    #[should_panic(expected = "does not support #[frame_context]")]
    fn vtable_rejects_qualified_frame_context() {
        resolved(
            "#[frame_context(open_frame)]\n#[vtable(\"flowi.ui.v1\")]\napi UiV1 { ping() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "does not support [frame]")]
    fn vtable_rejects_qualified_frame_slot() {
        resolved(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { [frame(live_context)] ping() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "frame_guard_kind")]
    fn frame_context_rejects_unknown_guard_kind() {
        resolved("#[frame_context(bogus)] api Bad { ping() }", "bad.def");
    }

    #[test]
    #[should_panic(expected = "frame_guard_kind")]
    fn frame_slot_rejects_unknown_guard_kind() {
        resolved("api Bad { [frame(bogus)] ping() }", "bad.def");
    }

    #[test]
    fn repeated_identical_frame_markers_are_idempotent() {
        let def = resolved(
            "#[frame_context] #[frame_context] api Repeated {\n\
                 [frame] [frame] ping()\n\
             }",
            "ok.def",
        );
        assert_eq!(def.apis[0].frame_context, Some(FrameGuardKind::Default));
        assert_eq!(
            def.apis[0].functions[0].frame_guard,
            Some(FrameGuardKind::Default)
        );
    }

    #[test]
    #[should_panic(expected = "conflicting #[frame_context]")]
    fn frame_context_rejects_conflicting_attr() {
        resolved(
            "#[frame_context(open_frame)] #[frame_context(live_context)] api Bad { ping() }",
            "bad.def",
        );
    }

    #[test]
    #[should_panic(expected = "conflicting `[frame]`")]
    fn frame_slot_rejects_conflicting_attr() {
        resolved(
            "api Bad { [frame(open_frame)] [frame(live_context)] ping() }",
            "bad.def",
        );
    }

    #[test]
    fn manual_attr_parses_on_api_block() {
        let def = resolved(
            "#[manual]\napi HandWritten { ping() -> u32 }\n\
             #[manual] #[frame_context]\napi FramedManual { pong() }\n\
             api Generated { ok() }",
            "manual.def",
        );
        assert!(def.apis[0].is_manual);
        assert!(def.apis[1].is_manual);
        assert_eq!(def.apis[1].frame_context, Some(FrameGuardKind::Default));
        assert!(!def.apis[2].is_manual);
    }

    #[test]
    #[should_panic(expected = "duplicate #[manual]")]
    fn manual_attr_rejects_duplicate() {
        resolved("#[manual] #[manual] api Bad { ping() }", "bad.def");
    }

    #[test]
    #[should_panic(expected = "cannot combine #[manual] with #[attributes(service)]")]
    fn manual_attr_rejects_service_combination() {
        resolved(
            "#[manual] #[attributes(service)] api Bad { ping() }",
            "bad.def",
        );
    }

    #[test]
    fn manual_vtable_allows_facade_reserved_slot_name() {
        let def = resolved(
            "#[manual]\n#[vtable(\"svc.v1\")]\napi Svc { as_raw() -> u32 }",
            "svc.def",
        );
        assert!(def.apis[0].is_manual);
        assert_eq!(def.apis[0].functions[0].name, "as_raw");
    }

    #[test]
    fn vtable_allows_manual_impl_slot_when_not_generating_host_adapter() {
        let def = resolved(
            "#[vtable(\"svc.v1\")]\napi Svc { ping() [manual] ping_impl() }",
            "svc.def",
        );
        assert_eq!(def.apis[0].functions.len(), 2);
    }

    #[test]
    #[should_panic(expected = "generates duplicate Rust method `as_raw`")]
    fn versioned_vtable_rejects_manual_scope_begin_with_reserved_scope_end_name() {
        resolved(
            "#[vtable(\"flowi.svc\", version = 1)]\n\
             api Svc {\n\
                 [manual] [scope_begin(end = as_raw)]\n\
                 begin()\n\
                 [scope_end]\n\
                 as_raw()\n\
             }",
            "svc.def",
        );
    }
}
