//! Generates Rust host-side adapters for `#[vtable(...)]` service APIs:
//! a policy hook trait (`<Name>Policy`), a safe host trait (`<Name>Host`),
//! borrowed safe config views for structs carrying `String` fields, and an
//! adapter (`<Name>Adapter<H, P>`) whose `extern "C"` trampolines validate
//! `ctx`, enforce `policy.allow_call(slot)`, decode borrowed strings, preserve
//! incoming `[out]` values on fallback, and trap panics (including panicking
//! panic payloads) at the FFI boundary.

use crate::api_parser::{
    zero_variant, Api, ApiDef, ArrayType, Enum, EnumType, Function, Struct, Variable, VariableType,
};
use crate::doc_refs::DocRefs;
use crate::emit_util;
use crate::rust_gen::RustGen;
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{self, BufWriter, Write};

struct TypeIndex<'a> {
    structs: HashMap<&'a str, &'a Struct>,
    enums: HashMap<&'a str, &'a Enum>,
}

impl<'a> TypeIndex<'a> {
    fn build(api_defs: &'a [ApiDef]) -> Self {
        let mut structs = HashMap::new();
        let mut enums = HashMap::new();
        for def in api_defs {
            for s in &def.structs {
                structs.insert(s.name.as_str(), s);
            }
            for e in &def.enums {
                enums.insert(e.name.as_str(), e);
            }
        }
        Self { structs, enums }
    }

    fn is_zero_safe(&self, var: &Variable, visiting: &mut HashSet<String>) -> bool {
        if var.pointer || var.const_pointer {
            return true;
        }
        if matches!(var.array, Some(ArrayType::Unsized)) {
            return false;
        }
        match var.vtype {
            VariableType::Primitive => var.type_name != "void",
            VariableType::Str => true,
            VariableType::Enum => self.enums.get(var.type_name.as_str()).is_some_and(|edef| {
                edef.enum_type == EnumType::Bitflags || zero_variant(edef).is_some()
            }),
            VariableType::Regular => {
                if let Some(edef) = self.enums.get(var.type_name.as_str()) {
                    return edef.enum_type == EnumType::Bitflags || zero_variant(edef).is_some();
                }
                let Some(sdef) = self.structs.get(var.type_name.as_str()) else {
                    return false;
                };
                if sdef.is_opaque() {
                    return false;
                }
                if sdef.is_handle_type {
                    return true;
                }
                if !sdef.functions.is_empty()
                    || sdef.variables.iter().any(|v| v.union_variants.is_some())
                {
                    return false;
                }
                if !visiting.insert(sdef.name.clone()) {
                    return false;
                }
                let ok = sdef
                    .variables
                    .iter()
                    .all(|f| self.is_zero_safe(f, visiting));
                visiting.remove(&sdef.name);
                ok
            }
            _ => false,
        }
    }
    fn is_copy(&self, var: &Variable) -> bool {
        if var.pointer || var.const_pointer {
            return true;
        }
        if matches!(var.array, Some(ArrayType::Unsized)) {
            return false;
        }
        match var.vtype {
            VariableType::Primitive | VariableType::Str | VariableType::Enum => true,
            VariableType::Regular => {
                if self.enums.contains_key(var.type_name.as_str()) {
                    return true;
                }
                let Some(sdef) = self.structs.get(var.type_name.as_str()) else {
                    return false;
                };
                sdef.is_handle_type || sdef.has_attribute("Copy")
            }
            _ => false,
        }
    }

    fn is_string_type_name(name: &str) -> bool {
        matches!(name, "String" | "RawStr" | "FlString")
    }

    fn struct_contains_str(&self, type_name: &str, visiting: &mut HashSet<String>) -> bool {
        if Self::is_string_type_name(type_name) {
            return true;
        }
        let Some(sdef) = self.structs.get(type_name) else {
            return false;
        };
        if !visiting.insert(sdef.name.clone()) {
            return false;
        }
        let found = sdef
            .variables
            .iter()
            .any(|f| self.contains_str(f, visiting));
        visiting.remove(&sdef.name);
        found
    }

    fn contains_str(&self, var: &Variable, visiting: &mut HashSet<String>) -> bool {
        if var.vtype == VariableType::Str || Self::is_string_type_name(&var.type_name) {
            return true;
        }
        if let Some(variants) = &var.union_variants {
            return variants.iter().any(|arm| self.contains_str(arm, visiting));
        }
        if matches!(var.vtype, VariableType::Regular | VariableType::Reference) {
            return self.struct_contains_str(&var.type_name, visiting);
        }
        false
    }

    fn arg_contains_str(&self, arg: &Variable) -> bool {
        let mut found = self.contains_str(arg, &mut HashSet::new());
        if let Some(elem) = &arg.slice_elem {
            found |= self.struct_contains_str(elem, &mut HashSet::new());
        }
        if let Some((elem, _)) = &arg.array_param {
            found |= self.struct_contains_str(elem, &mut HashSet::new());
        }
        found
    }
}

/// Returns structs reachable from `api_def`'s `#[vtable]` slots (across `all_defs`)
/// that transitively carry `String` fields and contain no raw pointers, unions,
/// function fields, or unsized arrays, so safe `#[vtable]` façades and host traits
/// can expose `&'a str` views instead of lifetime-free `RawStr` fields.
pub(crate) fn borrowed_structs<'a>(api_def: &'a ApiDef, all_defs: &'a [ApiDef]) -> Vec<&'a Struct> {
    let mut borrowed: HashSet<&'a str> = HashSet::new();
    let eligible: Vec<&'a Struct> = all_defs
        .iter()
        .flat_map(|d| d.structs.iter())
        .filter(|s| {
            !s.is_opaque()
                && !s.is_handle_type
                && !s.is_mirror()
                && s.functions.is_empty()
                && s.variables.iter().all(|v| {
                    !v.pointer
                        && !v.const_pointer
                        && v.union_variants.is_none()
                        && v.array.is_none()
                })
        })
        .collect();

    loop {
        let mut changed = false;
        for s in &eligible {
            if borrowed.contains(s.name.as_str()) {
                continue;
            }
            let has_str = s
                .variables
                .iter()
                .any(|v| v.vtype == VariableType::Str || borrowed.contains(v.type_name.as_str()));
            if has_str {
                borrowed.insert(s.name.as_str());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Emit only structs actually reachable from `api_def`'s vtable slot parameters.
    let by_name: HashMap<&'a str, &'a Struct> =
        eligible.iter().map(|s| (s.name.as_str(), *s)).collect();
    let mut reachable: HashSet<&'a str> = HashSet::new();
    let mut stack: Vec<&'a str> = Vec::new();
    for api in api_def.apis.iter().filter(|a| a.vtable.is_some()) {
        for func in &api.functions {
            for arg in &func.function_args {
                if arg.vtype == VariableType::Regular
                    && !arg.pointer
                    && !arg.const_pointer
                    && arg.array.is_none()
                    && borrowed.contains(arg.type_name.as_str())
                {
                    stack.push(arg.type_name.as_str());
                }
            }
        }
    }
    while let Some(name) = stack.pop() {
        if !reachable.insert(name) {
            continue;
        }
        if let Some(s) = by_name.get(name) {
            for v in &s.variables {
                if v.vtype == VariableType::Regular && borrowed.contains(v.type_name.as_str()) {
                    stack.push(v.type_name.as_str());
                }
            }
        }
    }

    eligible
        .into_iter()
        .filter(|s| reachable.contains(s.name.as_str()))
        .collect()
}

/// Subset of `vtable_borrowed` reachable (directly or transitively) from generated
/// façade calls in `facade_apis`. Used to decide whether `to_raw` has a caller.
pub(crate) fn facade_borrowed_struct_names<'a>(
    facade_apis: &[&'a Api],
    vtable_borrowed: &[&'a Struct],
) -> HashSet<&'a str> {
    let by_name: HashMap<&'a str, &'a Struct> = vtable_borrowed
        .iter()
        .map(|s| (s.name.as_str(), *s))
        .collect();
    let mut reachable: HashSet<&'a str> = HashSet::new();
    let mut stack: Vec<&'a str> = Vec::new();
    for api in facade_apis.iter().filter(|a| a.vtable.is_some()) {
        for func in api
            .functions
            .iter()
            .filter(|f| RustGen::facade_generates(f))
        {
            for arg in &func.function_args {
                if arg.vtype == VariableType::Regular
                    && !arg.pointer
                    && !arg.const_pointer
                    && arg.array.is_none()
                    && by_name.contains_key(arg.type_name.as_str())
                {
                    stack.push(arg.type_name.as_str());
                }
            }
        }
    }
    while let Some(name) = stack.pop() {
        if !reachable.insert(name) {
            continue;
        }
        if let Some(s) = by_name.get(name) {
            for v in &s.variables {
                if v.vtype == VariableType::Regular && by_name.contains_key(v.type_name.as_str()) {
                    stack.push(v.type_name.as_str());
                }
            }
        }
    }
    reachable
}

/// Rejects `#[vtable]` slots that pass a string-bearing struct without a complete
/// safe borrowed lowering (including through pointers, slices, arrays, or nested
/// fields), preventing lifetime-free `RawStr` fields from crossing safe Rust.
pub(crate) fn assert_no_raw_str_structs(
    api_def: &ApiDef,
    all_defs: &[ApiDef],
    borrowed: &HashSet<&str>,
) {
    let types = TypeIndex::build(all_defs);
    for s_name in borrowed {
        let Some(sdef) = types.structs.get(s_name) else {
            continue;
        };
        for field in &sdef.variables {
            if field.vtype == VariableType::Str {
                continue;
            }
            if field.vtype == VariableType::Regular && borrowed.contains(field.type_name.as_str()) {
                continue;
            }
            let mut visiting = HashSet::new();
            assert!(
                !types.contains_str(field, &mut visiting),
                "api_gen: borrowed vtable config `{}` field `{}` has string-bearing type `{}` that cannot be lowered safely",
                s_name,
                field.name,
                field.type_name
            );
        }
    }
    for api in api_def.apis.iter().filter(|a| a.vtable.is_some()) {
        for func in &api.functions {
            for arg in &func.function_args {
                let lowered = (arg.vtype == VariableType::Str
                    || (arg.vtype == VariableType::Regular
                        && borrowed.contains(arg.type_name.as_str())))
                    && !arg.pointer
                    && !arg.const_pointer
                    && arg.array.is_none()
                    && arg.slice_elem.is_none()
                    && arg.array_param.is_none();
                if lowered {
                    continue;
                }
                assert!(
                    !types.arg_contains_str(arg),
                    "api_gen: vtable api `{}::{}` param `{}` exposes string-bearing type `{}` without a safe borrowed lowering",
                    api.name,
                    func.name,
                    arg.name,
                    arg.slice_elem
                        .as_deref()
                        .or_else(|| arg.array_param.as_ref().map(|(t, _)| t.as_str()))
                        .unwrap_or(&arg.type_name)
                );
            }
            if let Some(ret) = &func.return_val {
                let mut visiting = HashSet::new();
                assert!(
                    !types.contains_str(ret, &mut visiting),
                    "api_gen: vtable api `{}::{}` return type `{}` exposes untracked `RawStr`",
                    api.name,
                    func.name,
                    ret.type_name
                );
            }
        }
    }
}

fn borrowed_is_copy(
    name: &str,
    types: &TypeIndex<'_>,
    borrowed: &HashSet<&str>,
    visiting: &mut HashSet<String>,
) -> bool {
    let Some(sdef) = types.structs.get(name) else {
        return false;
    };
    if !visiting.insert(name.to_owned()) {
        return false;
    }
    let ok = sdef.variables.iter().all(|v| {
        v.vtype == VariableType::Str
            || (v.vtype == VariableType::Regular
                && borrowed.contains(v.type_name.as_str())
                && borrowed_is_copy(&v.type_name, types, borrowed, visiting))
            || types.is_copy(v)
    });
    visiting.remove(name);
    ok
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum BorrowedDefault {
    None,
    Derive,
    ZeroedFields,
}

fn borrowed_default_kind(
    name: &str,
    types: &TypeIndex<'_>,
    borrowed: &HashSet<&str>,
    visiting: &mut HashSet<String>,
) -> BorrowedDefault {
    let Some(sdef) = types.structs.get(name) else {
        return BorrowedDefault::None;
    };
    if !visiting.insert(name.to_owned()) {
        return BorrowedDefault::None;
    }
    let mut needs_zeroed = false;
    for v in &sdef.variables {
        if v.pointer || v.const_pointer || v.array.is_some() {
            visiting.remove(name);
            return BorrowedDefault::None;
        }
        match v.vtype {
            VariableType::Str => {}
            VariableType::Primitive if v.type_name != "void" => {}
            VariableType::Regular if borrowed.contains(v.type_name.as_str()) => {
                if borrowed_default_kind(&v.type_name, types, borrowed, visiting)
                    == BorrowedDefault::None
                {
                    visiting.remove(name);
                    return BorrowedDefault::None;
                }
            }
            VariableType::Regular => {
                if types.structs.get(v.type_name.as_str()).is_some_and(|s| {
                    !s.is_handle_type && !s.is_opaque() && s.has_attribute("Default")
                }) {
                    continue;
                }
                let mut z_visiting = HashSet::new();
                if !types.enums.contains_key(v.type_name.as_str())
                    && types.is_zero_safe(v, &mut z_visiting)
                {
                    needs_zeroed = true;
                } else {
                    visiting.remove(name);
                    return BorrowedDefault::None;
                }
            }
            _ => {
                visiting.remove(name);
                return BorrowedDefault::None;
            }
        }
    }
    visiting.remove(name);
    if needs_zeroed {
        BorrowedDefault::ZeroedFields
    } else {
        BorrowedDefault::Derive
    }
}

pub(crate) fn defaultable_borrowed_structs<'a>(
    borrowed: &[&'a Struct],
    borrowed_names: &HashSet<&str>,
    all_defs: &[ApiDef],
) -> HashSet<&'a str> {
    let types = TypeIndex::build(all_defs);
    borrowed
        .iter()
        .filter(|s| {
            borrowed_default_kind(&s.name, &types, borrowed_names, &mut HashSet::new())
                != BorrowedDefault::None
        })
        .map(|s| s.name.as_str())
        .collect()
}

fn write_borrowed_default_impl<W: Write>(
    f: &mut W,
    raw: &str,
    sdef: &Struct,
    borrowed: &HashSet<&str>,
    types: &TypeIndex<'_>,
) -> io::Result<()> {
    writeln!(f, "impl Default for {}<'_> {{", sdef.name)?;
    writeln!(f, "    fn default() -> Self {{")?;
    writeln!(f, "        Self {{")?;
    for var in &sdef.variables {
        let field = RustGen::rust_ident(&var.name);
        if var.vtype == VariableType::Str {
            writeln!(f, "            {field}: \"\",")?;
        } else if var.vtype == VariableType::Primitive {
            writeln!(f, "            {field}: Default::default(),")?;
        } else if var.vtype == VariableType::Regular && borrowed.contains(var.type_name.as_str()) {
            writeln!(f, "            {field}: {}::default(),", var.type_name)?;
        } else if types
            .structs
            .get(var.type_name.as_str())
            .is_some_and(|s| !s.is_handle_type && !s.is_opaque() && s.has_attribute("Default"))
        {
            writeln!(
                f,
                "            {field}: {raw}::{}::default(),",
                var.type_name
            )?;
        } else {
            writeln!(
                f,
                "            // SAFETY: api_gen verified `{raw}::{}` is zero-inhabited (no void, opaque, or zero-less enums).",
                var.type_name
            )?;
            writeln!(f, "            {field}: unsafe {{ core::mem::zeroed() }},")?;
        }
    }
    writeln!(f, "        }}")?;
    writeln!(f, "    }}")?;
    writeln!(f, "}}")?;
    writeln!(f)?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn write_borrowed_struct<W: Write>(
    f: &mut W,
    raw: &str,
    sdef: &Struct,
    borrowed: &HashSet<&str>,
    allow_dead_to_raw: bool,
    emit_from_raw: bool,
    all_defs: &[ApiDef],
) -> io::Result<()> {
    let types = TypeIndex::build(all_defs);
    let all_copy = borrowed_is_copy(&sdef.name, &types, borrowed, &mut HashSet::new());
    let default_kind = borrowed_default_kind(&sdef.name, &types, borrowed, &mut HashSet::new());
    RustGen::write_comment(f, &sdef.doc_comments, 0)?;
    let mut derives = Vec::new();
    if all_copy {
        derives.push("Copy");
        derives.push("Clone");
    }
    if default_kind == BorrowedDefault::Derive {
        derives.push("Default");
    }
    if !derives.is_empty() {
        writeln!(f, "#[derive({})]", derives.join(", "))?;
    }
    writeln!(f, "pub struct {}<'a> {{", sdef.name)?;
    for var in &sdef.variables {
        let field = RustGen::rust_ident(&var.name);
        RustGen::write_comment(f, &var.doc_comments, 4)?;
        if var.vtype == VariableType::Str {
            writeln!(f, "    pub {field}: &'a str,")?;
        } else if var.vtype == VariableType::Regular && borrowed.contains(var.type_name.as_str()) {
            writeln!(f, "    pub {field}: {}<'a>,", var.type_name)?;
        } else {
            writeln!(
                f,
                "    pub {field}: {},",
                RustGen::rust_field_type(raw, var)
            )?;
        }
    }
    writeln!(f, "}}")?;
    writeln!(f)?;

    if default_kind == BorrowedDefault::ZeroedFields {
        write_borrowed_default_impl(f, raw, sdef, borrowed, &types)?;
    }

    writeln!(f, "impl {}<'_> {{", sdef.name)?;
    if allow_dead_to_raw {
        writeln!(f, "    #[allow(dead_code)]")?;
    }
    writeln!(f, "    #[inline]")?;
    writeln!(
        f,
        "    pub(crate) fn to_raw(self) -> {raw}::{} {{",
        sdef.name
    )?;
    writeln!(f, "        {raw}::{} {{", sdef.name)?;
    for var in &sdef.variables {
        let field = RustGen::rust_ident(&var.name);
        if var.vtype == VariableType::Str {
            writeln!(
                f,
                "            {field}: {raw}::RawStr::borrow(self.{field}),"
            )?;
        } else if var.vtype == VariableType::Regular && borrowed.contains(var.type_name.as_str()) {
            writeln!(f, "            {field}: self.{field}.to_raw(),")?;
        } else {
            writeln!(f, "            {field}: self.{field},")?;
        }
    }
    writeln!(f, "        }}")?;
    writeln!(f, "    }}")?;
    writeln!(f, "}}")?;
    writeln!(f)?;

    if emit_from_raw {
        writeln!(f, "impl<'a> {}<'a> {{", sdef.name)?;
        writeln!(f, "    /// # Safety")?;
        writeln!(
            f,
            "    /// Every `RawStr` view inside `raw` must remain readable, immutable, and valid for `'a`."
        )?;
        writeln!(f, "    #[inline]")?;
        writeln!(
            f,
            "    pub(crate) unsafe fn from_raw(raw: {raw}::{}) -> Self {{",
            sdef.name
        )?;
        writeln!(f, "        Self {{")?;
        for var in &sdef.variables {
            let field = RustGen::rust_ident(&var.name);
            if var.vtype == VariableType::Str {
                writeln!(
                    f,
                    "            // SAFETY: caller guarantees `raw.{field}` is readable, immutable, and valid for `'a`."
                )?;
                writeln!(f, "            {field}: unsafe {{ raw.{field}.as_str() }},")?;
            } else if var.vtype == VariableType::Regular
                && borrowed.contains(var.type_name.as_str())
            {
                writeln!(
                    f,
                    "            // SAFETY: caller guarantees nested `RawStr` views in `raw.{field}` remain valid for `'a`."
                )?;
                writeln!(
                    f,
                    "            {field}: unsafe {{ {}::from_raw(raw.{field}) }},",
                    var.type_name
                )?;
            } else {
                writeln!(f, "            {field}: raw.{field},")?;
            }
        }
        writeln!(f, "        }}")?;
        writeln!(f, "    }}")?;
        writeln!(f, "}}")?;
        writeln!(f)?;
    }
    Ok(())
}

fn internal_prefix(func: &Function) -> String {
    let mut names: HashSet<String> = HashSet::new();
    for arg in &func.function_args {
        names.insert(arg.name.clone());
        if matches!(arg.array, Some(ArrayType::Unsized)) {
            names.insert(format!("{}_size", arg.name));
        }
    }
    let mut prefix = "_fl_".to_owned();
    let suffixes = [
        "ctx", "adapter", "host", "fallback", "call", "result", "value", "payload", "drop_err",
        "hook", "hook_err", "fb",
    ];
    while suffixes
        .iter()
        .any(|s| names.contains(&format!("{prefix}{s}")))
    {
        prefix.push('_');
    }
    prefix
}

struct HostParams {
    raw: Vec<String>,
    trait_sig: Vec<String>,
    decode_stmts: Vec<String>,
    call_args: Vec<String>,
}

fn host_param_list(raw: &str, func: &Function, borrowed: &HashSet<&str>, pfx: &str) -> HostParams {
    let mut raw_params = vec![format!("{pfx}ctx: *mut core::ffi::c_void")];
    let mut trait_params = vec!["&mut self".to_owned()];
    let mut decode_stmts = Vec::new();
    let mut call_args = Vec::new();
    for arg in &func.function_args {
        if arg.vtype == VariableType::SelfType {
            continue;
        }
        let ident = RustGen::rust_ident(&arg.name);
        if matches!(arg.array, Some(ArrayType::Unsized)) {
            let base = RustGen::rust_base_type(raw, arg);
            let ptr = if arg.pointer {
                format!("*mut {}", base)
            } else {
                format!("*const {}", base)
            };
            let size_ident = format!("{}_size", arg.name);
            raw_params.push(format!("{ident}: {ptr}, {size_ident}: u32"));
            trait_params.push(format!("{ident}: {ptr}, {size_ident}: u32"));
            call_args.push(ident);
            call_args.push(size_ident);
        } else if arg.vtype == VariableType::Str
            && !arg.pointer
            && !arg.const_pointer
            && arg.array.is_none()
        {
            raw_params.push(format!("{ident}: {raw}::RawStr"));
            trait_params.push(format!("{ident}: &str"));
            decode_stmts.push(format!(
                "// SAFETY: caller contract guarantees `{ident}` bytes are readable and valid for this call; invalid UTF-8 yields \"\"."
            ));
            decode_stmts.push(format!("let {ident} = unsafe {{ {ident}.as_str() }};"));
            call_args.push(ident);
        } else if arg.vtype == VariableType::Regular
            && !arg.pointer
            && !arg.const_pointer
            && arg.array.is_none()
            && borrowed.contains(arg.type_name.as_str())
        {
            let ty = RustGen::rust_field_type(raw, arg);
            raw_params.push(format!("{ident}: {ty}"));
            trait_params.push(format!("{ident}: {}<'_>", arg.type_name));
            decode_stmts.push(format!(
                "// SAFETY: caller contract guarantees nested `RawStr` views in `{ident}` are valid for this call."
            ));
            decode_stmts.push(format!(
                "let {ident} = unsafe {{ {}::from_raw({ident}) }};",
                arg.type_name
            ));
            call_args.push(ident);
        } else {
            let ty = RustGen::rust_field_type(raw, arg);
            raw_params.push(format!("{ident}: {ty}"));
            trait_params.push(format!("{ident}: {ty}"));
            call_args.push(ident);
        }
    }
    HostParams {
        raw: raw_params,
        trait_sig: trait_params,
        decode_stmts,
        call_args,
    }
}

fn write_fallback_expr<W: Write>(
    f: &mut W,
    raw: &str,
    func: &Function,
    indent: &str,
    pfx: &str,
) -> io::Result<()> {
    let Some(ret) = &func.return_val else {
        writeln!(f, "{indent}()")?;
        return Ok(());
    };
    let ret_ty = RustGen::rust_field_type(raw, ret);
    if func.projected_out_args.is_empty() {
        writeln!(
            f,
            "{indent}// SAFETY: api_gen verified `{ret_ty}` is zero-inhabited (no void, opaque, or zero-less enums)."
        )?;
        writeln!(f, "{indent}unsafe {{ core::mem::zeroed() }}")
    } else {
        writeln!(f, "{indent}{{")?;
        writeln!(
            f,
            "{indent}    // SAFETY: api_gen verified `{ret_ty}` is zero-inhabited; incoming [out] args overwrite their fields below."
        )?;
        writeln!(
            f,
            "{indent}    let mut {pfx}fb: {ret_ty} = unsafe {{ core::mem::zeroed() }};"
        )?;
        for out_name in &func.projected_out_args {
            let field = RustGen::rust_ident(out_name);
            writeln!(f, "{indent}    {pfx}fb.{field} = {field};")?;
        }
        writeln!(f, "{indent}    {pfx}fb")?;
        writeln!(f, "{indent}}}")
    }
}

fn host_method_has_raw_ptr(func: &Function) -> bool {
    func.function_args.iter().any(|arg| {
        arg.vtype != VariableType::SelfType
            && (arg.pointer || arg.const_pointer || matches!(arg.array, Some(ArrayType::Unsized)))
    })
}

fn generate_api_host<W: Write>(
    f: &mut W,
    raw: &str,
    api: &Api,
    types: &TypeIndex<'_>,
    borrowed: &HashSet<&str>,
) -> io::Result<()> {
    let name = &api.name;
    let policy_trait = format!("{name}Policy");
    let allow_all = format!("AllowAll{name}Policy");
    let host_trait = format!("{name}Host");
    let adapter = format!("{name}Adapter");

    for func in &api.functions {
        for out_name in &func.projected_out_args {
            let out_arg = func
                .function_args
                .iter()
                .find(|a| a.name == *out_name)
                .expect("projected_out_args references an existing arg");
            assert!(
                types.is_copy(out_arg),
                "api_gen: vtable host adapter for `{}::{}` requires [out] arg `{}` (type `{}`) to be Copy so fallbacks can preserve the incoming value",
                name,
                func.name,
                out_name,
                out_arg.type_name
            );
        }
        if let Some(ret) = &func.return_val {
            let mut visiting = HashSet::new();
            assert!(
                types.is_zero_safe(ret, &mut visiting),
                "api_gen: vtable host adapter for `{}::{}` cannot synthesize a zero fallback for return type `{}`; ensure it is not void/opaque and all enums have a 0 variant",
                name,
                func.name,
                ret.type_name
            );
        }
    }

    writeln!(
        f,
        "/// Host policy hook invoked around every [`{raw}::{name}`] vtable dispatch."
    )?;
    writeln!(f, "pub trait {policy_trait} {{")?;
    writeln!(
        f,
        "    /// Called before each slot on the owning thread. Return `false` to deny admission"
    )?;
    writeln!(
        f,
        "    /// (for example: outside an active frame or element admission limit exceeded)."
    )?;
    writeln!(
        f,
        "    fn allow_call(&mut self, _slot: &'static str) -> bool {{"
    )?;
    writeln!(f, "        true")?;
    writeln!(f, "    }}")?;
    writeln!(f)?;
    writeln!(
        f,
        "    /// Called when a slot panics and `catch_unwind` traps the unwind at the FFI boundary."
    )?;
    writeln!(f, "    fn on_panic(&mut self, _slot: &'static str) {{}}")?;
    writeln!(f, "}}")?;
    writeln!(f)?;

    writeln!(f, "/// Default no-op policy that admits every call.")?;
    writeln!(f, "#[derive(Copy, Clone, Debug, Default)]")?;
    writeln!(f, "pub struct {allow_all};")?;
    writeln!(f)?;
    writeln!(f, "impl {policy_trait} for {allow_all} {{}}")?;
    writeln!(f)?;

    RustGen::write_comment(f, &api.doc_comments, 0)?;
    writeln!(f, "pub trait {host_trait} {{")?;
    let mut host_methods: HashSet<String> = HashSet::new();
    for func in &api.functions {
        let method = RustGen::rust_ident(RustGen::facade_method_name(&func.name));
        assert!(
            host_methods.insert(method.clone()),
            "api_gen: vtable api `{}` generates duplicate host method `{}`",
            api.name,
            method
        );
        let pfx = internal_prefix(func);
        let params = host_param_list(raw, func, borrowed, &pfx);
        let trait_params = params.trait_sig;
        let ret = match &func.return_val {
            Some(v) => format!(" -> {}", RustGen::rust_field_type(raw, v)),
            None => String::new(),
        };
        let is_unsafe = host_method_has_raw_ptr(func);
        RustGen::write_comment(f, &func.doc_comments, 4)?;
        if is_unsafe {
            writeln!(f, "    ///")?;
            writeln!(f, "    /// # Safety")?;
            writeln!(
                f,
                "    /// Caller must uphold the C ABI validity, alignment, and aliasing contract for raw pointer arguments."
            )?;
            writeln!(
                f,
                "    unsafe fn {method}({}){ret};",
                trait_params.join(", ")
            )?;
        } else {
            writeln!(f, "    fn {method}({}){ret};", trait_params.join(", "))?;
        }
    }
    writeln!(f, "}}")?;
    writeln!(f)?;

    writeln!(
        f,
        "/// Adapts a [`{host_trait}`] and [`{policy_trait}`] into a [`{raw}::{name}`] vtable."
    )?;
    writeln!(f, "pub struct {adapter}<H, P = {allow_all}> {{")?;
    writeln!(f, "    pub host: H,")?;
    writeln!(f, "    pub policy: P,")?;
    writeln!(f, "}}")?;
    writeln!(f)?;

    writeln!(f, "impl<H, P> {adapter}<H, P>")?;
    writeln!(f, "where")?;
    writeln!(f, "    H: {host_trait},")?;
    writeln!(f, "    P: {policy_trait},")?;
    writeln!(f, "{{")?;
    writeln!(f, "    pub fn new(host: H, policy: P) -> Self {{")?;
    writeln!(f, "        Self {{ host, policy }}")?;
    writeln!(f, "    }}")?;
    writeln!(f)?;
    writeln!(
        f,
        "    /// Constructs a raw [`{raw}::{name}`] vtable backed by a pinned `adapter` pointer."
    )?;
    writeln!(f, "    ///")?;
    writeln!(f, "    /// # Safety")?;
    writeln!(
        f,
        "    /// `adapter` must have write-capable provenance (not derived from a shared reference),"
    )?;
    writeln!(
        f,
        "    /// remain live and pinned at the same address for as long as the returned vtable (or any"
    )?;
    writeln!(
        f,
        "    /// copy of it) is used, and have exclusive mutable access during every slot call."
    )?;
    writeln!(
        f,
        "    /// Callers must invoke slots serialized, non-reentrantly, and on the owning thread"
    )?;
    writeln!(f, "    /// with valid borrowed arguments.")?;
    writeln!(
        f,
        "    pub const unsafe fn vtable_from_ptr(adapter: *mut Self) -> {raw}::{name} {{"
    )?;
    writeln!(f, "        {raw}::{name} {{")?;
    writeln!(f, "            ctx: adapter.cast::<core::ffi::c_void>(),")?;
    for func in &api.functions {
        let field = RustGen::rust_ident(&func.name);
        let tramp = format!("trampoline_{}", func.name);
        writeln!(f, "            {field}: Self::{tramp},")?;
    }
    writeln!(f, "        }}")?;
    writeln!(f, "    }}")?;
    writeln!(f)?;
    writeln!(
        f,
        "    /// Runs `f` with a live [`{raw}::{name}`] vtable backed by `self`."
    )?;
    writeln!(f, "    ///")?;
    writeln!(f, "    /// # Safety")?;
    writeln!(
        f,
        "    /// The vtable pointer and any copy of it must not outlive `f`, and callers must"
    )?;
    writeln!(
        f,
        "    /// invoke its slots serialized, non-reentrantly, and on the same thread as `with_vtable`,"
    )?;
    writeln!(
        f,
        "    /// passing `ctx` paired with this vtable and valid borrowed `RawStr` views and enums."
    )?;
    writeln!(
        f,
        "    pub unsafe fn with_vtable<R>(&mut self, f: impl FnOnce(&{raw}::{name}) -> R) -> R {{"
    )?;
    writeln!(
        f,
        "        // SAFETY: `self` stays live and pinned at this address for the duration of `f`; caller upholds serialized single-thread access."
    )?;
    writeln!(
        f,
        "        let vtable = unsafe {{ Self::vtable_from_ptr(self as *mut Self) }};"
    )?;
    writeln!(f, "        f(&vtable)")?;
    writeln!(f, "    }}")?;
    writeln!(f)?;
    writeln!(f, "    /// # Safety")?;
    writeln!(
        f,
        "    /// When non-null, `ctx` must point to a live `Self` with exclusive mutable access for"
    )?;
    writeln!(
        f,
        "    /// the duration of `dispatch`, and calls must be serialized, non-reentrant, and on"
    )?;
    writeln!(f, "    /// the same thread.")?;
    writeln!(f, "    unsafe fn dispatch<R>(")?;
    writeln!(f, "        ctx: *mut core::ffi::c_void,")?;
    writeln!(f, "        slot: &'static str,")?;
    writeln!(f, "        fallback: R,")?;
    writeln!(f, "        call: impl FnOnce(&mut H) -> R,")?;
    writeln!(f, "    ) -> R {{")?;
    writeln!(
        f,
        "        if ctx.is_null() || !ctx.cast::<Self>().is_aligned() {{"
    )?;
    writeln!(f, "            return fallback;")?;
    writeln!(f, "        }}")?;
    writeln!(
        f,
        "        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {{"
    )?;
    writeln!(
        f,
        "            // SAFETY: caller guarantees non-null `ctx` points to a live `Self` for serialized, non-reentrant, same-thread calls."
    )?;
    writeln!(
        f,
        "            let adapter = unsafe {{ &mut *ctx.cast::<Self>() }};"
    )?;
    writeln!(f, "            if !adapter.policy.allow_call(slot) {{")?;
    writeln!(f, "                return None;")?;
    writeln!(f, "            }}")?;
    writeln!(f, "            Some(call(&mut adapter.host))")?;
    writeln!(f, "        }}));")?;
    writeln!(f, "        match result {{")?;
    writeln!(f, "            Ok(Some(value)) => value,")?;
    writeln!(f, "            Ok(None) => fallback,")?;
    writeln!(f, "            Err(payload) => {{")?;
    writeln!(f, "                Self::drop_swallowing_panic(payload);")?;
    writeln!(
        f,
        "                let hook = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {{"
    )?;
    writeln!(
        f,
        "                    // SAFETY: `result` unwound before returning, so no borrow of `Self` remains; caller guarantees exclusivity."
    )?;
    writeln!(
        f,
        "                    let adapter = unsafe {{ &mut *ctx.cast::<Self>() }};"
    )?;
    writeln!(f, "                    adapter.policy.on_panic(slot);")?;
    writeln!(f, "                }}));")?;
    writeln!(f, "                if let Err(hook_err) = hook {{")?;
    writeln!(
        f,
        "                    Self::drop_swallowing_panic(hook_err);"
    )?;
    writeln!(f, "                }}")?;
    writeln!(f, "                fallback")?;
    writeln!(f, "            }}")?;
    writeln!(f, "        }}")?;
    writeln!(f, "    }}")?;
    writeln!(f)?;
    writeln!(f, "    fn drop_swallowing_panic<T>(value: T) {{")?;
    writeln!(
        f,
        "        if let Err(err) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(value))) {{"
    )?;
    writeln!(f, "            core::mem::forget(err);")?;
    writeln!(f, "        }}")?;
    writeln!(f, "    }}")?;

    for func in &api.functions {
        let tramp = format!("trampoline_{}", func.name);
        let method = RustGen::rust_ident(RustGen::facade_method_name(&func.name));
        let pfx = internal_prefix(func);
        let params = host_param_list(raw, func, borrowed, &pfx);
        let (raw_params, decode_stmts, call_args) =
            (params.raw, params.decode_stmts, params.call_args);
        let ret_suffix = match &func.return_val {
            Some(v) => format!(" -> {}", RustGen::rust_field_type(raw, v)),
            None => String::new(),
        };
        writeln!(f)?;
        writeln!(f, "    /// # Safety")?;
        writeln!(
            f,
            "    /// Must satisfy [`Self::with_vtable`]: `{pfx}ctx` must point to a live `Self` for the"
        )?;
        writeln!(
            f,
            "    /// host-provided lifetime, calls must be serialized, non-reentrant, and on the owning"
        )?;
        writeln!(
            f,
            "    /// thread, and borrowed `RawStr`/bool/enum arguments must be valid for the call."
        )?;
        writeln!(
            f,
            "    unsafe extern \"C\" fn {tramp}({}){ret_suffix} {{",
            raw_params.join(", ")
        )?;
        let fallback_arg = if func.return_val.is_some() {
            writeln!(f, "        let {pfx}fallback = {{")?;
            write_fallback_expr(f, raw, func, "            ", &pfx)?;
            writeln!(f, "        }};")?;
            format!("{pfx}fallback")
        } else {
            "()".to_owned()
        };
        let is_unsafe = host_method_has_raw_ptr(func);
        writeln!(f, "        let {pfx}call = |{pfx}host: &mut H| {{")?;
        for stmt in &decode_stmts {
            writeln!(f, "            {stmt}")?;
        }
        if is_unsafe {
            writeln!(
                f,
                "            // SAFETY: caller contract guarantees raw pointer/slice arguments satisfy the C ABI preconditions for this call."
            )?;
            writeln!(
                f,
                "            unsafe {{ {pfx}host.{method}({}) }}",
                call_args.join(", ")
            )?;
        } else {
            writeln!(
                f,
                "            {pfx}host.{method}({})",
                call_args.join(", ")
            )?;
        }
        writeln!(f, "        }};")?;
        writeln!(
            f,
            "        // SAFETY: forwarded from `{tramp}`'s contract (`{pfx}ctx` matches `Self::with_vtable`)."
        )?;
        writeln!(
            f,
            "        unsafe {{ Self::dispatch({pfx}ctx, \"{}\", {fallback_arg}, {pfx}call) }}",
            func.name
        )?;
        writeln!(f, "    }}")?;
    }

    writeln!(f, "}}")?;
    writeln!(f)?;
    Ok(())
}

/// Emits `<dir>/<def>.rs` for a def containing at least one `#[vtable(...)]` API.
/// Returns `true` if a file was written.
#[cfg(test)]
pub fn generate(
    dir: &str,
    api_def: &ApiDef,
    all_defs: &[ApiDef],
    raw_path: &str,
    script: &str,
    doc_refs: &DocRefs,
) -> io::Result<bool> {
    generate_with_shared(dir, api_def, all_defs, raw_path, None, script, doc_refs)
}

/// Emits `<dir>/<def>.rs` for a def containing at least one `#[vtable(...)]` API.
/// When `shared_path` is `Some(path)`, re-exports borrowed config structs from
/// `<path>::<def>` instead of emitting duplicate definitions. Returns `true` if written.
pub fn generate_with_shared(
    dir: &str,
    api_def: &ApiDef,
    all_defs: &[ApiDef],
    raw_path: &str,
    shared_path: Option<&str>,
    script: &str,
    doc_refs: &DocRefs,
) -> io::Result<bool> {
    let vtables: Vec<&Api> = api_def
        .apis
        .iter()
        .filter(|api| api.vtable.is_some())
        .collect();
    if vtables.is_empty() {
        return Ok(false);
    }

    let types = TypeIndex::build(all_defs);
    let b_structs = borrowed_structs(api_def, all_defs);
    let b_names: HashSet<&str> = b_structs.iter().map(|s| s.name.as_str()).collect();
    assert_no_raw_str_structs(api_def, all_defs, &b_names);
    let mut body = Vec::new();
    if let Some(path) = shared_path {
        if !b_structs.is_empty() {
            let names: Vec<&str> = b_structs.iter().map(|s| s.name.as_str()).collect();
            writeln!(
                body,
                "pub use {path}::{}::{{{}}};",
                api_def.base_filename,
                names.join(", ")
            )?;
            writeln!(body)?;
        }
    } else {
        for sdef in &b_structs {
            write_borrowed_struct(&mut body, raw_path, sdef, &b_names, false, true, all_defs)?;
        }
    }
    for api in vtables {
        generate_api_host(&mut body, raw_path, api, &types, &b_names)?;
    }

    let text = String::from_utf8(body).expect("api_gen: vtable host output is UTF-8");
    let text = doc_refs.to_rust(&text);
    let filename = format!("{}/{}.rs", dir, api_def.base_filename);
    let mut out = BufWriter::new(File::create(filename)?);
    write!(out, "{}\n{text}", emit_util::header(script))?;
    Ok(true)
}

/// Emits `<dir>/mod.rs` listing every generated vtable host adapter module.
pub fn write_mod_file(
    dir: &str,
    modules: &[String],
    allow_dead_code: bool,
    script: &str,
) -> io::Result<()> {
    let mut out = BufWriter::new(File::create(format!("{}/mod.rs", dir))?);
    writeln!(out, "{}", emit_util::header(script))?;
    if allow_dead_code {
        writeln!(out, "#![allow(dead_code)]")?;
        writeln!(out)?;
    }
    for m in modules {
        writeln!(out, "pub mod {m};")?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::{generate, naming::Naming, Config};
    use std::process::Command;

    #[test]
    fn projected_vtable_host_adapter_enforces_policy_and_catches_panics() {
        let dir = std::env::temp_dir().join(format!("api_gen_vtable_host_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let ref_dir = dir.join("ref_api");
        let svc_dir = dir.join("svc_api");
        let c_inc = dir.join("include");
        let c_dir = c_inc.join("flowi");
        let rust_dir = dir.join("sys");
        let facade_dir = dir.join("facade");
        let host_dir = dir.join("host");
        std::fs::create_dir_all(&ref_dir).unwrap();
        std::fs::create_dir_all(&svc_dir).unwrap();

        std::fs::write(
            ref_dir.join("widgets.def"),
            "#[module(ui)]\n\
             struct Signal { clicked: bool }\n\
             struct WidgetConfig { id_override: String, theme_override: *const u8 }\n\
             struct CheckboxConfig { label_on_left: bool, widget: WidgetConfig }\n\
             api Checkbox {\n\
                 new_impl(label: String, checked: *bool, config: CheckboxConfig) -> Signal\n\
             }\n",
        )
        .unwrap();
        std::fs::write(
            svc_dir.join("widgets_v1.def"),
            "#[module(service)]\n\
             #[attributes(Copy)]\n\
             struct PluginWidgetConfig from WidgetConfig {\n\
                 omit theme_override\n\
             }\n\
             #[attributes(Copy)]\n\
             struct PluginCheckboxConfig from CheckboxConfig {\n\
                 widget: PluginWidgetConfig,\n\
             }\n\
             #[vtable(\"flowi.widgets.v1\", prefix = \"fl_w1\")]\n\
             api WidgetsV1 {\n\
                 from Checkbox::new_impl as checkbox(\n\
                     [out] checked,\n\
                     config: PluginCheckboxConfig,\n\
                 ) -> CheckboxResult\n\
             }\n",
        )
        .unwrap();

        generate(&Config {
            naming: Naming::new("Fl", "fl"),
            api_dir: svc_dir,
            reference_dirs: vec![ref_dir],
            c_include_root: Some(c_dir.clone()),
            c_include_prefix: Some("flowi".to_owned()),
            c_extern_c: true,
            c_layout_asserts: true,
            rust_dir: Some(rust_dir.clone()),
            rust_root: Some("crate::sys".to_owned()),
            facade_dir: Some(facade_dir.clone()),
            facade_raw_path: Some("crate::sys".to_owned()),
            vtable_host_dir: Some(host_dir.clone()),
            vtable_host_raw_path: Some("crate::sys".to_owned()),
            gen_script: Some("cargo test".to_owned()),
            ..Default::default()
        })
        .expect("generate projected vtable");

        let host_rs = std::fs::read_to_string(host_dir.join("widgets_v1.rs")).unwrap();
        let sys_rs = std::fs::read_to_string(rust_dir.join("widgets_v1.rs")).unwrap();
        let facade_rs = std::fs::read_to_string(facade_dir.join("widgets_v1.rs")).unwrap();

        let harness = dir.join("harness.rs");
        std::fs::write(
            &harness,
            format!(
                r#"
mod sys {{
    #[repr(C)]
    #[derive(Copy, Clone, Debug)]
    pub struct RawStr {{ pub data: *const core::ffi::c_char, pub packed: u64 }}
    impl RawStr {{
        pub const EMPTY: Self = Self {{ data: core::ptr::null(), packed: 0 }};
        pub fn borrow(s: &str) -> Self {{
            Self {{ data: s.as_ptr().cast(), packed: s.len() as u64 }}
        }}
        pub unsafe fn as_str<'a>(&self) -> &'a str {{
            if self.data.is_null() || self.packed == 0 {{ return ""; }}
            let bytes = unsafe {{ core::slice::from_raw_parts(self.data.cast::<u8>(), self.packed as usize) }};
            core::str::from_utf8(bytes).unwrap_or("")
        }}
    }}
    #[repr(C)]
    #[derive(Copy, Clone, Debug, PartialEq, Eq)]
    pub struct Signal {{ pub clicked: bool }}
    pub mod widgets_v1 {{
        {sys_rs}
    }}
    pub use widgets_v1::*;
}}
mod facade {{
    {facade_rs}
}}
mod host {{
    {host_rs}
}}

struct PanickingPayload;
impl Drop for PanickingPayload {{
    fn drop(&mut self) {{
        panic!("drop panic");
    }}
}}

struct FakeHost {{
    panic_next: bool,
    panic_payload: bool,
    calls: usize,
}}
impl host::WidgetsV1Host for FakeHost {{
    fn checkbox(&mut self, label: &str, checked: bool, cfg: host::PluginCheckboxConfig<'_>) -> sys::CheckboxResult {{
        self.calls += 1;
        if self.panic_payload {{
            std::panic::panic_any(PanickingPayload);
        }}
        if self.panic_next {{
            panic!("boom");
        }}
        assert_eq!(label, "Enable");
        assert_eq!(cfg.widget.id_override, "id-1");
        sys::CheckboxResult {{
            signal: sys::Signal {{ clicked: true }},
            checked: !checked,
        }}
    }}
}}
struct TestPolicy {{
    allow: bool,
    panic_on_hook: bool,
    panics: usize,
}}
impl host::WidgetsV1Policy for TestPolicy {{
    fn allow_call(&mut self, slot: &'static str) -> bool {{
        assert_eq!(slot, "checkbox");
        self.allow
    }}
    fn on_panic(&mut self, slot: &'static str) {{
        assert_eq!(slot, "checkbox");
        self.panics += 1;
        if self.panic_on_hook {{
            std::panic::panic_any(PanickingPayload);
        }}
    }}
}}

#[test]
fn exercises_adapter_end_to_end() {{
    let cfg = facade::PluginCheckboxConfig {{
        label_on_left: false,
        widget: facade::PluginWidgetConfig {{ id_override: "id-1" }},
    }};
    let raw_cfg = sys::PluginCheckboxConfig {{
        label_on_left: false,
        widget: sys::PluginWidgetConfig {{ id_override: sys::RawStr::EMPTY }},
    }};
    let mut adapter = host::WidgetsV1Adapter::new(
        FakeHost {{ panic_next: false, panic_payload: false, calls: 0 }},
        TestPolicy {{ allow: true, panic_on_hook: false, panics: 0 }},
    );
    unsafe {{
        adapter.with_vtable(|raw| {{
            let api = facade::WidgetsV1::from_raw(raw);
            let r = api.checkbox("Enable", false, cfg);
            assert!(r.signal.clicked && r.checked);
        }});
    }}
    assert_eq!(adapter.host.calls, 1);

    // Denied call preserves incoming [out] value (`checked = true`).
    adapter.policy.allow = false;
    unsafe {{
        adapter.with_vtable(|raw| {{
            let api = facade::WidgetsV1::from_raw(raw);
            let r = api.checkbox("Enable", true, cfg);
            assert!(!r.signal.clicked && r.checked);
        }});
    }}
    assert_eq!(adapter.host.calls, 1);

    // Trapped panic preserves incoming [out] value (`checked = true`).
    adapter.policy.allow = true;
    adapter.host.panic_next = true;
    unsafe {{
        adapter.with_vtable(|raw| {{
            let api = facade::WidgetsV1::from_raw(raw);
            let r = api.checkbox("Enable", true, cfg);
            assert!(!r.signal.clicked && r.checked);
        }});
    }}
    assert_eq!(adapter.policy.panics, 1);

    // A panic payload whose Drop panics does not abort across extern "C".
    adapter.host.panic_next = false;
    adapter.host.panic_payload = true;
    unsafe {{
        adapter.with_vtable(|raw| {{
            let api = facade::WidgetsV1::from_raw(raw);
            let r = api.checkbox("Enable", true, cfg);
            assert!(!r.signal.clicked && r.checked);
        }});
    }}
    assert_eq!(adapter.policy.panics, 2);

    // A panicking `on_panic` hook with a panicking payload destructor does not abort either.
    adapter.policy.panic_on_hook = true;
    unsafe {{
        adapter.with_vtable(|raw| {{
            let api = facade::WidgetsV1::from_raw(raw);
            let r = api.checkbox("Enable", true, cfg);
            assert!(!r.signal.clicked && r.checked);
        }});
    }}
    assert_eq!(adapter.policy.panics, 3);

    // Null ctx preserves incoming [out] value safely.
    unsafe {{
        adapter.with_vtable(|raw| {{
            let mut bad = *raw;
            bad.ctx = core::ptr::null_mut();
            let r = (bad.checkbox)(bad.ctx, sys::RawStr::EMPTY, true, raw_cfg);
            assert!(!r.signal.clicked && r.checked);
        }});
    }}
}}
"#
            ),
        )
        .unwrap();

        let bin = dir.join("harness_bin");
        let rustc = Command::new("rustc")
            .args([
                "--edition=2021",
                "--test",
                harness.to_str().unwrap(),
                "-o",
                bin.to_str().unwrap(),
            ])
            .output()
            .expect("invoke rustc");
        assert!(
            rustc.status.success(),
            "rustc failed:\n{}",
            String::from_utf8_lossy(&rustc.stderr)
        );
        let run = Command::new(&bin).output().expect("run harness");
        assert!(
            run.status.success(),
            "harness failed:\n{}\n{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );

        if let Some(cc) = ["cc", "clang", "gcc"].into_iter().find(|c| {
            Command::new(c)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        }) {
            let inc_core = c_dir.join("core");
            let inc_ui = c_dir.join("ui");
            std::fs::create_dir_all(&inc_core).unwrap();
            std::fs::create_dir_all(&inc_ui).unwrap();
            std::fs::write(
                inc_core.join("string.h"),
                "#pragma once\n#include <stdint.h>\ntypedef struct FlString { const char* data; uint64_t length; } FlString;\n",
            )
            .unwrap();
            std::fs::write(
                inc_ui.join("widgets.h"),
                "#pragma once\n#include <stdbool.h>\ntypedef struct FlSignal { bool clicked; } FlSignal;\n",
            )
            .unwrap();
            let probe = dir.join("probe.c");
            std::fs::write(
                &probe,
                "#include <flowi/service/widgets_v1.h>\n\
                 int probe(const FlWidgetsV1* api, FlString label, FlPluginCheckboxConfig cfg) {\n\
                     FlCheckboxResult r = fl_w1_checkbox(api, label, false, cfg);\n\
                     return r.checked ? 1 : 0;\n\
                 }\n",
            )
            .unwrap();
            for std_flag in ["-std=c11", "-std=c23"] {
                let status = Command::new(cc)
                    .args([
                        std_flag,
                        "-Wall",
                        "-Wextra",
                        "-Wpedantic",
                        "-Werror",
                        "-I",
                        c_inc.to_str().unwrap(),
                        "-c",
                        probe.to_str().unwrap(),
                        "-o",
                        dir.join("probe.o").to_str().unwrap(),
                    ])
                    .output()
                    .expect("invoke cc");
                assert!(
                    status.status.success(),
                    "{cc} {std_flag} failed:\n{}",
                    String::from_utf8_lossy(&status.stderr)
                );
            }
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    #[should_panic(expected = "cannot synthesize a zero fallback")]
    fn host_adapter_rejects_return_enum_without_zero_variant() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "enum Mode { On = 1, Off = 2, }\n\
             #[vtable(\"test.v1\")]\n\
             api TestV1 { mode() -> Mode }",
            "bad.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir =
            std::env::temp_dir().join(format!("api_gen_vtable_nozero_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    #[should_panic(expected = "cannot synthesize a zero fallback")]
    fn host_adapter_rejects_local_opaque_struct_return() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "#[attributes(Opaque)]\nstruct Handle {}\n\
             #[vtable(\"test.v1\")]\n\
             api TestV1 { get() -> Handle }",
            "bad.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir =
            std::env::temp_dir().join(format!("api_gen_vtable_opaque_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    #[should_panic(expected = "cannot synthesize a zero fallback")]
    fn host_adapter_rejects_void_return() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "#[vtable(\"test.v1\")]\n\
             api TestV1 { noop() -> void }",
            "bad.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir = std::env::temp_dir().join(format!("api_gen_vtable_void_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    fn host_adapter_handles_keyword_slot_and_adapter_param_name() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "#[vtable(\"test.v1\")]\n\
             api TestV1 { type(adapter: i32, result: i32) -> i32 }",
            "kw.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir = std::env::temp_dir().join(format!("api_gen_vtable_kw_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        )
        .unwrap();
        let out = std::fs::read_to_string(dir.join("kw.rs")).unwrap();
        assert!(out.contains("fn trampoline_type("), "{out}");
        assert!(!out.contains("trampoline_r#type"), "{out}");
        assert!(out.contains("_fl_ctx: *mut core::ffi::c_void"), "{out}");
        assert!(
            out.contains("Self::dispatch(_fl_ctx, \"type\", _fl_fallback, _fl_call)"),
            "{out}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn host_adapter_disambiguates_fl_prefixed_params() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "#[vtable(\"test.v1\")]\n\
             api TestV1 { draw(_fl_ctx: i32, _fl_adapter: i32) -> i32 }",
            "pfx.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir = std::env::temp_dir().join(format!("api_gen_vtable_pfx_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        )
        .unwrap();
        let out = std::fs::read_to_string(dir.join("pfx.rs")).unwrap();
        assert!(out.contains("_fl__ctx: *mut core::ffi::c_void"), "{out}");
        assert!(
            out.contains("Self::dispatch(_fl__ctx, \"draw\", _fl__fallback, _fl__call)"),
            "{out}"
        );
        assert!(
            out.contains("_fl__host.draw(_fl_ctx, _fl_adapter)"),
            "{out}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn host_adapter_reuses_shared_default_configs_and_single_dispatch_helper() {
        let dir =
            std::env::temp_dir().join(format!("api_gen_vtable_shared_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let svc_dir = dir.join("svc");
        let facade_dir = dir.join("facade");
        let host_dir = dir.join("host");
        std::fs::create_dir_all(&svc_dir).unwrap();
        std::fs::write(
            svc_dir.join("widgets.def"),
            "#[attributes(Copy)]\n\
             struct Cfg { label: String, step: f32 }\n\
             #[vtable(\"test.widgets.v1\")]\n\
             api Widgets {\n\
                 draw_a(cfg: Cfg) -> i32\n\
                 draw_b(cfg: Cfg) -> i32\n\
             }\n",
        )
        .unwrap();
        generate(&Config {
            naming: Naming::new("Fl", "fl"),
            api_dir: svc_dir,
            facade_dir: Some(facade_dir.clone()),
            facade_raw_path: Some("crate::abi".to_owned()),
            vtable_host_dir: Some(host_dir.clone()),
            vtable_host_raw_path: Some("crate::abi".to_owned()),
            vtable_host_shared_path: Some("crate::service_api".to_owned()),
            gen_script: Some("test".to_owned()),
            ..Default::default()
        })
        .unwrap();
        let facade_rs = std::fs::read_to_string(facade_dir.join("widgets.rs")).unwrap();
        let host_rs = std::fs::read_to_string(host_dir.join("widgets.rs")).unwrap();
        assert!(
            facade_rs.contains("#[derive(Copy, Clone, Default)]"),
            "{facade_rs}"
        );
        assert!(
            facade_rs.contains("pub(crate) unsafe fn from_raw"),
            "{facade_rs}"
        );
        assert!(
            host_rs.contains("pub use crate::service_api::widgets::{Cfg};"),
            "{host_rs}"
        );
        assert!(!host_rs.contains("pub struct Cfg"), "{host_rs}");
        assert_eq!(
            host_rs.matches("unsafe fn dispatch<R>(").count(),
            1,
            "{host_rs}"
        );
        assert_eq!(
            host_rs.matches("fn drop_swallowing_panic<T>(").count(),
            1,
            "{host_rs}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn borrowed_default_handles_zeroed_structs_handles_and_non_default_enums() {
        let dir = std::env::temp_dir().join(format!("api_gen_vtable_def_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let svc_dir = dir.join("svc");
        let facade_dir = dir.join("facade");
        let rust_dir = dir.join("sys");
        std::fs::create_dir_all(&svc_dir).unwrap();
        std::fs::write(
            svc_dir.join("defs.def"),
            "#[handle(u32, invalid = 0)]\n\
             #[attributes(Default)]\n\
             struct ItemId {}\n\
             #[attributes(Copy)]\n\
             struct Rgb { r: u8, g: u8, b: u8 }\n\
             #[attributes(Copy)]\n\
             struct Inner { label: String, color: Rgb, id: ItemId }\n\
             #[attributes(Copy)]\n\
             struct Outer { inner: Inner, count: u32 }\n\
             #[attributes(Copy)]\n\
             struct WithEnum { label: String, mode: Mode }\n\
             enum Mode { A, B }\n\
             #[vtable(\"test.defs.v1\")]\n\
             api Defs {\n\
                 a(outer: Outer) -> i32\n\
                 b(with_enum: WithEnum) -> i32\n\
             }\n",
        )
        .unwrap();
        generate(&Config {
            naming: Naming::new("Fl", "fl"),
            api_dir: svc_dir,
            rust_dir: Some(rust_dir.clone()),
            rust_root: Some("crate::sys".to_owned()),
            facade_dir: Some(facade_dir.clone()),
            facade_raw_path: Some("crate::sys".to_owned()),
            gen_script: Some("test".to_owned()),
            ..Default::default()
        })
        .unwrap();
        let sys_rs = std::fs::read_to_string(rust_dir.join("defs.rs")).unwrap();
        let facade_rs = std::fs::read_to_string(facade_dir.join("defs.rs")).unwrap();
        assert!(
            facade_rs.contains("impl Default for Inner<'_>"),
            "{facade_rs}"
        );
        assert!(
            facade_rs.contains("color: unsafe { core::mem::zeroed() }"),
            "{facade_rs}"
        );
        assert!(
            facade_rs.contains("id: unsafe { core::mem::zeroed() }"),
            "{facade_rs}"
        );
        assert!(!facade_rs.contains("ItemId::default()"), "{facade_rs}");
        assert!(
            facade_rs.contains("#[derive(Copy, Clone, Default)]\npub struct Outer<'a>"),
            "{facade_rs}"
        );
        assert!(
            facade_rs.contains("#[derive(Copy, Clone)]\npub struct WithEnum<'a>"),
            "{facade_rs}"
        );
        assert!(
            !facade_rs.contains("impl Default for WithEnum"),
            "{facade_rs}"
        );

        let harness = dir.join("compile_check.rs");
        std::fs::write(
            &harness,
            format!(
                "pub mod sys {{\n\
                    #[repr(C)]\n\
                    #[derive(Copy, Clone, Debug)]\n\
                    pub struct RawStr {{ pub data: *const core::ffi::c_char, pub packed: u64 }}\n\
                    impl RawStr {{\n\
                        pub fn borrow(s: &str) -> Self {{ Self {{ data: s.as_ptr().cast(), packed: s.len() as u64 }} }}\n\
                    }}\n\
                    pub mod defs {{\n{sys_rs}\n}}\n\
                    pub use defs::*;\n\
                }}\n\
                pub mod facade {{\n{facade_rs}\n}}\n\
                pub fn use_defaults() -> (facade::Outer<'static>, facade::Inner<'static>) {{\n\
                    (facade::Outer::default(), facade::Inner::default())\n\
                }}\n"
            ),
        )
        .unwrap();
        let out_lib = dir.join("libcompile_check.rlib");
        let rustc = Command::new("rustc")
            .args([
                "--edition=2021",
                "--crate-type=lib",
                harness.to_str().unwrap(),
                "-o",
                out_lib.to_str().unwrap(),
            ])
            .output()
            .expect("invoke rustc");
        assert!(
            rustc.status.success(),
            "rustc failed:\n{}",
            String::from_utf8_lossy(&rustc.stderr)
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    #[should_panic(expected = "requires [out] arg `out`")]
    fn host_adapter_rejects_non_copy_out_arg() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "struct NonCopy { x: i32 }\n\
             api Base { f(out: *NonCopy) }\n\
             #[vtable(\"test.v1\")]\n\
             api TestV1 { from Base::f([out] out) -> Res }",
            "nc.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir = std::env::temp_dir().join(format!("api_gen_vtable_nc_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    fn host_adapter_lowers_reference_def_string_config() {
        let mut upstream = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "struct TextCfg { label: String }",
            "up.def",
            &mut upstream,
        );
        let mut svc = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "#[vtable(\"test.v1\")]\n\
             api TestV1 { show(cfg: TextCfg) }",
            "svc.def",
            &mut svc,
        );
        let mut defs = vec![upstream, svc];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir =
            std::env::temp_dir().join(format!("api_gen_vtable_refstr_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        super::generate(
            dir.to_str().unwrap(),
            &defs[1],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        )
        .unwrap();
        let out = std::fs::read_to_string(dir.join("svc.rs")).unwrap();
        assert!(out.contains("pub struct TextCfg<'a>"), "{out}");
        assert!(out.contains("pub label: &'a str"), "{out}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    #[should_panic(expected = "without a safe borrowed lowering")]
    fn host_adapter_rejects_pointer_to_string_bearing_struct() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "struct TextCfg { label: String }\n\
             #[vtable(\"test.v1\")]\n\
             api TestV1 { show(cfg: *const TextCfg) }",
            "ptr.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir =
            std::env::temp_dir().join(format!("api_gen_vtable_ptrstr_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    #[should_panic(expected = "cannot be lowered safely")]
    fn host_adapter_rejects_mixed_nested_string_and_pointer_config() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "struct Inner { label: String, ptr: *const u8 }\n\
             struct Outer { caption: String, inner: Inner }\n\
             #[vtable(\"test.v1\")]\n\
             api TestV1 { show(cfg: Outer) }",
            "mix.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir =
            std::env::temp_dir().join(format!("api_gen_vtable_mixstr_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    #[should_panic(expected = "without a safe borrowed lowering")]
    fn host_adapter_rejects_slice_of_string_bearing_struct() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "struct Item { label: String }\n\
             #[vtable(\"test.v1\")]\n\
             api TestV1 { draw([slice(Item)] items: *const void, count: u32) }",
            "slc.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir =
            std::env::temp_dir().join(format!("api_gen_vtable_slcstr_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    #[should_panic(expected = "without a safe borrowed lowering")]
    fn host_adapter_rejects_union_string_field() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "struct FmtArg { kind: u32, value: union { s: String, n: i64 } }\n\
             #[vtable(\"test.v1\")]\n\
             api TestV1 { log(arg: FmtArg) }",
            "uni.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir =
            std::env::temp_dir().join(format!("api_gen_vtable_unistr_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    #[should_panic(expected = "without a safe borrowed lowering")]
    fn facade_rejects_reference_and_nested_ptr_string_configs() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "struct TextCfg { label: String }\n\
             #[vtable(\"test.v1\")]\n\
             api TestV1 { show(cfg: &TextCfg) }",
            "ref.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir = std::env::temp_dir().join(format!("api_gen_vtable_ref_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = crate::rust_gen::RustGen::generate_facade_with_defs(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "test",
            None,
            "crate::sys",
            &doc_refs,
        );
    }

    #[test]
    #[should_panic(expected = "without a safe borrowed lowering")]
    fn host_adapter_rejects_nested_ptr_to_string_struct() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "struct TextCfg { label: String }\n\
             struct Outer { cfg: *const TextCfg }\n\
             #[vtable(\"test.v1\")]\n\
             api TestV1 { show(outer: Outer) }",
            "nptr.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir = std::env::temp_dir().join(format!("api_gen_vtable_nptr_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    #[should_panic(expected = "without a safe borrowed lowering")]
    fn host_adapter_rejects_mismatched_slice_pointee_string_struct() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "struct Item { label: String }\n\
             #[vtable(\"test.v1\")]\n\
             api TestV1 { draw([slice(u8)] items: *const Item, count: u32) }",
            "mslc.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir = std::env::temp_dir().join(format!("api_gen_vtable_mslc_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    fn host_adapter_preserves_keyword_out_arg_in_fallback() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "api Base { pick(type: *i32) }\n\
             #[vtable(\"test.v1\")]\n\
             api TestV1 { from Base::pick([out] type) -> PickResult }",
            "kwout.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir = std::env::temp_dir().join(format!("api_gen_vtable_kwout_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        )
        .unwrap();
        let out = std::fs::read_to_string(dir.join("kwout.rs")).unwrap();
        assert!(out.contains("_fl_fb.r#type = r#type;"), "{out}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    #[should_panic(expected = "without a safe borrowed lowering")]
    fn host_adapter_rejects_slice_of_raw_str() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "#[vtable(\"test.v1\")]\n\
             api TestV1 { draw([slice(RawStr)] items: *const void, count: u32) }",
            "rslc.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir = std::env::temp_dir().join(format!("api_gen_vtable_rslc_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    #[should_panic(expected = "without a safe borrowed lowering")]
    fn facade_rejects_slice_of_raw_str() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "#[vtable(\"test.v1\")]\n\
             api TestV1 { draw([slice(RawStr)] items: *const void, count: u32) }",
            "frslc.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir = std::env::temp_dir().join(format!("api_gen_vtable_frslc_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = crate::rust_gen::RustGen::generate_facade_with_defs(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "test",
            None,
            "crate::sys",
            &doc_refs,
        );
    }

    #[test]
    #[should_panic(expected = "without a safe borrowed lowering")]
    fn host_adapter_rejects_array_of_fl_string() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "#[vtable(\"test.v1\")]\n\
             api TestV1 { draw([array(FlString, 2)] items: *const FlString) }",
            "arrfls.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir =
            std::env::temp_dir().join(format!("api_gen_vtable_arrfls_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    #[should_panic(expected = "exposes untracked `RawStr`")]
    fn host_adapter_rejects_string_bearing_return_struct() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "struct TextCfg { label: String }\n\
             #[vtable(\"test.v1\")]\n\
             api TestV1 { get() -> TextCfg }",
            "retstr.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir =
            std::env::temp_dir().join(format!("api_gen_vtable_retstr_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let _ = super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        );
    }

    #[test]
    fn host_adapter_supports_scope_slots_and_vtable_from_ptr() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "#[vtable(\"test.scopes.v1\")]\n\
             api ScopesV1 {\n\
                 [scope_begin] begin_box(width: f32)\n\
                 [scope_end] end_box()\n\
             }",
            "scopes_v1.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Fl", "fl"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Fl", "fl"));
        let dir =
            std::env::temp_dir().join(format!("api_gen_vtable_scopes_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        assert!(super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        )
        .unwrap());
        let out = std::fs::read_to_string(dir.join("scopes_v1.rs")).unwrap();
        assert!(
            out.contains("fn begin_box(&mut self, width: f32);"),
            "{out}"
        );
        assert!(out.contains("fn end_box(&mut self);"), "{out}");
        assert!(
            out.contains("pub const unsafe fn vtable_from_ptr(adapter: *mut Self)"),
            "{out}"
        );
    }

    #[test]
    fn host_trampoline_with_raw_ptr_string_and_config_has_no_unused_unsafe() {
        let mut def = crate::api_parser::ApiDef::default();
        crate::api_parser::ApiParser::parse_string(
            "struct LabelCfg { text: String }\n\
             #[vtable(\"test.mixed\", version = 1)]\n\
             api Mixed {\n\
                 draw(label: String, cfg: LabelCfg, data: [*const u8]) -> u32\n\
             }",
            "mixed.def",
            &mut def,
        );
        let mut defs = vec![def];
        crate::api_parser::ApiParser::second_pass(&mut defs, &Naming::new("Pd", "pd"));
        let doc_refs = crate::doc_refs::DocRefs::new(&defs, &Naming::new("Pd", "pd"));
        let dir = std::env::temp_dir().join(format!(
            "api_gen_vtable_no_unused_unsafe_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        assert!(super::generate(
            dir.to_str().unwrap(),
            &defs[0],
            &defs,
            "crate::sys",
            "test",
            &doc_refs,
        )
        .unwrap());
        let host_rs = std::fs::read_to_string(dir.join("mixed.rs")).unwrap();

        let Some(rustc) = crate::rust_gen::tests::find_rustc() else {
            let _ = std::fs::remove_dir_all(&dir);
            return;
        };
        let harness = format!(
            "#![deny(unused_unsafe)]\n\
             mod sys {{\n\
                 #[repr(C)] #[derive(Copy, Clone)] pub struct RawStr {{ pub data: *const core::ffi::c_char, pub packed: u64 }}\n\
                 impl RawStr {{ pub fn borrow(_s: &str) -> Self {{ Self {{ data: core::ptr::null(), packed: 0 }} }} pub unsafe fn as_str<'a>(&self) -> &'a str {{ \"\" }} }}\n\
                 #[repr(C)] #[derive(Copy, Clone)] pub struct LabelCfg {{ pub text: RawStr }}\n\
                 #[repr(C)] #[derive(Copy, Clone)] pub struct Mixed {{\n\
                     pub ctx: *mut core::ffi::c_void,\n\
                     pub draw: unsafe extern \"C\" fn(*mut core::ffi::c_void, RawStr, LabelCfg, *const u8, u32) -> u32,\n\
                 }}\n\
             }}\n\
             mod host {{\n\
                 {host_rs}\n\
             }}\n\
             struct H;\n\
             impl host::MixedHost for H {{\n\
                 unsafe fn draw(&mut self, _label: &str, _cfg: host::LabelCfg<'_>, _data: *const u8, len: u32) -> u32 {{ len }}\n\
             }}\n\
             fn main() {{\n\
                 let _ = host::MixedAdapter::new(H, host::AllowAllMixedPolicy);\n\
             }}\n"
        );
        let src_path = dir.join("harness.rs");
        let bin_path = dir.join("harness");
        std::fs::write(&src_path, &harness).unwrap();
        let compile = Command::new(rustc)
            .args([
                "--edition=2021",
                src_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
            ])
            .output()
            .expect("spawn rustc");
        let _ = std::fs::remove_dir_all(&dir);
        assert!(
            compile.status.success(),
            "host adapter failed with deny(unused_unsafe):\n{}\n{harness}",
            String::from_utf8_lossy(&compile.stderr)
        );
    }
}
