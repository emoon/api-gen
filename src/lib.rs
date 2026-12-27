//! api_gen as a library: one generate(&Config) entry, driven by a project's own
//! naming + paths.

mod api_parser;
mod c_gen;
mod doc_refs;
mod emit_util;
mod inbound_gen;
mod layout;
mod marshal_gen;
pub mod naming;
pub mod pairing;
mod read_gen;
mod rust_gen;
mod safe_event_gen;
mod test_gen;
mod vtable_host_gen;

#[macro_use]
extern crate pest_derive;

use crate::api_parser::{ApiDef, ApiParser};
use crate::c_gen::Cgen;
use crate::doc_refs::DocRefs;
use crate::naming::Naming;
use crate::rust_gen::RustGen;
use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};

/// What a [`generate`] call could not do.
///
/// Covers the failures a caller can act on: the filesystem, and a [`Config`] that asks for an
/// output without the settings that output needs. A malformed `.def` still panics with a
/// diagnostic — that is an input bug to fix, not a condition to handle.
#[derive(Debug)]
pub enum Error {
    /// A filesystem operation failed. `doing` says what was being attempted.
    Io {
        /// What api_gen was doing, e.g. "creating" or "writing the C header for cursor".
        doing: String,
        /// The path it was doing it to.
        path: PathBuf,
        /// The underlying failure.
        source: std::io::Error,
    },
    /// The `Config` is internally inconsistent.
    Config(String),
    /// The IDL does not describe a consistent API.
    Idl(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Io {
                doing,
                path,
                source,
            } => {
                write!(f, "{} {}: {}", doing, path.display(), source)
            }
            Error::Config(msg) | Error::Idl(msg) => f.write_str(msg),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::Io { source, .. } => Some(source),
            _ => None,
        }
    }
}

/// What a [`generate`] call produced. Nothing is printed by the library; a caller that wants
/// progress on stdout formats this.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Summary {
    /// How many `.def` modules were processed.
    pub modules: usize,
    /// How many symbols the export list names, or 0 when no export dir was configured.
    pub exported_symbols: usize,
}

/// Tag an io error with what was being attempted and where.
fn io(doing: &str, path: &Path) -> impl FnOnce(std::io::Error) -> Error {
    let doing = doing.to_owned();
    let path = path.to_path_buf();
    move |source| Error::Io {
        doing,
        path,
        source,
    }
}

/// api_gen's emitters take `&str` paths, so a non-UTF-8 output dir is a config error.
fn utf8(path: &Path) -> Result<&str, Error> {
    path.to_str()
        .ok_or_else(|| Error::Config(format!("path is not valid UTF-8: {}", path.display())))
}

/// One project's codegen target: naming profile + input/output paths.
///
/// `Default` leaves every output off, so a caller names only the outputs it wants:
///
/// ```no_run
/// # use api_gen::{Config, naming::Naming};
/// api_gen::generate(&Config {
///     naming: Naming::new("Fl", "fl"),
///     api_dir: "api".into(),
///     c_include_root: Some("include/flowi".into()),
///     ..Default::default()
/// });
/// ```
#[derive(Debug, Clone, Default)]
pub struct Config {
    pub naming: Naming,
    /// Input defs: `<api_dir>/*.def`. These are the defs this run owns and emits.
    pub api_dir: PathBuf,
    /// Extra def directories parsed for their types but never emitted: the IDL of a
    /// library this project builds against. A def in `api_dir` may embed a type
    /// declared here by value, and the layout pass needs its size to resolve the
    /// embedder - but the header, binding and exported symbol for it belong to
    /// whoever owns that library, and emitting a second copy here would be the two-
    /// copies problem this exists to avoid.
    ///
    /// Cross-module C includes still point at the referenced type's own header, so
    /// the two projects must agree on `c_include_prefix`.
    pub reference_dirs: Vec<PathBuf>,
    /// Raw Rust FFI output dir (Flowi: rust/flowi_sys/src/generated).
    pub rust_dir: Option<PathBuf>,
    /// Rust module path that the raw bindings tree (`rust_dir`) uses to name types
    /// re-exported flat at the root of the raw bindings, e.g. `Some("crate::sys")`.
    /// None keeps `crate`.
    pub rust_root: Option<String>,
    /// C public-header root; per-module subdir created on demand.
    pub c_include_root: Option<PathBuf>,
    /// Ergonomic Rust façade output dir. None skips façade generation.
    pub facade_dir: Option<PathBuf>,
    /// Rust path under which the façade (`facade_dir`) names the raw bindings, e.g.
    /// `Some("crate::sys")`. None keeps `flowi_sys`.
    pub facade_raw_path: Option<String>,
    /// Output dir for generated Rust host-side adapters (`<Name>Policy`, `<Name>Host`,
    /// `<Name>Adapter`) for `#[vtable(...)]` APIs. None skips host-adapter generation.
    pub vtable_host_dir: Option<PathBuf>,
    /// Rust path under which generated host adapters (`vtable_host_dir`) name the raw
    /// bindings, e.g. `Some("crate::sys")`. None keeps `crate`.
    pub vtable_host_raw_path: Option<String>,
    /// Rust module root holding the façade's borrowed `#[vtable]` config structs, e.g.
    /// `Some("crate::service_api")`. When set, `facade_dir` emits `pub(crate) unsafe fn
    /// from_raw` on those structs and `vtable_host_dir` re-exports
    /// `<path>::<def>::<Struct>` instead of emitting duplicate types.
    pub vtable_host_shared_path: Option<String>,
    /// Rust trait path (e.g. `Some("crate::ServiceVtable")`) implemented via
    /// `unsafe impl <Trait> for <Api>` on each raw `#[vtable]` struct, binding it to
    /// its `SERVICE_NAME_CSTR` at compile time.
    pub vtable_service_trait: Option<String>,
    /// Enforce Flowi's ADR-0044 `.def` comment policy (rejects `#NNN`, `ADR`, `.def)`,
    /// `.h)`, and generator-meta wording in comments). Off by default so hex color
    /// literals like `#00FF00` in `.def` comments pass.
    pub enforce_comment_policy: bool,
    /// Rust path of the guard function (`crate::frame_thread::frame_thread_guard`) every façade
    /// forwarder of a `#[frame_context]` api block calls first, as
    /// `let _frame = <path>("<Block>::<fn>");`. It takes the entry-point name and returns a
    /// guard held across the C call. None emits no check even in a `#[frame_context]` block.
    pub facade_frame_guard: Option<String>,
    /// Rust path of the guard function for `#[frame_context(open_frame)]` blocks and
    /// `[frame(open_frame)]` slots, emitted as `let _frame = <path>("<Block>::<fn>");`.
    /// Required whenever any generated façade slot requests `open_frame`.
    pub facade_open_frame_guard: Option<String>,
    /// Rust path of the guard function for `#[frame_context(live_context)]` blocks and
    /// `[frame(live_context)]` slots, emitted as `let _frame = <path>("<Block>::<fn>");`.
    /// Required whenever any generated façade slot requests `live_context`.
    pub facade_live_context_guard: Option<String>,
    /// Output dir for the generated service-consume wrapper crate: one
    /// `<def>.rs` module per `#[attributes(service)]` def plus a mod.rs index.
    /// None skips wrapper generation.
    pub service_wrapper_dir: Option<PathBuf>,
    /// Module path, in the consumer crate, of the raw --rust-dir bindings tree
    /// (crate::generated). When set, a wrapper module forwards through those
    /// declarations - `crate::generated::<def>::<symbol>(...)` - instead of declaring
    /// its own extern "C" block. None keeps the self-contained module, the only
    /// option for a consumer that generates no raw tree.
    pub service_wrapper_raw_path: Option<String>,
    /// C cross-include prefix for a referenced type's own header.
    /// Some("flowi") -> `#include <flowi/<module>/x.h>`;
    /// None -> `#include "x.h"` (same-dir, no framework path).
    pub c_include_prefix: Option<String>,
    /// Wrap the generated C declarations in an extern "C" block so a shared
    /// header links correctly from C and C++.
    pub c_extern_c: bool,
    /// Output dir for the curated linker export list: the GNU version script
    /// (flowi.version) and the Windows module-def (flowi.def) naming exactly
    /// the public C symbols the shared library exports. None skips export-list
    /// generation.
    pub export_dir: Option<PathBuf>,
    /// Stem of the export-list files and the version-script node
    /// (flowi -> flowi.version / flowi.def / FLOWI_1.0). None keeps
    /// the flowi default.
    pub export_stem: Option<String>,
    /// Emit the version script without the `local: *;` catch-all, so the listed
    /// symbols are added to whatever else is already dynamically visible rather
    /// than curating the whole set.
    pub export_additive: bool,
    /// Emit static_assert layout pins (struct size + field offsets) into each
    /// generated C header, the C counterpart of the const _ block the Rust
    /// binding always carries. Opt-in: it changes previously emitted headers.
    pub c_layout_asserts: bool,
    /// SPDX licence identifier written under the banner of each generated C
    /// header (`// SPDX-License-Identifier: MIT`). None writes no licence line.
    pub c_spdx_license: Option<String>,
    /// Also emit the export set as a GNU linker dynamic list
    /// (`<stem>.dynlist`, -Wl,--dynamic-list= format), which an executable
    /// exporting to dlopen'd plugins uses instead of a version script.
    pub export_dynlist: bool,
    /// Also export the symbols of the `reference_dirs` defs. Right when the shared
    /// library links the referenced library in and is the one binary that exports
    /// both; wrong when the referenced library ships its own export list.
    pub export_include_references: bool,
    /// Files of extra symbols the export list carries beyond the IDL: one symbol per
    /// line, `#` starts a comment, every entry a C identifier. For the public symbols
    /// of hand-written headers, which no def describes.
    pub export_extra_symbol_files: Vec<PathBuf>,
    /// Also emit the export set as a flat one-symbol-per-line file
    /// (`<stem>_exports.txt`, no comments or banner, so a build script can read it
    /// line by line) for a consumer that links the library statically and re-exports
    /// the same set from its own executable.
    pub export_symbol_list: bool,
    /// Output dir for the host-side publish marshalling: one `<def>_marshal.rs` per
    /// def whose types pair with host views, plus a mod.rs index. None skips
    /// marshal generation.
    pub marshal_dir: Option<PathBuf>,
    /// Crate the emitted marshalling names the raw ABI types through
    /// (replay_plugin -> `use replay_plugin::<def> as abi;`).
    pub marshal_abi_crate: Option<String>,
    /// Verbatim use paths the emitted marshalling needs: the arena type, the
    /// string-into-arena type, and the array-publishing helper.
    pub marshal_uses: Vec<String>,
    /// Verbatim use paths the emitted inbound readers need: the slice-borrowing
    /// helper. Kept apart from marshal_uses - an unused import is a warning in
    /// the consumer's lane.
    pub inbound_uses: Vec<String>,
    /// Output dir for the consume-side readers: one `<def>_read.rs` per def with
    /// `#[read]` records. Emitted into the raw-bindings tree, so --rust-dir
    /// declares them. None skips read generation.
    pub read_dir: Option<PathBuf>,
    /// Module path, in the consumer crate, of the raw bindings tree the readers
    /// name the ABI types through (crate::generated).
    pub read_abi_path: Option<String>,
    /// Verbatim use paths the emitted readers need: the slice-borrowing helper.
    pub read_uses: Vec<String>,
    /// Cargo feature that turns the reader modules public. Off in a real plugin
    /// build; the tests that drive a reader directly enable it.
    pub read_test_feature: Option<String>,
    /// Module path, in the crate the marshalling is emitted into, of the reader
    /// modules the round-trip tests read back through (replay_plugin::generated).
    /// None skips test generation.
    pub test_read_path: Option<String>,
    /// Arena type the round-trip tests publish into: `<type>::new(bytes)` reserves
    /// one and as_raw() answers the raw pointer.
    pub test_arena: Option<String>,
    /// Script the emitted marshalling and readers name as the way to regenerate.
    /// None keeps the generic wording.
    pub gen_script: Option<String>,
    /// Emit `#![allow(dead_code)]` atop generated raw, service-wrapper, and
    /// vtable-host `mod.rs` files (and `facade_dir/mod.rs` when
    /// `facade_allow_dead_code` is `None`). A sys mirror of a full C API wants it;
    /// a consumer whose defs are 1:1 with its Rust surface leaves it off so an
    /// orphaned binding is a warning.
    pub rust_allow_dead_code: bool,
    /// Override `#![allow(dead_code)]` for `facade_dir/mod.rs` independently of
    /// `rust_allow_dead_code`. `None` falls back to `rust_allow_dead_code`.
    pub facade_allow_dead_code: Option<bool>,
    /// When non-empty, only emit raw Rust modules (`rust_dir` and its `mod.rs`) whose
    /// base filename is listed here. C headers, exports, and type resolution are unaffected.
    pub rust_only: Vec<String>,
    /// Raw Rust module base filenames to omit from `rust_dir` and its `mod.rs`.
    /// C headers, exports, and type resolution are unaffected.
    pub rust_exclude: Vec<String>,
}

fn gen_script(cfg: &Config) -> &str {
    cfg.gen_script
        .as_deref()
        .unwrap_or("the project's binding script")
}

/// Every `*.def` under `dir`, sorted, so a run's parse order never depends on the
/// filesystem's.
fn defs_in(dir: &Path) -> Result<Vec<PathBuf>, Error> {
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir)
        .map_err(io("reading", dir))?
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().map(|x| x == "def").unwrap_or(false))
        .collect();
    files.sort();
    Ok(files)
}

/// Fail when a doc comment names a member that its type or api block does not have.
fn check_doc_refs(doc_refs: &DocRefs, emitted: &[&ApiDef]) -> Result<(), Error> {
    let missing: Vec<String> = emitted
        .iter()
        .map(|def| (def, doc_refs.unresolved(def)))
        .filter(|(_, refs)| !refs.is_empty())
        .map(|(def, refs)| format!("{}:\n{}", def.filename, refs.join("\n")))
        .collect();
    if missing.is_empty() {
        return Ok(());
    }
    Err(Error::Idl(format!(
        "doc comment reference(s) name nothing in the IDL:\n{}",
        missing.join("\n")
    )))
}

pub fn generate(cfg: &Config) -> Result<Summary, Error> {
    let api_dir = &cfg.api_dir;
    if let Some(c_include_root) = &cfg.c_include_root {
        std::fs::create_dir_all(c_include_root).map_err(io("creating", c_include_root))?;
    }
    if let Some(rust_dir) = &cfg.rust_dir {
        std::fs::create_dir_all(rust_dir).map_err(io("creating", rust_dir))?;
    }
    if let Some(facade) = &cfg.facade_dir {
        std::fs::create_dir_all(facade).map_err(io("creating", facade))?;
    }
    if let Some(host_dir) = &cfg.vtable_host_dir {
        std::fs::create_dir_all(host_dir).map_err(io("creating", host_dir))?;
    }
    if let Some(wrapper_dir) = &cfg.service_wrapper_dir {
        std::fs::create_dir_all(wrapper_dir).map_err(io("creating", wrapper_dir))?;
    }

    let files = defs_in(api_dir)?;
    let mut api_defs: Vec<ApiDef> = Vec::with_capacity(files.len());
    for path in &files {
        let mut api_def = ApiDef::default();
        ApiParser::parse_file_with_policy(path, &mut api_def, cfg.enforce_comment_policy);
        api_defs.push(api_def);
    }

    // Reference defs join the type graph so the passes below see every type, then drop
    // out of every emission loop: `owned` is the set this run is allowed to write for.
    // A reference def that repeats a name from api_dir is a real conflict - two projects
    // both claiming one type - so it is rejected rather than silently shadowed.
    let owned: std::collections::HashSet<String> =
        api_defs.iter().map(|d| d.base_filename.clone()).collect();
    for dir in &cfg.reference_dirs {
        for path in &defs_in(dir)? {
            let mut api_def = ApiDef {
                is_reference: true,
                ..Default::default()
            };
            ApiParser::parse_file_with_policy(path, &mut api_def, cfg.enforce_comment_policy);
            if owned.contains(&api_def.base_filename) {
                return Err(Error::Config(format!(
                    "reference def {} also exists in api_dir {}; one project owns a def, \
                     not both",
                    path.display(),
                    api_dir.display()
                )));
            }
            api_defs.push(api_def);
        }
    }

    ApiParser::second_pass(&mut api_defs, &cfg.naming);
    api_defs.sort_by(|a, b| a.filename.cmp(&b.filename));

    // Everything downstream that EMITS walks this; everything that RESOLVES walks
    // api_defs.
    let emitted: Vec<&ApiDef> = api_defs
        .iter()
        .filter(|d| owned.contains(&d.base_filename))
        .collect();

    let doc_refs = DocRefs::new(&api_defs, &cfg.naming);
    check_doc_refs(&doc_refs, &emitted)?;

    let paired = pairing::resolve(&api_defs).map_err(|e| Error::Idl(e.to_string()))?;
    if let Some(marshal_dir) = &cfg.marshal_dir {
        let dir = utf8(marshal_dir)?;
        std::fs::create_dir_all(marshal_dir).map_err(io("creating", marshal_dir))?;
        let publishable = marshal_gen::publishable(&emitted, &paired);
        let abi_crate = cfg
            .marshal_abi_crate
            .as_deref()
            .ok_or_else(|| Error::Config("marshal_dir needs marshal_abi_crate".to_owned()))?;
        let mut modules = marshal_gen::generate(
            dir,
            &publishable,
            &paired,
            &marshal_gen::MarshalPaths {
                abi_crate,
                uses: &cfg.marshal_uses,
                script: gen_script(cfg),
            },
        )
        .map_err(io("writing marshalling into", marshal_dir))?;

        let inbound = inbound_gen::inbound(&emitted, &paired);
        modules.extend(
            inbound_gen::generate(
                dir,
                &inbound,
                &paired,
                &inbound_gen::InboundPaths {
                    abi_crate,
                    uses: &cfg.inbound_uses,
                    script: gen_script(cfg),
                },
            )
            .map_err(io("writing inbound readers into", marshal_dir))?,
        );

        let mut tests = match &cfg.test_read_path {
            Some(read_path) => test_gen::generate(
                dir,
                &paired,
                &publishable,
                &test_gen::TestPaths {
                    read_path,
                    arena: cfg.test_arena.as_deref().ok_or_else(|| {
                        Error::Config("test_read_path needs test_arena".to_owned())
                    })?,
                    script: gen_script(cfg),
                },
            )
            .map_err(io("writing round-trip tests into", marshal_dir))?,
            None => Vec::new(),
        };
        tests.extend(
            test_gen::generate_inbound(
                dir,
                &paired,
                &inbound,
                &test_gen::InboundTestPaths {
                    abi_crate,
                    uses: &cfg.marshal_uses,
                    script: gen_script(cfg),
                },
            )
            .map_err(io("writing inbound round-trip tests into", marshal_dir))?,
        );

        marshal_gen::write_mod_file(dir, &modules, &tests, gen_script(cfg))
            .map_err(io("writing mod.rs into", marshal_dir))?;
    }

    let mut read_modules = Vec::new();
    if let Some(read_dir) = &cfg.read_dir {
        std::fs::create_dir_all(read_dir).map_err(io("creating", read_dir))?;
        read_modules = read_gen::generate(
            utf8(read_dir)?,
            &paired,
            &read_gen::ReadPaths {
                abi_path: cfg
                    .read_abi_path
                    .as_deref()
                    .ok_or_else(|| Error::Config("read_dir needs read_abi_path".to_owned()))?,
                uses: &cfg.read_uses,
                script: gen_script(cfg),
            },
        )
        .map_err(io("writing readers into", read_dir))?;
    }

    let registry = layout::TypeRegistry::build(&api_defs);

    let mut type_loc: std::collections::BTreeMap<String, (String, String)> =
        std::collections::BTreeMap::new();
    for api_def in &api_defs {
        let loc = (api_def.module.clone(), api_def.base_filename.clone());
        for sdef in &api_def.structs {
            type_loc.insert(sdef.name.clone(), loc.clone());
        }
        for edef in &api_def.enums {
            type_loc.insert(edef.name.clone(), loc.clone());
        }
        for cb in &api_def.callbacks {
            type_loc.insert(cb.name.clone(), loc.clone());
        }
    }

    let rust_emitted: Vec<&ApiDef> = emitted
        .iter()
        .copied()
        .filter(|def| {
            let name = &def.base_filename;
            let included = cfg.rust_only.is_empty() || cfg.rust_only.iter().any(|n| n == name);
            let excluded = cfg.rust_exclude.iter().any(|n| n == name);
            included && !excluded
        })
        .collect();

    if let Some(rust_dir) = &cfg.rust_dir {
        RustGen::generate_mod_file(
            utf8(rust_dir)?,
            &rust_emitted,
            cfg.rust_allow_dead_code,
            &read_modules,
            cfg.read_test_feature.as_deref(),
            gen_script(cfg),
        )
        .map_err(io("writing mod.rs into", rust_dir))?;
    }

    // The readers a wrapper delegates to sit beside the raw modules the same path
    // names, so the read side needs no path of its own.
    let service_reads = cfg
        .read_abi_path
        .as_deref()
        .map(|path| rust_gen::ServiceReads {
            model: &paired,
            path,
        });

    let mut facade_modules: Vec<String> = Vec::new();
    let mut service_wrapper_modules: Vec<String> = Vec::new();
    let mut vtable_host_modules: Vec<String> = Vec::new();
    for api_def in &emitted {
        if let Some(rust_dir) = &cfg.rust_dir {
            if rust_emitted
                .iter()
                .any(|d| d.base_filename == api_def.base_filename)
            {
                RustGen::generate(
                    utf8(rust_dir)?,
                    api_def,
                    &registry,
                    gen_script(cfg),
                    cfg.rust_root.as_deref().unwrap_or("crate"),
                    cfg.vtable_service_trait.as_deref(),
                    &doc_refs,
                )
                .map_err(io(
                    &format!("writing Rust for {} into", api_def.base_filename),
                    rust_dir,
                ))?;
            }
        }
        // A service def with an unclassifiable slot hard-fails here by design.
        if let Some(wrapper_dir) = &cfg.service_wrapper_dir {
            if RustGen::generate_service_wrapper(
                utf8(wrapper_dir)?,
                api_def,
                &cfg.naming,
                cfg.service_wrapper_raw_path.as_deref(),
                service_reads.as_ref(),
                gen_script(cfg),
            )
            .map_err(io(
                &format!(
                    "writing the service wrapper for {} into",
                    api_def.base_filename
                ),
                wrapper_dir,
            ))? {
                service_wrapper_modules.push(api_def.base_filename.clone());
            }
        }
        if let Some(facade) = &cfg.facade_dir {
            if RustGen::generate_facade_with_shared(
                utf8(facade)?,
                api_def,
                &api_defs,
                gen_script(cfg),
                rust_gen::FrameGuardPaths {
                    default: cfg.facade_frame_guard.as_deref(),
                    open_frame: cfg.facade_open_frame_guard.as_deref(),
                    live_context: cfg.facade_live_context_guard.as_deref(),
                },
                cfg.facade_raw_path.as_deref().unwrap_or("flowi_sys"),
                cfg.vtable_host_shared_path.is_some(),
                &doc_refs,
            )? {
                facade_modules.push(api_def.base_filename.clone());
            }
        }
        if let Some(host_dir) = &cfg.vtable_host_dir {
            if vtable_host_gen::generate_with_shared(
                utf8(host_dir)?,
                api_def,
                &api_defs,
                cfg.vtable_host_raw_path.as_deref().unwrap_or("crate"),
                cfg.vtable_host_shared_path.as_deref(),
                gen_script(cfg),
                &doc_refs,
            )
            .map_err(io(
                &format!(
                    "writing the vtable host adapter for {} into",
                    api_def.base_filename
                ),
                host_dir,
            ))? {
                vtable_host_modules.push(api_def.base_filename.clone());
            }
        }
        if let Some(c_include_root) = &cfg.c_include_root {
            if api_def.has_real_types() || api_def.has_apis() || api_def.has_callbacks() {
                // Every def emits the real-type header plus `fl_*` prototypes and call
                // macros; a `#[attributes(service)]` def exports its slots under their
                // raw slot names instead.
                Cgen::generate_header(
                    utf8(c_include_root)?,
                    api_def,
                    &type_loc,
                    &cfg.naming,
                    cfg.c_include_prefix.as_deref(),
                    cfg.c_extern_c,
                    cfg.c_layout_asserts.then_some(&registry),
                    gen_script(cfg),
                    cfg.c_spdx_license.as_deref(),
                    &doc_refs,
                )
                .map_err(io(
                    &format!("writing the C header for {} into", api_def.base_filename),
                    c_include_root,
                ))?;
            }
        }
    }

    if let Some(facade) = &cfg.facade_dir {
        RustGen::generate_facade_mod_file(
            utf8(facade)?,
            &facade_modules,
            cfg.facade_allow_dead_code
                .unwrap_or(cfg.rust_allow_dead_code),
            gen_script(cfg),
        )
        .map_err(io("writing façade mod.rs into", facade))?;
    }

    if let Some(wrapper_dir) = &cfg.service_wrapper_dir {
        RustGen::generate_service_wrapper_mod_file(
            utf8(wrapper_dir)?,
            &service_wrapper_modules,
            cfg.rust_allow_dead_code,
            gen_script(cfg),
        )
        .map_err(io("writing service-wrapper mod.rs into", wrapper_dir))?;
    }

    if let Some(host_dir) = &cfg.vtable_host_dir {
        vtable_host_gen::write_mod_file(
            utf8(host_dir)?,
            &vtable_host_modules,
            cfg.rust_allow_dead_code,
            gen_script(cfg),
        )
        .map_err(io("writing vtable host mod.rs into", host_dir))?;
    }

    let mut exported_symbols = 0;
    if let Some(export_dir) = &cfg.export_dir {
        let stem = cfg.export_stem.as_deref().unwrap_or("flowi");
        let exported: Vec<&ApiDef> = if cfg.export_include_references {
            api_defs.iter().collect()
        } else {
            emitted.clone()
        };
        let symbols = export_symbols(&exported, &cfg.export_extra_symbol_files)?;
        exported_symbols = write_export_list(export_dir, stem, cfg, &symbols, gen_script(cfg))
            .map_err(io("writing the export list into", export_dir))?;
    }

    Ok(Summary {
        modules: emitted.len(),
        exported_symbols,
    })
}

/// Collect the public C symbol set the shared library exports and write it as both
/// a GNU linker version script (`<stem>.version`) and a Windows module-def
/// (`<stem>.def`) into export_dir, plus a GNU dynamic list (`<stem>.dynlist`)
/// when dynlist is set. The set is every api block function's c_name - including the
/// variadic ones, which Rust cannot declare - plus the entries of the extra symbol files.
fn export_symbols(
    api_defs: &[&ApiDef],
    extra_files: &[PathBuf],
) -> Result<BTreeSet<String>, Error> {
    let mut symbols: BTreeSet<String> = BTreeSet::new();
    for api_def in api_defs {
        for api in &api_def.apis {
            if api.vtable.is_some() {
                continue;
            }
            for func in &api.functions {
                symbols.insert(func.c_name.clone());
            }
        }
    }
    for path in extra_files {
        let text = std::fs::read_to_string(path).map_err(io("reading", path))?;
        for line in text.lines() {
            let symbol = line.trim();
            if symbol.is_empty() || symbol.starts_with('#') {
                continue;
            }
            if !is_c_identifier(symbol) {
                return Err(Error::Config(format!(
                    "{}: '{}' is not a C identifier. Export lists are one symbol per \
                     line, ASCII only.",
                    path.display(),
                    symbol
                )));
            }
            symbols.insert(symbol.to_owned());
        }
    }
    Ok(symbols)
}

fn is_c_identifier(s: &str) -> bool {
    let mut chars = s.chars();
    matches!(chars.next(), Some(c) if c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn write_export_list(
    export_dir: &Path,
    export_stem: &str,
    cfg: &Config,
    symbols: &BTreeSet<String>,
    script: &str,
) -> std::io::Result<usize> {
    std::fs::create_dir_all(export_dir)?;
    let additive = cfg.export_additive;

    let banner = format!(
        "@generated by api_gen - DO NOT EDIT. Regenerate with {}.",
        script
    );

    let version_path = export_dir.join(format!("{}.version", export_stem));
    let mut vf = std::io::BufWriter::new(std::fs::File::create(&version_path)?);
    writeln!(vf, "/* {} */", banner)?;
    writeln!(vf, "{}_1.0 {{", export_stem.to_uppercase())?;
    writeln!(vf, "  global:")?;
    for sym in symbols {
        writeln!(vf, "    {};", sym)?;
    }
    if !additive {
        writeln!(vf, "  local:")?;
        writeln!(vf, "    *;")?;
    }
    writeln!(vf, "}};")?;

    let def_path = export_dir.join(format!("{}.def", export_stem));
    let mut df = std::io::BufWriter::new(std::fs::File::create(&def_path)?);
    writeln!(df, "; {}", banner)?;
    writeln!(df, "EXPORTS")?;
    for sym in symbols {
        writeln!(df, "    {}", sym)?;
    }

    if cfg.export_symbol_list {
        let list_path = export_dir.join(format!("{}_exports.txt", export_stem));
        let mut sf = std::io::BufWriter::new(std::fs::File::create(&list_path)?);
        for sym in symbols {
            writeln!(sf, "{}", sym)?;
        }
    }

    if cfg.export_dynlist {
        let dynlist_path = export_dir.join(format!("{}.dynlist", export_stem));
        let mut lf = std::io::BufWriter::new(std::fs::File::create(&dynlist_path)?);
        writeln!(lf, "/* {} */", banner)?;
        writeln!(lf, "{{")?;
        for sym in symbols {
            writeln!(lf, "  {};", sym)?;
        }
        writeln!(lf, "}};")?;
    }

    Ok(symbols.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn service_wrapper_pass_needs_no_other_output_trees() {
        let root = std::env::temp_dir().join(format!(
            "api_gen_wrapper_only_{}_{}",
            std::process::id(),
            std::thread::current().name().unwrap_or("test")
        ));
        let api_dir = root.join("api");
        let wrapper_dir = root.join("wrappers");
        std::fs::create_dir_all(&api_dir).expect("create api dir");
        std::fs::write(
            api_dir.join("probe.def"),
            "#[attributes(service)] api Probe { probe_depth() -> u32 }",
        )
        .expect("write fixture");

        let summary = generate(&Config {
            naming: crate::naming::FL,
            api_dir,
            reference_dirs: Vec::new(),
            rust_dir: None,
            rust_root: None,
            c_include_root: None,
            facade_dir: None,
            facade_raw_path: None,
            vtable_host_dir: None,
            vtable_host_raw_path: None,
            vtable_host_shared_path: None,
            vtable_service_trait: None,
            enforce_comment_policy: false,
            facade_frame_guard: None,
            facade_open_frame_guard: None,
            facade_live_context_guard: None,
            service_wrapper_dir: Some(wrapper_dir.clone()),
            service_wrapper_raw_path: None,
            c_include_prefix: None,
            c_extern_c: false,
            c_layout_asserts: false,
            c_spdx_license: None,
            export_dir: None,
            export_stem: None,
            export_additive: false,
            export_dynlist: false,
            export_include_references: false,
            export_extra_symbol_files: Vec::new(),
            export_symbol_list: false,
            marshal_dir: None,
            marshal_abi_crate: None,
            marshal_uses: Vec::new(),
            inbound_uses: Vec::new(),
            read_dir: None,
            read_abi_path: None,
            read_uses: Vec::new(),
            read_test_feature: None,
            test_read_path: None,
            test_arena: None,
            gen_script: None,
            rust_allow_dead_code: false,
            facade_allow_dead_code: None,
            rust_only: Vec::new(),
            rust_exclude: Vec::new(),
        })
        .expect("wrapper-only generation");
        assert_eq!(summary.modules, 1);

        assert!(wrapper_dir.join("probe.rs").is_file());
        assert!(wrapper_dir.join("mod.rs").is_file());
        assert_eq!(
            std::fs::read_dir(&root).expect("read temp root").count(),
            2,
            "wrapper-only generation must not create discarded C or raw-Rust trees"
        );
        let _ = std::fs::remove_dir_all(root);
    }

    /// A library's defs join the type graph without being emitted: the embedder's own
    /// header and binding resolve the borrowed type's layout, but nothing is written for
    /// it and its symbols stay off this project's export list.
    #[test]
    fn reference_defs_resolve_layout_without_being_emitted() {
        let root = std::env::temp_dir().join(format!(
            "api_gen_reference_{}_{}",
            std::process::id(),
            std::thread::current().name().unwrap_or("test")
        ));
        let api_dir = root.join("api");
        let ref_dir = root.join("vendor-api");
        let rust_dir = root.join("rust");
        let include_root = root.join("include");
        let export_dir = root.join("exports");
        std::fs::create_dir_all(&api_dir).expect("create api dir");
        std::fs::create_dir_all(&ref_dir).expect("create reference dir");

        // The library owns Vec2; the embedder embeds it by value, so its own layout is
        // unresolvable unless the reference def is parsed.
        std::fs::write(
            ref_dir.join("math_data.def"),
            "struct Vec2 { x: f32, y: f32 }\napi Math { math_len(v: Vec2) -> f32 }",
        )
        .expect("write reference fixture");
        std::fs::write(
            api_dir.join("widget.def"),
            "struct WidgetBox { origin: Vec2, size: Vec2 }\n\
             api Widget { widget_emit(b: WidgetBox) -> u32 }",
        )
        .expect("write owned fixture");

        let summary = generate(&Config {
            naming: crate::naming::FL,
            api_dir,
            reference_dirs: vec![ref_dir],
            rust_dir: Some(rust_dir.clone()),
            c_include_root: Some(include_root.clone()),
            export_dir: Some(export_dir.clone()),
            c_layout_asserts: true,
            ..Default::default()
        })
        .expect("generation with a reference def");

        // Only the owned def counts as a module, and only its symbol is exported.
        assert_eq!(summary.modules, 1, "the reference def is not a module here");
        assert_eq!(
            summary.exported_symbols, 1,
            "math_len belongs to the library"
        );

        assert!(rust_dir.join("widget.rs").is_file());
        assert!(
            !rust_dir.join("math_data.rs").exists(),
            "a reference def must not be emitted"
        );
        assert!(!include_root.join("math_data/math_data.h").exists());

        let mod_rs = std::fs::read_to_string(rust_dir.join("mod.rs")).expect("read mod.rs");
        assert!(mod_rs.contains("widget"));
        assert!(
            !mod_rs.contains("math_data"),
            "the index must not declare a module that was never written"
        );

        // The borrowed type resolved: WidgetBox is two Vec2s, so 16 bytes.
        let widget_rs = std::fs::read_to_string(rust_dir.join("widget.rs")).expect("read widget");
        assert!(
            widget_rs.contains("size_of::<WidgetBox>() == 16"),
            "the embedder's layout must resolve through the reference def:\n{widget_rs}"
        );

        let version = std::fs::read_to_string(export_dir.join("flowi.version")).expect("exports");
        assert!(version.contains("widget_emit;"));
        assert!(
            !version.contains("math_len;"),
            "a reference def's symbols are exported by whoever owns it"
        );

        let _ = std::fs::remove_dir_all(root);
    }

    /// A project that links a referenced library into one binary exports both surfaces
    /// from one list, plus the symbols of its hand-written headers.
    #[test]
    fn export_list_merges_references_and_extra_symbols() {
        let root = std::env::temp_dir().join(format!(
            "api_gen_export_merge_{}_{}",
            std::process::id(),
            std::thread::current().name().unwrap_or("test")
        ));
        let api_dir = root.join("api");
        let ref_dir = root.join("vendor-api");
        let export_dir = root.join("exports");
        std::fs::create_dir_all(&api_dir).expect("create api dir");
        std::fs::create_dir_all(&ref_dir).expect("create reference dir");
        std::fs::write(
            ref_dir.join("math_data.def"),
            "api Math { math_len(a: u32) -> u32 }",
        )
        .expect("write reference fixture");
        std::fs::write(
            api_dir.join("widget.def"),
            "api Widget { widget_emit(a: u32) -> u32 }",
        )
        .expect("write owned fixture");
        let extra = root.join("extra.txt");
        std::fs::write(&extra, "# hand-written\nhand_one\n\nhand_one\n").expect("write extra");

        let cfg = Config {
            naming: crate::naming::FL,
            api_dir,
            reference_dirs: vec![ref_dir],
            export_dir: Some(export_dir.clone()),
            export_include_references: true,
            export_extra_symbol_files: vec![extra.clone()],
            export_symbol_list: true,
            ..Default::default()
        };
        let summary = generate(&cfg).expect("merged export list");
        assert_eq!(
            summary.exported_symbols, 3,
            "widget_emit, math_len, hand_one"
        );

        let list = std::fs::read_to_string(export_dir.join("flowi_exports.txt")).expect("list");
        let names: Vec<&str> = list.lines().collect();
        assert_eq!(
            names,
            ["fl_math_math_len", "fl_widget_widget_emit", "hand_one"]
        );
        let def = std::fs::read_to_string(export_dir.join("flowi.def")).expect("def");
        assert!(def.contains("    fl_math_math_len\n") && def.contains("    hand_one\n"));

        std::fs::write(&extra, "not-an-identifier\n").expect("write bad extra");
        let err = generate(&cfg).expect_err("a non-identifier entry is rejected");
        assert!(err.to_string().contains("not a C identifier"), "{err}");

        let _ = std::fs::remove_dir_all(root);
    }

    /// Two projects cannot both own one def. Shadowing silently would make which copy
    /// wins depend on directory order.
    #[test]
    fn a_reference_def_may_not_shadow_an_owned_one() {
        let root = std::env::temp_dir().join(format!(
            "api_gen_reference_clash_{}_{}",
            std::process::id(),
            std::thread::current().name().unwrap_or("test")
        ));
        let api_dir = root.join("api");
        let ref_dir = root.join("vendor-api");
        std::fs::create_dir_all(&api_dir).expect("create api dir");
        std::fs::create_dir_all(&ref_dir).expect("create reference dir");
        std::fs::write(
            api_dir.join("math_data.def"),
            "struct Vec2 { x: f32, y: f32 }",
        )
        .expect("write owned fixture");
        std::fs::write(
            ref_dir.join("math_data.def"),
            "struct Vec2 { x: f32, y: f32 }",
        )
        .expect("write reference fixture");

        let err = generate(&Config {
            naming: crate::naming::FL,
            api_dir,
            reference_dirs: vec![ref_dir],
            rust_dir: Some(root.join("rust")),
            ..Default::default()
        })
        .expect_err("a def owned on both sides must be rejected");
        assert!(
            matches!(err, Error::Config(ref m) if m.contains("math_data.def")),
            "unexpected error: {err}"
        );

        let _ = std::fs::remove_dir_all(root);
    }

    fn write_test_export_list(
        export_dir: &Path,
        cfg: &Config,
        api_defs: &[ApiDef],
    ) -> std::io::Result<usize> {
        let symbols = export_symbols(&crate::pairing::as_refs(api_defs), &[]).expect("symbols");
        write_export_list(export_dir, "flowi", cfg, &symbols, "scripts/gen.sh")
    }

    #[test]
    fn export_list_includes_variadic_api_functions() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "api Format { frame_string(fmt: *const char, ...) -> String }",
            "format.def",
            &mut api_def,
        );
        let mut api_defs = vec![api_def];
        ApiParser::second_pass(&mut api_defs, &crate::naming::FL);

        let export_dir =
            std::env::temp_dir().join(format!("api_gen_exports_{}", std::process::id()));
        std::fs::create_dir_all(&export_dir).expect("create export temp dir");
        write_test_export_list(
            &export_dir,
            &Config {
                export_additive: false,
                export_dynlist: false,
                ..Default::default()
            },
            &api_defs,
        )
        .expect("write export list");
        let version = std::fs::read_to_string(export_dir.join("flowi.version"))
            .expect("read generated version script");
        let _ = std::fs::remove_dir_all(&export_dir);

        assert!(
            version.contains("    fl_format_frame_string;"),
            "a public variadic declaration must name a real exported symbol"
        );
    }

    #[test]
    fn export_list_contains_only_idl_symbols() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "api Frame { set_alpha(alpha: u8) }",
            "frame.def",
            &mut api_def,
        );
        let mut api_defs = vec![api_def];
        ApiParser::second_pass(&mut api_defs, &crate::naming::FL);

        let export_dir =
            std::env::temp_dir().join(format!("api_gen_idl_exports_{}", std::process::id()));
        std::fs::create_dir_all(&export_dir).expect("create export temp dir");
        write_test_export_list(
            &export_dir,
            &Config {
                export_additive: false,
                export_dynlist: false,
                ..Default::default()
            },
            &api_defs,
        )
        .expect("write export list");
        let module_def = std::fs::read_to_string(export_dir.join("flowi.def"))
            .expect("read generated module definition");
        let _ = std::fs::remove_dir_all(&export_dir);

        assert_eq!(
            module_def,
            "; @generated by api_gen - DO NOT EDIT. Regenerate with scripts/gen.sh.\nEXPORTS\n    fl_frame_set_alpha\n"
        );
    }

    #[test]
    fn export_dynlist_is_opt_in_and_matches_symbol_set() {
        let mut api_def = ApiDef::default();
        ApiParser::parse_string(
            "api Frame { set_alpha(alpha: u8) }",
            "frame.def",
            &mut api_def,
        );
        let mut api_defs = vec![api_def];
        ApiParser::second_pass(&mut api_defs, &crate::naming::FL);

        let export_dir =
            std::env::temp_dir().join(format!("api_gen_dynlist_exports_{}", std::process::id()));
        std::fs::create_dir_all(&export_dir).expect("create export temp dir");

        write_test_export_list(
            &export_dir,
            &Config {
                export_additive: true,
                export_dynlist: false,
                ..Default::default()
            },
            &api_defs,
        )
        .expect("write export list");
        assert!(
            !export_dir.join("flowi.dynlist").exists(),
            "dynlist emission must stay opt-in"
        );

        write_test_export_list(
            &export_dir,
            &Config {
                export_additive: true,
                export_dynlist: true,
                ..Default::default()
            },
            &api_defs,
        )
        .expect("write export list");
        let dynlist = std::fs::read_to_string(export_dir.join("flowi.dynlist"))
            .expect("read generated dynamic list");
        let _ = std::fs::remove_dir_all(&export_dir);

        assert_eq!(
            dynlist,
            "/* @generated by api_gen - DO NOT EDIT. Regenerate with scripts/gen.sh. */\n{\n  fl_frame_set_alpha;\n};\n"
        );
    }

    #[test]
    fn export_list_excludes_vtable_apis() {
        let mut ui = ApiDef::default();
        ApiParser::parse_string(
            "#[vtable(\"flowi.ui.v1\")]\napi UiV1 { text(s: String) }",
            "ui_v1.def",
            &mut ui,
        );
        let mut direct = ApiDef::default();
        ApiParser::parse_string("api Direct { ping() }", "direct.def", &mut direct);
        let mut api_defs = vec![ui, direct];
        ApiParser::second_pass(&mut api_defs, &crate::naming::FL);
        let symbols = export_symbols(&crate::pairing::as_refs(&api_defs), &[]).expect("symbols");
        assert!(symbols.contains("fl_direct_ping"));
        assert!(!symbols.iter().any(|s| s.contains("text")));
    }

    #[test]
    fn rust_only_and_rust_exclude_filter_only_rust_dir() {
        let root = std::env::temp_dir().join(format!("api_gen_rust_filter_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let api_dir = root.join("api");
        let only_dir = root.join("only");
        let excl_dir = root.join("excl");
        std::fs::create_dir_all(&api_dir).unwrap();
        std::fs::write(api_dir.join("alpha.def"), "struct Alpha { x: u32 }").unwrap();
        std::fs::write(api_dir.join("beta.def"), "struct Beta { y: u32 }").unwrap();

        generate(&Config {
            naming: crate::naming::FL,
            api_dir: api_dir.clone(),
            rust_dir: Some(only_dir.clone()),
            rust_only: vec!["alpha".to_owned()],
            ..Default::default()
        })
        .unwrap();
        assert!(only_dir.join("alpha.rs").is_file());
        assert!(!only_dir.join("beta.rs").exists());
        let only_mod = std::fs::read_to_string(only_dir.join("mod.rs")).unwrap();
        assert!(only_mod.contains("pub mod alpha;") && !only_mod.contains("beta"));

        generate(&Config {
            naming: crate::naming::FL,
            api_dir,
            rust_dir: Some(excl_dir.clone()),
            rust_exclude: vec!["alpha".to_owned()],
            ..Default::default()
        })
        .unwrap();
        assert!(!excl_dir.join("alpha.rs").exists());
        assert!(excl_dir.join("beta.rs").is_file());
        let excl_mod = std::fs::read_to_string(excl_dir.join("mod.rs")).unwrap();
        assert!(!excl_mod.contains("alpha") && excl_mod.contains("pub mod beta;"));

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn facade_allow_dead_code_splits_from_rust_allow_dead_code() {
        let root =
            std::env::temp_dir().join(format!("api_gen_facade_dead_code_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let api_dir = root.join("api");
        std::fs::create_dir_all(&api_dir).unwrap();
        std::fs::write(api_dir.join("widget.def"), "api Widget { ping() -> u32 }").unwrap();

        // Some(false) omits allow(dead_code) in facade_dir while rust_allow_dead_code: true
        // keeps it in rust_dir.
        let rust_split = root.join("rust_split");
        let facade_split = root.join("facade_split");
        generate(&Config {
            naming: crate::naming::FL,
            api_dir: api_dir.clone(),
            rust_dir: Some(rust_split.clone()),
            facade_dir: Some(facade_split.clone()),
            rust_allow_dead_code: true,
            facade_allow_dead_code: Some(false),
            ..Default::default()
        })
        .unwrap();
        let rust_mod = std::fs::read_to_string(rust_split.join("mod.rs")).unwrap();
        let facade_mod = std::fs::read_to_string(facade_split.join("mod.rs")).unwrap();
        assert!(rust_mod.contains("#![allow(dead_code)]"));
        assert!(!facade_mod.contains("#![allow(dead_code)]"));

        // None preserves fallback to rust_allow_dead_code.
        let facade_inherit = root.join("facade_inherit");
        generate(&Config {
            naming: crate::naming::FL,
            api_dir: api_dir.clone(),
            facade_dir: Some(facade_inherit.clone()),
            rust_allow_dead_code: true,
            facade_allow_dead_code: None,
            ..Default::default()
        })
        .unwrap();
        let inherit_mod = std::fs::read_to_string(facade_inherit.join("mod.rs")).unwrap();
        assert!(inherit_mod.contains("#![allow(dead_code)]"));

        // Some(true) enables it in facade_dir even when rust_allow_dead_code is false.
        let facade_explicit_true = root.join("facade_true");
        generate(&Config {
            naming: crate::naming::FL,
            api_dir,
            facade_dir: Some(facade_explicit_true.clone()),
            rust_allow_dead_code: false,
            facade_allow_dead_code: Some(true),
            ..Default::default()
        })
        .unwrap();
        let true_mod = std::fs::read_to_string(facade_explicit_true.join("mod.rs")).unwrap();
        assert!(true_mod.contains("#![allow(dead_code)]"));

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn manual_api_block_keeps_c_header_exports_and_sys_bindings() {
        let root =
            std::env::temp_dir().join(format!("api_gen_manual_api_e2e_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let api_dir = root.join("api");
        let rust_dir = root.join("sys");
        let facade_dir = root.join("facade");
        let c_dir = root.join("include");
        let export_dir = root.join("exports");
        std::fs::create_dir_all(&api_dir).unwrap();
        std::fs::write(
            api_dir.join("manual_only.def"),
            "#[manual]\n\
             api ManualOnly {\n\
                 ping() -> u32\n\
             }",
        )
        .unwrap();
        std::fs::write(
            api_dir.join("all_manual_slots.def"),
            "struct Opaque {}\n\
             api AllManualSlots {\n\
                 [manual]\n\
                 create() -> *Opaque\n\
                 [manual] [drop]\n\
                 destroy(h: *Opaque)\n\
             }",
        )
        .unwrap();

        generate(&Config {
            naming: crate::naming::FL,
            api_dir,
            rust_dir: Some(rust_dir.clone()),
            facade_dir: Some(facade_dir.clone()),
            c_include_root: Some(c_dir.clone()),
            export_dir: Some(export_dir.clone()),
            ..Default::default()
        })
        .unwrap();

        // Facades suppressed.
        assert!(!facade_dir.join("manual_only.rs").exists());
        assert!(!facade_dir.join("all_manual_slots.rs").exists());
        let facade_mod = std::fs::read_to_string(facade_dir.join("mod.rs")).unwrap();
        assert!(!facade_mod.contains("manual_only"));
        assert!(!facade_mod.contains("all_manual_slots"));

        // C headers, linker exports, and raw sys bindings unchanged.
        let c_manual = std::fs::read_to_string(c_dir.join("ui/manual_only.h")).unwrap();
        assert!(c_manual.contains("fl_manual_only_ping"));
        let c_all = std::fs::read_to_string(c_dir.join("ui/all_manual_slots.h")).unwrap();
        assert!(c_all.contains("fl_all_manual_slots_create"));
        assert!(c_all.contains("fl_all_manual_slots_destroy"));

        let exports = std::fs::read_to_string(export_dir.join("flowi.version")).unwrap();
        assert!(exports.contains("fl_manual_only_ping;"));
        assert!(exports.contains("fl_all_manual_slots_create;"));
        assert!(exports.contains("fl_all_manual_slots_destroy;"));

        let sys_manual = std::fs::read_to_string(rust_dir.join("manual_only.rs")).unwrap();
        assert!(sys_manual.contains("pub fn fl_manual_only_ping()"));
        let sys_all = std::fs::read_to_string(rust_dir.join("all_manual_slots.rs")).unwrap();
        assert!(sys_all.contains("pub fn fl_all_manual_slots_create()"));
        assert!(sys_all.contains("pub fn fl_all_manual_slots_destroy("));

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn manual_vtable_preserves_shared_borrowed_configs_for_host_adapter() {
        let root = std::env::temp_dir().join(format!(
            "api_gen_manual_vtable_shared_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&root);
        let api_dir = root.join("api");
        let facade_dir = root.join("facade");
        let host_dir = root.join("host");
        std::fs::create_dir_all(&api_dir).unwrap();
        std::fs::write(
            api_dir.join("widgets.def"),
            "struct Cfg { label: String }\n\
             #[manual]\n\
             #[vtable(\"flowi.widgets.v1\")]\n\
             api Widgets {\n\
                 show(cfg: Cfg)\n\
             }",
        )
        .unwrap();

        generate(&Config {
            naming: crate::naming::FL,
            api_dir,
            facade_dir: Some(facade_dir.clone()),
            vtable_host_dir: Some(host_dir.clone()),
            vtable_host_shared_path: Some("crate::service_api".to_owned()),
            ..Default::default()
        })
        .unwrap();

        let facade_mod = std::fs::read_to_string(facade_dir.join("mod.rs")).unwrap();
        assert!(
            facade_mod.contains("pub mod widgets;"),
            "facade mod.rs must keep module for shared borrowed configs:\n{facade_mod}"
        );
        let facade_rs = std::fs::read_to_string(facade_dir.join("widgets.rs")).unwrap();
        assert!(
            facade_rs.contains("pub struct Cfg<'a>")
                && facade_rs.contains("pub(crate) unsafe fn from_raw"),
            "shared borrowed config must remain emitted:\n{facade_rs}"
        );
        assert!(
            facade_rs.contains("#[allow(dead_code)]\n    #[inline]\n    pub(crate) fn to_raw("),
            "suppressed vtable shared config must keep to_raw for manual callers with targeted dead_code allow:\n{facade_rs}"
        );
        assert!(
            !facade_rs.contains("pub struct Widgets"),
            "#[manual] vtable wrapper itself must stay suppressed:\n{facade_rs}"
        );
        let host_rs = std::fs::read_to_string(host_dir.join("widgets.rs")).unwrap();
        assert!(
            host_rs.contains("pub use crate::service_api::widgets::{Cfg};"),
            "host adapter re-export must match emitted façade module:\n{host_rs}"
        );

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    #[should_panic(expected = "generates duplicate host method `ping`")]
    fn vtable_host_dir_rejects_duplicate_normalized_host_method_names_on_manual_vtable() {
        let root = std::env::temp_dir().join(format!(
            "api_gen_manual_vtable_dup_host_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&root);
        let api_dir = root.join("api");
        let host_dir = root.join("host");
        std::fs::create_dir_all(&api_dir).unwrap();
        std::fs::write(
            api_dir.join("svc.def"),
            "#[manual]\n#[vtable(\"svc.v1\")]\napi Svc { ping() ping_impl() }",
        )
        .unwrap();

        let _ = generate(&Config {
            naming: crate::naming::FL,
            api_dir,
            vtable_host_dir: Some(host_dir),
            ..Default::default()
        });
    }
}
