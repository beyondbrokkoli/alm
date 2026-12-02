//! The front leg of the pipeline: source → tokens → (desugared) AST →
//! require splice → shape walk.
//!
//! mirror's pipeline.rs @ 87aca4c holds the whole compiler flow in one
//! `compile`; alm grows stage by stage, so this file is that function's
//! front half plus the L3 stages (the Modules splice and the walk-only
//! Analyze) and the L7 lowerer; the L8 backend is one call past it,
//! `backend_stage`. Nothing is stubbed. No
//! `PipelineOpts` struct ever ports (audit P3): the surface rides
//! `&Surface`, the module root is a plain parameter.

use crate::analysis;
use crate::ast::Stmt;
use crate::diag::Diagnostic;
use crate::ir;
use crate::lexer;
use crate::parser::Parser;
use crate::require;
use crate::shape;
use crate::source::SourceFile;
use crate::surface::Surface;
use std::path::Path;

pub struct FrontOutput {
    pub ast: Vec<Stmt>,
    pub diagnostics: Vec<Diagnostic>,
}

impl FrontOutput {
    pub fn is_ok(&self) -> bool {
        self.diagnostics.is_empty()
    }
}

/// The refusal tier a compile stopped at. Names are mirror's exact
/// strings — the walk-pin pins assert the Analyze stage's name
/// verbatim, and the (future) parity lanes classify by it. (mirror
/// gates `Panicked`/`name` behind cfg(test) because its harness lives
/// in the binary crate; alm's legs are integration tests, so the
/// variant is plain — the compiler itself never mints it.)
#[derive(Debug)]
pub enum Stage {
    Panicked,
    Front,
    Modules,
    Ffi,
    Analyze,
    Lower,
    Backend,
}

impl Stage {
    pub fn name(&self) -> &'static str {
        match self {
            Stage::Panicked => "panicked",
            Stage::Front => "front (lexer/parser)",
            Stage::Modules => "require splice (module amalgamation)",
            Stage::Ffi => "ffi gate (ffi.load is --exe-only)",
            Stage::Analyze => "shape analyzer + checker (one walk)",
            Stage::Lower => "lowerer",
            Stage::Backend => "backend",
        }
    }
}

/// [ffi] The acyclicity law, as link-time accounting: a .so may use
/// the callee seam (cdef/new/sizeof — the M4 relaxation), but it may
/// never itself load a shared object. Loading stays --exe-only; the
/// verbs are the checker's resolved table, so the gate names the
/// actual load, not any ffi mention. (mirror's exact wording.)
const FFI_LOAD_EXE_ONLY: &str = "alm compiler error: ffi.load is --exe-only — a shared object \
                                 may not load shared objects (the callee seam: a .so exposes \
                                 alm_arg_kind/alm_exec, it never loads)";

/// Lex + parse + desugar.
///
/// The truncation law, mirror's exactly: a lexer refusal mints its
/// diagnostic and the parser still runs over the truncated stream, so
/// a refusal mid-expression yields the refusal plus a follow-on parse
/// diagnostic (`line N: … Lexer error: …` then `line M: Syntax Error:
/// Expected expression`). The first parse error stops (mirror
/// `parse_program`); a diagnostic-free parse is the L3 handoff shape.
pub fn front(src: &SourceFile, surface: &Surface) -> FrontOutput {
    let out = lexer::lex(src);
    let mut diagnostics = Vec::new();
    if let Some(err) = &out.error {
        diagnostics.push(Diagnostic::syntax(err.text.clone()).with_site(Some(err.line)));
    }
    let tokens = out
        .tokens
        .into_iter()
        .map(|(t, span)| (t, span.start))
        .collect();
    let mut parser = Parser::new(tokens, src, surface);
    let ast = parser.parse_program();
    diagnostics.extend(parser.diagnostics);
    FrontOutput { ast, diagnostics }
}

/// The L3 handoff: the spliced AST and the walk's facts travel
/// together — the dump renders both, and the L7 lowerer will take
/// `(&ShapeFacts, &Surface, &[Stmt])` from here.
pub struct Analyzed {
    pub ast: Vec<Stmt>,
    pub facts: shape::ShapeFacts,
}

/// Front → require splice → shape walk + checker (L4's pipeline
/// extent) → the ffi gate. The walk runs with the recording gate the
/// `walk_pins` lever arms; surface laws ride `&Surface` (the P5 cure
/// — the facts carry no surface field), `module_root` anchors the
/// require splice as plain pipeline configuration, and `standalone`
/// is the link-mode flag the gate reads (`--exe`/`--lib` in main —
/// the linking itself is L9's).
pub fn analyze_stage(
    src: &SourceFile,
    surface: &Surface,
    module_root: Option<&Path>,
    walk_pins: bool,
    standalone: bool,
) -> Result<Analyzed, (Stage, Vec<Diagnostic>)> {
    let front = front(src, surface);
    if !front.is_ok() {
        return Err((Stage::Front, front.diagnostics));
    }
    // (mirror decision 8, kept: the splice runs ahead of the ffi gate
    // — inlining is compile-time and pure, and the amalgamated unit
    // carries ffi only if the source does.)
    let ast = require::expand(front.ast, surface, module_root).map_err(|d| (Stage::Modules, d))?;
    let ctx = analysis::build_context(&ast);
    let facts = shape::analyze(&ctx, walk_pins, surface);
    if !facts.diagnostics.is_empty() {
        return Err((Stage::Analyze, facts.diagnostics));
    }
    // The acyclicity law, as link-time accounting: a .so may use the
    // callee seam (cdef/new/sizeof — the M4 relaxation), but it may
    // never itself load a shared object.
    if !standalone
        && facts
            .ffi_verbs
            .values()
            .any(|verb| matches!(verb, crate::shape::FfiVerb::Load))
    {
        return Err((Stage::Ffi, vec![Diagnostic::bare(FFI_LOAD_EXE_ONLY)]));
    }
    Ok(Analyzed { ast, facts })
}

/// [lower] The lowerer: the checked facts and the spliced AST become
/// the IR program. Mirror's tail, verbatim in order: `IrLowerer::new`
/// → `lower_program` → the diagnostics check → `source_file` →
/// `EntryKind::Exe { args: references_arg(&ast) }` under
/// `standalone`. `source_file` is the canonical path the CLI resolved
/// (mirror `main.rs:411`) — the `!DIFile` directory is the one place a
/// relative path would change emitted bytes.
pub fn lower_stage(
    analyzed: &Analyzed,
    surface: &Surface,
    source_file: &Path,
    standalone: bool,
) -> Result<ir::IrProgram, (Stage, Vec<Diagnostic>)> {
    let mut ir_lowerer = crate::lowerer::IrLowerer::new(&analyzed.facts, surface);
    let mut ir_program = ir_lowerer.lower_program(&analyzed.ast);
    if !ir_lowerer.diagnostics.is_empty() {
        return Err((Stage::Lower, ir_lowerer.diagnostics));
    }

    ir_program.source_file = source_file.to_path_buf();
    if standalone {
        ir_program.entry = ir::EntryKind::Exe {
            args: references_arg(&analyzed.ast),
        };
    }

    Ok(ir_program)
}

/// The whole compile, front through the backend: the LLVM IR text a
/// build would link. The walk runs with the recording gate armed
/// (`walk_pins: true`), and `source_file` is canonicalized at this
/// boundary (mirror `main.rs:411`) — the `!DIFile` directory is the
/// one place a relative path would change emitted bytes. Refusals at
/// any stage carry the stage's diagnostics whole.
pub fn compile_to_llvm(
    src: &SourceFile,
    surface: &Surface,
    module_root: Option<&Path>,
    source_file: &Path,
    standalone: bool,
) -> Result<String, Vec<Diagnostic>> {
    let source_file =
        std::fs::canonicalize(source_file).unwrap_or_else(|_| source_file.to_path_buf());
    let analyzed =
        analyze_stage(src, surface, module_root, true, standalone).map_err(|(_, diags)| diags)?;
    let program =
        lower_stage(&analyzed, surface, &source_file, standalone).map_err(|(_, diags)| diags)?;
    backend_stage(&program).map_err(|(_, diags)| diags)
}

/// [abi] The backend — mirror `pipeline.rs:164`, the call that crosses
/// the cut: the IR program becomes LLVM IR text. The emitter's only
/// refusals are mirror's three (`Diagnostic::ty`, `M:backend.rs:796–806`),
/// and they stop here, at `Stage::Backend`.
pub fn backend_stage(program: &ir::IrProgram) -> Result<String, (Stage, Vec<Diagnostic>)> {
    crate::backend::generate_llvm_ir(program).map_err(|d| (Stage::Backend, d))
}

fn references_arg(stmts: &[Stmt]) -> bool {
    use crate::ast::NodeId;
    use crate::visit::{Visitor, walk_stmts};
    use std::convert::Infallible;

    struct ArgRef(bool);
    impl Visitor for ArgRef {
        type Break = Infallible;
        fn visit_identifier(&mut self, name: &str, _id: NodeId) -> Result<(), Self::Break> {
            self.0 |= name == "arg";
            Ok(())
        }
    }
    let mut v = ArgRef(false);
    let _ = walk_stmts(&mut v, stmts);
    v.0
}

#[cfg(test)]
mod tests {
    use super::front;
    use crate::source::SourceFile;
    use crate::surface::Surface;

    #[test]
    fn a_lexer_refusal_still_parses_the_truncated_stream() {
        // The truncation law on mirror's nul_string specimen: the NUL
        // refusal fires AND the parser adds its follow-on diagnostic on
        // the truncated stream. Two diagnostics, in that order.
        let src = SourceFile::new("nul.lua", "local s = \"before\0after\"\nprint(s)\n");
        let out = front(&src, &Surface::default());
        assert_eq!(out.diagnostics.len(), 2, "{:?}", out.diagnostics);
        assert!(
            out.diagnostics[0]
                .render()
                .starts_with("line 1: Syntax Error: Lexer error: embedded NUL byte"),
            "{:?}",
            out.diagnostics[0].render()
        );
        assert_eq!(
            out.diagnostics[1].render(),
            "line 1: Syntax Error: Expected expression"
        );
    }

    #[test]
    fn a_clean_parse_is_diagnostic_free() {
        let src = SourceFile::new(
            "ok.lua",
            "local t = {1, 2}\nfor i = 0, 1 do\n    t[i] = i\nend\n",
        );
        let out = front(&src, &Surface::default());
        assert!(out.is_ok(), "{:?}", out.diagnostics);
        assert_eq!(out.ast.len(), 2);
    }
}
