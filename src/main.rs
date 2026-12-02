use alm::cli::{self, DumpKind, Invocation, Mode, Parsed};
use alm::diag::Diagnostic;
use alm::dump::{render_ast, render_shape};
use alm::ir::IrProgram;
use alm::lexer::{self, LexOutput};
use alm::pipeline::{Stage, analyze_stage, backend_stage, front, lower_stage};
use alm::source::SourceFile;
use std::path::Path;
use std::path::PathBuf;
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}

fn run(args: &[String]) -> Result<(), String> {
    let inv = match cli::parse(args)? {
        Parsed::Help => {
            println!("{}", cli::HELP);
            return Ok(());
        }
        Parsed::Run(inv) => inv,
    };
    let src = read_source(&inv.source)?;
    // mirror `main.rs:411`: the canonical path at the CLI boundary, the
    // raw argument as its fallback. The `!DIFile` directory is the one
    // place a relative path would change emitted bytes.
    let source_file =
        std::fs::canonicalize(&inv.source).unwrap_or_else(|_| PathBuf::from(&inv.source));
    let stdout = std::io::stdout();

    match inv.mode {
        // A clean check is silent: nothing is written, and the
        // compile-success print belongs to a build.
        Mode::Check => match compile(&src, &inv, &source_file) {
            Ok(_) => Ok(()),
            Err(diags) => fail_build(&diags),
        },
        Mode::Dump(DumpKind::Tokens) => {
            let out = lexer::lex(&src);
            if let Some(err) = out.error {
                // Front-end rendering parity: exactly what mirror prints
                // for a refused match, down to the diagnostic wording.
                return Err(Diagnostic::syntax(err.text)
                    .with_site(Some(err.line))
                    .render());
            }
            dump_tokens(&out, &mut stdout.lock())
                .map_err(|e| format!("alm compiler error: failed to write token dump: {e}"))
        }
        Mode::Dump(DumpKind::Ast) => {
            // --dump-ast: parse failures render exactly like the
            // compiler's (all diagnostics, mirror's fail_build shape).
            let out = front(&src, &inv.surface);
            if !out.is_ok() {
                fail_build(&out.diagnostics);
            }
            let text = render_ast(&out.ast);
            write_all(&text, &mut stdout.lock())
                .map_err(|e| format!("alm compiler error: failed to write AST dump: {e}"))
        }
        Mode::Dump(DumpKind::Shape) => {
            // --dump-shape: refusals at any of the stages render
            // exactly like the compiler's.
            let out = match analyze_stage(
                &src,
                &inv.surface,
                inv.module_root.as_deref(),
                true,
                inv.standalone,
            ) {
                Ok(out) => out,
                Err((_, diags)) => fail_build(&diags),
            };
            let text = render_shape(&out.facts, &out.ast);
            write_all(&text, &mut stdout.lock())
                .map_err(|e| format!("alm compiler error: failed to write shape dump: {e}"))
        }
        // --dump-ir and --dump-llvm: the same refusal rendering at
        // every stage; a clean compile lowers (and emits) and prints.
        // The pipeline's own calls, not a second copy of them.
        Mode::Dump(DumpKind::Ir) => {
            let text = match lowered(&src, &inv, &source_file) {
                Ok(program) => program.render(),
                Err((_, diags)) => fail_build(&diags),
            };
            write_all(&text, &mut stdout.lock())
                .map_err(|e| format!("alm compiler error: failed to write IR dump: {e}"))
        }
        Mode::Dump(DumpKind::Llvm) => {
            let text = match compile(&src, &inv, &source_file) {
                Ok(text) => text,
                Err(diags) => fail_build(&diags),
            };
            write_all(&text, &mut stdout.lock())
                .map_err(|e| format!("alm compiler error: failed to write LLVM IR: {e}"))
        }
    }
}

/// The compile through the lowerer: mirror's `post_front` up to the
/// program. The walk runs with the recording gate armed (`--dump-*`
/// always have).
fn lowered(
    src: &SourceFile,
    inv: &Invocation,
    source_file: &Path,
) -> Result<IrProgram, (Stage, Vec<Diagnostic>)> {
    let analyzed = analyze_stage(
        src,
        &inv.surface,
        inv.module_root.as_deref(),
        true,
        inv.standalone,
    )?;
    lower_stage(&analyzed, &inv.surface, source_file, inv.standalone)
}

/// The whole compile through the backend: the LLVM IR text a build
/// would link. A refusal anywhere names its stage and carries its
/// diagnostics.
fn compile(
    src: &SourceFile,
    inv: &Invocation,
    source_file: &Path,
) -> Result<String, Vec<Diagnostic>> {
    lowered(src, inv, source_file)
        .and_then(|program| backend_stage(&program))
        .map_err(|(_, diags)| diags)
}

/// mirror's `fail_build` (main.rs @ 87aca4c): every diagnostic rendered
/// to stderr, then exit 1. The trace poke it also performs lands with
/// the trace layer, not the front end.
fn fail_build(diags: &[Diagnostic]) -> ! {
    for d in diags {
        eprintln!("{}", d.render());
    }
    std::process::exit(1);
}

// Read-failure wording matches mirror's main so a missing file looks
// identical in both compilers.
fn read_source(path: &str) -> Result<SourceFile, String> {
    SourceFile::read(path).map_err(|e| {
        let cwd = std::env::current_dir()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|_| "unknown".to_string());
        format!(
            "alm compiler error: Failed to read source file '{}'\n  Current directory: {cwd}\n  System error: {}",
            e.path, e.source
        )
    })
}

fn write_all(text: &str, w: &mut impl std::io::Write) -> std::io::Result<()> {
    w.write_all(text.as_bytes())
}

fn dump_tokens(out: &LexOutput<'_>, w: &mut impl std::io::Write) -> std::io::Result<()> {
    for (token, span) in &out.tokens {
        writeln!(w, "{token:?} {}..{}", span.start, span.end)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    fn dump(text: &str) -> String {
        let src = SourceFile::new("t.lua", text);
        let out = lexer::lex(&src);
        let mut buf = Vec::new();
        dump_tokens(&out, &mut buf).unwrap();
        String::from_utf8(buf).unwrap()
    }

    /// The alm binary sits beside the test binary's deps directory in
    /// the standard layout; `cargo test` builds it fresh.
    fn alm_binary() -> PathBuf {
        std::env::current_exe()
            .unwrap()
            .parent()
            .and_then(|p| p.parent())
            .map(|p| p.join("alm"))
            .expect("the debug layout")
    }

    /// A scratch directory holding one source file, `t.lua`.
    fn scratch(name: &str, text: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("t.lua"), text).unwrap();
        dir
    }

    fn entries(dir: &Path) -> Vec<String> {
        let mut v: Vec<String> = std::fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        v.sort();
        v
    }

    #[test]
    fn dump_format_is_one_token_per_line_with_byte_spans() {
        assert_eq!(dump("local x"), "Local 0..5\nIdentifier(\"x\") 6..7\n");
    }

    #[test]
    fn dump_includes_string_payloads_verbatim() {
        assert_eq!(dump(r#""a b""#), "String(\"\\\"a b\\\"\") 0..5\n");
    }

    #[test]
    fn help_arg_succeeds() {
        assert!(run(&["--help".to_string()]).is_ok());
    }

    #[test]
    fn no_source_file_is_a_usage_error() {
        let err = run(&[]).unwrap_err();
        assert!(err.starts_with("alm compiler error: Usage:"), "{err}");
    }

    #[test]
    fn unknown_flag_refusal_is_mirror_wording() {
        let err = run(&["--nope".to_string(), "x.lua".to_string()]).unwrap_err();
        assert_eq!(
            err,
            "alm compiler error: Unknown flag '--nope'. Flags must come before the source file."
        );
    }

    #[test]
    fn surface_flag_refusal_is_mirror_wording() {
        let err = run(&["--index-base=7".to_string(), "x.lua".to_string()]).unwrap_err();
        assert_eq!(
            err,
            "alm compiler error: --index-base must be 0 or 1, got '7' \
             (the machinery is base-parametric; the surface is a toggle)"
        );
    }

    #[test]
    fn missing_file_matches_mirror_read_failure_wording() {
        let err = run(&["--dump-tokens".to_string(), "no/such/file.lua".to_string()]).unwrap_err();
        assert!(
            err.starts_with("alm compiler error: Failed to read source file 'no/such/file.lua'\n  Current directory: "),
            "{err}"
        );
        assert!(err.contains("\n  System error: "), "{err}");
    }

    #[test]
    fn lex_refusal_renders_as_the_front_end_would() {
        let src_file = std::env::temp_dir().join("alm_l1_refusal_smoke.lua");
        std::fs::write(&src_file, "local t = 1\nlocal x = `oops\n").unwrap();
        let err = run(&["--dump-tokens".to_string(), src_file.display().to_string()]).unwrap_err();
        assert_eq!(err, "line 2: Syntax Error: Lexer error");
        let _ = std::fs::remove_file(&src_file);
    }

    #[test]
    fn both_dump_modes_at_once_is_a_usage_error() {
        let err = run(&[
            "--dump-tokens".to_string(),
            "--dump-ast".to_string(),
            "x.lua".to_string(),
        ])
        .unwrap_err();
        assert_eq!(
            err,
            "alm compiler error: pick one of --dump-tokens, --dump-ast, --dump-shape, \
             --dump-ir or --dump-llvm"
        );
    }

    #[test]
    fn dump_ir_prints_the_program_header_and_blocks() {
        let dir = scratch("alm_l7_dump_ir_smoke", "local t = {1}\nprint(t[0])\n");
        let out = Command::new(alm_binary())
            .arg("--dump-ir")
            .arg(dir.join("t.lua"))
            .output()
            .expect("the alm binary runs");
        assert!(out.status.success(), "{:?}", out.stderr);
        let text = String::from_utf8(out.stdout).unwrap();
        // The full text is the goldens' business; the smoke test pins
        // the header's shape and the dump's two-space instruction form.
        assert!(text.starts_with("program: entry lib\n"), "{text}");
        assert!(text.contains("\n  %v"), "{text}");
        assert!(
            text.contains("table-new elem Int esize 8 flags 0x00"),
            "{text}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// 8.1: `--dump-llvm` prints the module — the design note's section
    /// order, the anchor, the debug metadata — names the canonical
    /// directory (mirror `main.rs:411`), and writes nothing.
    #[test]
    fn dump_llvm_emits_the_module_and_writes_nothing() {
        let dir = scratch("alm_l8_dump_llvm_smoke", "local t = {1}\nprint(t[0])\n");
        // A relative argument, the way a user types it.
        let out = Command::new(alm_binary())
            .arg("--dump-llvm")
            .arg("t.lua")
            .current_dir(&dir)
            .output()
            .expect("the alm binary runs");
        assert!(out.status.success(), "{:?}", out.stderr);
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(
            text.starts_with("declare ptr @alm_tbl_new(i64, i8)\n"),
            "{text}"
        );
        assert!(
            text.contains("@.alm_rt_anchor = internal constant [5 x i64] [\n"),
            "{text}"
        );
        assert!(
            text.contains("\ndefine ptr @alm_exec(ptr %args) !dbg !5 {\nentry:\n"),
            "{text}"
        );
        assert!(
            text.contains("\n!llvm.module.flags = !{!12, !13, !14}\n"),
            "{text}"
        );
        let canonical = std::fs::canonicalize(&dir).unwrap();
        assert!(
            text.contains(&format!(
                "!3 = !DIFile(filename: \"t.lua\", directory: \"{}\")\n",
                canonical.display()
            )),
            "{text}"
        );
        assert_eq!(entries(&dir), ["t.lua"]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A bare invocation is a pure check: the whole compile, front
    /// through emission, silent on success, and nothing written.
    #[test]
    fn a_clean_check_is_silent_and_writes_nothing() {
        let dir = scratch("alm_l8_check_smoke", "local t = {1}\nprint(t[0])\n");
        let out = Command::new(alm_binary())
            .arg("t.lua")
            .current_dir(&dir)
            .output()
            .expect("the alm binary runs");
        assert!(out.status.success(), "{:?}", out.stderr);
        assert!(out.stdout.is_empty(), "{:?}", out.stdout);
        assert!(out.stderr.is_empty(), "{:?}", out.stderr);
        assert_eq!(entries(&dir), ["t.lua"]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn empty_module_root_refusal_is_mirror_wording() {
        let err = run(&["--module-root=".to_string(), "x.lua".to_string()]).unwrap_err();
        assert_eq!(
            err,
            "alm compiler error: --module-root requires a directory path \
             (require(\"a.b\") resolves to DIR/a/b.lua — the flag anchors the tree)"
        );
    }
}
