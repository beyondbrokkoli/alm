//! The `alm` binary: a thin dispatcher over the compiler library's
//! facade — `alm::cli::parse` resolves the invocation, `Mode::Check`
//! compiles silently, `Mode::Dump` prints through `alm::dump::run_dump`,
//! and `Mode::Build` compiles, writes the `.ll` sibling, links through
//! this crate's `link` (mirror's exact clang args) and, for shared
//! libraries, drives the boundary through `host`.

mod host;
mod link;

use alm::cli::{self, Invocation, Mode, Parsed};
use alm::pipeline;
use alm::source::SourceFile;
use std::path::{Path, PathBuf};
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
    let src = SourceFile::read(&inv.source).map_err(|e| e.render())?;
    // mirror `main.rs:411`: the canonical path at the CLI boundary, the
    // raw argument as its fallback. The `!DIFile` directory is the one
    // place a relative path would change emitted bytes.
    let source_file =
        std::fs::canonicalize(&inv.source).unwrap_or_else(|_| PathBuf::from(&inv.source));
    match inv.mode {
        // A clean check is silent: nothing is written, and the
        // compile-success print belongs to a build.
        Mode::Check => match compile(&src, &inv, &source_file) {
            Ok(_) => Ok(()),
            Err(diags) => Err(render_diags(&diags)),
        },
        // A dump prints to stdout and writes nothing; refusals render
        // exactly like the compiler's.
        Mode::Dump(kind) => {
            let text = alm::dump::run_dump(
                kind,
                &src,
                &inv.surface,
                inv.module_root.as_deref(),
                &source_file,
                inv.standalone,
            )
            .map_err(|diags| render_diags(&diags))?;
            print!("{text}");
            Ok(())
        }
        Mode::Build => build(&inv, &src, &source_file),
    }
}

fn compile(
    src: &SourceFile,
    inv: &Invocation,
    source_file: &Path,
) -> Result<String, Vec<alm::diag::Diagnostic>> {
    pipeline::compile_to_llvm(
        src,
        &inv.surface,
        inv.module_root.as_deref(),
        source_file,
        inv.standalone,
    )
}

fn build(inv: &Invocation, src: &SourceFile, source_file: &Path) -> Result<(), String> {
    let llvm_ir = compile(src, inv, source_file).map_err(|diags| render_diags(&diags))?;
    let standalone = inv.standalone;
    let output_file = inv.output.clone().unwrap_or_else(|| {
        PathBuf::from(if standalone {
            "alm_out"
        } else {
            "libalm_out.so"
        })
    });
    let output = output_file.display().to_string();

    let out_dir = output_file
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| p.to_string_lossy().to_string())
        .unwrap_or_else(|| ".".to_string());
    std::fs::create_dir_all(&out_dir).map_err(|e| format!("alm driver error: {e}"))?;
    let stem = output_file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("alm_out");
    let ll_name = format!("{out_dir}/{stem}.ll");
    let _ = std::fs::remove_file(&ll_name);
    std::fs::remove_file(&output_file).ok();
    std::fs::write(&ll_name, llvm_ir).map_err(|e| format!("alm driver error: {e}"))?;

    link::link(&ll_name, &output, inv.debug, inv.verbose, standalone)?;

    let link_kind = if standalone {
        "executable"
    } else {
        "Shared library"
    };
    println!("Success! {link_kind} written to {output}");

    if standalone {
        return Ok(());
    }
    let words: Vec<String> = inv.words.clone();
    if let Err(e) = unsafe { host::run_boundary(&words, &output) } {
        return Err(format!("alm host error: {e}"));
    }
    Ok(())
}

/// Mirror's `fail_build` rendering: every diagnostic on its own stderr
/// line. One joined string so the driver's single `eprintln!` emits
/// the exact same bytes.
fn render_diags(diags: &[alm::diag::Diagnostic]) -> String {
    diags
        .iter()
        .map(|d| d.render())
        .collect::<Vec<_>>()
        .join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    fn run(args: &[&str]) -> Result<(), String> {
        let owned: Vec<String> = args.iter().map(|s| s.to_string()).collect();
        super::run(&owned)
    }

    /// The alm binary sits beside the test binary's deps directory in
    /// the standard workspace layout; `cargo test` builds it fresh.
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
    fn help_arg_succeeds() {
        assert!(run(&["--help"]).is_ok());
    }

    #[test]
    fn no_source_file_is_a_usage_error() {
        let err = run(&[]).unwrap_err();
        assert!(err.starts_with("alm compiler error: Usage:"), "{err}");
    }

    #[test]
    fn unknown_flag_refusal_is_mirror_wording() {
        let err = run(&["--nope", "x.lua"]).unwrap_err();
        assert_eq!(
            err,
            "alm compiler error: Unknown flag '--nope'. Flags must come before the source file."
        );
    }

    #[test]
    fn surface_flag_refusal_is_mirror_wording() {
        let err = run(&["--index-base=7", "x.lua"]).unwrap_err();
        assert_eq!(
            err,
            "alm compiler error: --index-base must be 0 or 1, got '7' \
             (the machinery is base-parametric; the surface is a toggle)"
        );
    }

    #[test]
    fn missing_file_matches_mirror_read_failure_wording() {
        let err = run(&["--dump-tokens", "no/such/file.lua"]).unwrap_err();
        assert!(
            err.starts_with(
                "alm compiler error: Failed to read source file 'no/such/file.lua'\n  Current directory: "
            ),
            "{err}"
        );
        assert!(err.contains("\n  System error: "), "{err}");
    }

    #[test]
    fn lex_refusal_renders_as_the_front_end_would() {
        let src_file = std::env::temp_dir().join("alm_l1_refusal_smoke.lua");
        std::fs::write(&src_file, "local t = 1\nlocal x = `oops\n").unwrap();
        let err = run(&["--dump-tokens", src_file.display().to_string().as_str()]).unwrap_err();
        assert_eq!(err, "line 2: Syntax Error: Lexer error");
        let _ = std::fs::remove_file(&src_file);
    }

    #[test]
    fn both_dump_modes_at_once_is_a_usage_error() {
        let err = run(&["--dump-tokens", "--dump-ast", "x.lua"]).unwrap_err();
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
    /// directory, and writes nothing.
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
        let err = run(&["--module-root=", "x.lua"]).unwrap_err();
        assert_eq!(
            err,
            "alm compiler error: --module-root requires a directory path \
             (require(\"a.b\") resolves to DIR/a/b.lua — the flag anchors the tree)"
        );
    }

    // ---- the link smokes: the build mode's two lanes ----

    /// `--lib` (default) with `-o`: the artifact is an ELF shared
    /// object (ET_DYN), the `.ll` sibling lands beside it, and the
    /// Success banner names it.
    #[test]
    fn lib_build_writes_an_et_dyn_shared_library() {
        let dir = scratch("alm_l9_lib_link_smoke", "local t = {1}\nprint(t[0])\n");
        let out_path = dir.join("libalm_out.so");
        let out = Command::new(alm_binary())
            .arg("-o")
            .arg(&out_path)
            .arg("t.lua")
            .current_dir(&dir)
            .output()
            .expect("the alm binary runs");
        assert!(out.status.success(), "{:?}", out.stderr);
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(
            text.starts_with("Success! Shared library written to "),
            "{text}"
        );
        let elf = std::fs::read(&out_path).unwrap();
        assert_eq!(&elf[..4], b"\x7fELF", "an ELF artifact");
        // e_type at offset 16: 3 = ET_DYN (a shared object or PIE — the
        // -shared link is ET_DYN).
        assert_eq!(&elf[16..18], &[3, 0], "ET_DYN");
        let ll = std::fs::read_to_string(dir.join("libalm_out.ll")).unwrap();
        assert!(ll.starts_with("declare"), "the .ll sibling exists");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// `--exe` with `-o`: the artifact is an ET_EXEC standalone whose
    /// run prints the script's stdout.
    #[test]
    fn exe_build_runs_and_prints() {
        let dir = scratch("alm_l9_exe_link_smoke", "print(\"hi\")\n");
        let out_path = dir.join("alm_out");
        let out = Command::new(alm_binary())
            .arg("--exe")
            .arg("-o")
            .arg(&out_path)
            .arg("t.lua")
            .current_dir(&dir)
            .output()
            .expect("the alm binary runs");
        assert!(out.status.success(), "{:?}", out.stderr);
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(
            text.starts_with("Success! executable written to "),
            "{text}"
        );
        let run = Command::new(&out_path).output().expect("the exe runs");
        assert!(run.status.success(), "{:?}", run.stderr);
        assert_eq!(String::from_utf8_lossy(&run.stdout), "hi\n");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// `--debug` rides the same build law at -O0: it links clean.
    #[test]
    fn debug_build_links() {
        let dir = scratch("alm_l9_debug_link_smoke", "local t = {1}\nprint(t[0])\n");
        let out = Command::new(alm_binary())
            .arg("--debug")
            .arg("-o")
            .arg(dir.join("libalm_out.so"))
            .arg("t.lua")
            .current_dir(&dir)
            .output()
            .expect("the alm binary runs");
        assert!(out.status.success(), "{:?}", out.stderr);
        assert!(dir.join("libalm_out.so").exists(), "the artifact exists");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A failed link is a clean error: clang's own stderr rides
    /// through, the driver names the stage, exit 1 — never a panic.
    #[test]
    fn failed_link_exits_one_without_panicking() {
        let dir = scratch("alm_l9_failed_link_smoke", "local t = {1}\nprint(t[0])\n");
        let out = Command::new(alm_binary())
            .arg("-o")
            .arg(dir.join("libalm_out.so"))
            .arg("t.lua")
            .current_dir(&dir)
            .env("ALM_RUNTIME_DIR", "/nonexistent-alm-runtime-dir")
            .output()
            .expect("the alm binary runs");
        assert_eq!(out.status.code(), Some(1), "{:?}", out.status);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains("Clang failed to assemble and link"), "{err}");
        assert!(!err.contains("panicked at"), "no ICE: {err}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
