//! The command line — the one place that reads `argv` (`L8_DESIGN.md`
//! §4): a pure parse into one `Invocation`, the refusal wordings, and
//! the help text. The pipeline never sees a flag: it sees a `Surface`, a
//! module root, a link mode and a stage.
//!
//! Mirror parses inline (`main.rs:259–395` @ 87aca4c); its refusal
//! wordings for the shared flags are verbatim here. The dump modes are
//! alm's own: a dump prints to stdout and writes nothing.

use crate::surface::{Flag, Surface};
use std::path::PathBuf;

pub const HELP: &str = "\
Usage: alm [--compat=alm|lua5.4|luajit] [--len=reserve|run] [--index-base=0|1] [--for-limit=exclusive|inclusive] [--module-root=DIR] [--exe|--lib] [-o <path>] [mode] <file.lua> [args...]

Modes:
  (none)          check the whole compile: the front end, the require
                  splice, the shape walk + checker, the ffi gate, the
                  lowerer and the backend. Nothing is written. Failures
                  render the diagnostics on stderr, exit 1; a clean
                  compile exits 0 silently.
  --dump-tokens   lex only; one token per line as `<kind> <start>..<end>`
                  (byte spans).
  --dump-ast      parse and print the post-desugar AST, one node per
                  line: statement `@line` attribution, constructor
                  slots with positional/explicit provenance, and the
                  desugar latches (`for$limit`, tuple temps).
  --dump-shape    walk and print the shape facts: one site per line with
                  its element type and layout verdict, plus the
                  ownership, ghost, fn-face, and checker fact families.
  --dump-ir       lower and print the IR program: one instruction per
                  line as `<family> <operands>`, registers raw as `%vN`
                  and blocks as `bN`. The dump prints what an
                  instruction does — never the Rust variant that
                  carried it — and no source line or node id rides a
                  dump line.
  --dump-llvm     lower and emit the LLVM IR: the module the backend
                  writes — declares, `@alm_exec`, the metadata — to
                  stdout, byte for byte the text a build would link.

Flags must come before the source file; they resolve once into the
surface and are read at named seams only. --module-root anchors the
module tree for dotted requires (require(\"a.b\") resolves to
DIR/a/b.lua) — pipeline configuration, not a surface law. --exe links
a standalone executable and --lib a shared library (the default; the
linking arrives with `-o`, the build trigger — the ffi gate reads the
mode now: ffi.load is --exe-only). A dump prints to stdout and writes
nothing.";

/// The dump modes, in the order the help and the conflict message
/// name them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DumpKind {
    Tokens,
    Ast,
    Shape,
    Ir,
    Llvm,
}

impl DumpKind {
    pub const ALL: [DumpKind; 5] = [
        DumpKind::Tokens,
        DumpKind::Ast,
        DumpKind::Shape,
        DumpKind::Ir,
        DumpKind::Llvm,
    ];

    /// The flag word.
    pub fn flag(self) -> &'static str {
        match self {
            DumpKind::Tokens => "--dump-tokens",
            DumpKind::Ast => "--dump-ast",
            DumpKind::Shape => "--dump-shape",
            DumpKind::Ir => "--dump-ir",
            DumpKind::Llvm => "--dump-llvm",
        }
    }

    pub fn of(word: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|kind| word == kind.flag())
    }
}

/// What one invocation asks for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// The whole compile, front through emission; nothing is written.
    Check,
    /// One dump, printed to stdout; nothing is written.
    Dump(DumpKind),
    /// The whole compile, then the clang link: the build trigger.
    /// `-o`/`--output` names the artifact (defaults apply otherwise).
    Build,
}

/// One parsed invocation.
#[derive(Debug)]
pub struct Invocation {
    pub surface: Surface,
    pub mode: Mode,
    pub module_root: Option<PathBuf>,
    /// The link mode: `--exe` arms it, `--lib` clears it.
    pub standalone: bool,
    pub source: String,
    /// The words after the source file — the boundary's.
    pub words: Vec<String>,
    /// `--debug`: -O0, frame pointers, no inlining — dev-loop tracing.
    pub debug: bool,
    /// `--verbose`: clang's stdout/stderr pass through to the console.
    pub verbose: bool,
    /// `-o`/`--output`: the build's artifact path. `None` keeps the
    /// defaults (`libalm_out.so`, `alm_out` for `--exe`).
    pub output: Option<PathBuf>,
}

/// What `argv` asked for: the help, or an invocation.
#[derive(Debug)]
pub enum Parsed {
    Help,
    Run(Invocation),
}

/// Parse `argv` (without the program name). Flags come before the
/// source file; everything after it is a boundary word.
pub fn parse(args: &[String]) -> Result<Parsed, String> {
    let mut surface = Surface::default();
    let mut preset_state = crate::presets::PresetState::default();
    let mut dump: Option<DumpKind> = None;
    let mut module_root: Option<PathBuf> = None;
    // [ffi] The link mode, parsed like --module-root (pipeline
    // configuration): the ffi gate reads it now, the link reads it
    // after. mirror's law — last flag wins, no refusal for repeats.
    let mut standalone = false;
    // The driver's flags: link mode is the build trigger.
    let mut debug = false;
    let mut verbose = false;
    let mut output: Option<PathBuf> = None;
    let mut source: Option<&str> = None;
    let mut words: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if source.is_some() {
            // Boundary words after the source file belong to the
            // boundary host; unused until a build asks for them.
            words.push(arg.to_string());
            i += 1;
            continue;
        }
        if arg == "--help" || arg == "-h" {
            return Ok(Parsed::Help);
        }
        if let Some(kind) = DumpKind::of(arg) {
            if dump.is_some() {
                return Err(format!("alm compiler error: pick one of {}", listed_or()));
            }
            dump = Some(kind);
            i += 1;
            continue;
        }
        if arg == "--exe" {
            standalone = true;
            i += 1;
            continue;
        }
        if arg == "--lib" {
            standalone = false;
            i += 1;
            continue;
        }
        if arg == "--debug" {
            debug = true;
            i += 1;
            continue;
        }
        if arg == "--verbose" {
            verbose = true;
            i += 1;
            continue;
        }
        if arg == "-o" || arg == "--output" {
            // mirror's refusal wordings, verbatim: a missing value and
            // a directory-shaped path both refuse before anything runs.
            let Some(p) = args.get(i + 1) else {
                return Err("alm compiler error: --output requires a file path argument".into());
            };
            if std::path::Path::new(p.as_str()).is_dir() {
                return Err(format!(
                    "alm compiler error: --output must be a file path, not a directory: {p}"
                ));
            }
            output = Some(p.into());
            i += 2;
            continue;
        }
        if let Some(raw) = arg.strip_prefix("--output=") {
            if raw.is_empty() {
                return Err("alm compiler error: --output requires a file path argument".into());
            }
            if std::path::Path::new(raw).is_dir() {
                return Err(format!(
                    "alm compiler error: --output must be a file path, not a directory: {raw}"
                ));
            }
            output = Some(raw.into());
            i += 1;
            continue;
        }
        if let Some(raw) = arg.strip_prefix("--compat=") {
            // [surface] A preset expands through the same `Flag` law
            // the explicit spellings ride; the conflict law is
            // order-independent and lives in `PresetState`.
            let preset = crate::presets::Preset::parse(raw)?;
            preset_state.add_preset(preset)?;
            for flag in preset.flags() {
                flag.apply(&mut surface);
            }
            i += 1;
            continue;
        }
        if let Some(raw) = arg.strip_prefix("--module-root=") {
            // Pipeline configuration, parsed beside the [surface]
            // flags with mirror's exact refusal wording — it anchors a
            // filesystem tree, so it never rides `Surface`.
            if raw.is_empty() {
                return Err(
                    "alm compiler error: --module-root requires a directory path \
                     (require(\"a.b\") resolves to DIR/a/b.lua — the flag anchors the tree)"
                        .into(),
                );
            }
            module_root = Some(raw.into());
            i += 1;
            continue;
        }
        if arg.starts_with('-') {
            let flag = Flag::parse(arg)?;
            preset_state.add_explicit(flag)?;
            flag.apply(&mut surface);
            i += 1;
            continue;
        }
        source = Some(arg);
        i += 1;
    }

    // The conflict is order-independent: a dump prints and writes
    // nothing, so an --output has nothing to name beside it.
    if dump.is_some() && output.is_some() {
        return Err(
            "alm compiler error: a --dump-* mode prints and writes nothing — \
             --output has nothing to name"
                .into(),
        );
    }

    let Some(source) = source else {
        return Err(format!(
            "alm compiler error: Usage: alm [flags] [{}] <file.lua> (see --help)",
            listed_either_or()
        ));
    };

    Ok(Parsed::Run(Invocation {
        surface,
        mode: match (dump, output.is_some()) {
            (Some(kind), _) => Mode::Dump(kind),
            (None, true) => Mode::Build,
            (None, false) => Mode::Check,
        },
        module_root,
        standalone,
        source: source.to_string(),
        words,
        debug,
        verbose,
        output,
    }))
}

/// The dump flags as a prose list: `a, b, c or d`.
pub fn listed_or() -> String {
    let flags: Vec<&str> = DumpKind::ALL.iter().map(|k| k.flag()).collect();
    let (last, head) = flags.split_last().expect("at least one dump kind");
    format!("{} or {last}", head.join(", "))
}

/// The dump flags as a usage alternative: `a | b | c`.
fn listed_either_or() -> String {
    DumpKind::ALL
        .iter()
        .map(|k| k.flag())
        .collect::<Vec<_>>()
        .join(" | ")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words<const N: usize>(args: [&str; N]) -> Vec<String> {
        args.iter().map(|s| s.to_string()).collect()
    }

    fn run<const N: usize>(args: [&str; N]) -> Invocation {
        match parse(&words(args)).expect("the invocation parses") {
            Parsed::Run(inv) => inv,
            Parsed::Help => panic!("a help request, not an invocation"),
        }
    }

    #[test]
    fn a_bare_source_file_is_a_check() {
        let inv = run(["x.lua"]);
        assert_eq!(inv.mode, Mode::Check);
        assert_eq!(inv.source, "x.lua");
        assert!(inv.words.is_empty());
        assert!(!inv.standalone);
        assert!(inv.module_root.is_none());
    }

    #[test]
    fn every_dump_kind_parses_from_its_flag() {
        for kind in DumpKind::ALL {
            assert_eq!(run([kind.flag(), "x.lua"]).mode, Mode::Dump(kind));
        }
        assert_eq!(
            DumpKind::ALL.iter().map(|k| k.flag()).collect::<Vec<_>>(),
            [
                "--dump-tokens",
                "--dump-ast",
                "--dump-shape",
                "--dump-ir",
                "--dump-llvm"
            ]
        );
    }

    #[test]
    fn two_dump_flags_refuse_and_name_all_five() {
        let err = parse(&words(["--dump-ir", "--dump-llvm", "x.lua"])).unwrap_err();
        assert_eq!(
            err,
            "alm compiler error: pick one of --dump-tokens, --dump-ast, --dump-shape, \
             --dump-ir or --dump-llvm"
        );
    }

    #[test]
    fn the_words_after_the_source_are_the_boundarys() {
        let inv = run(["--exe", "x.lua", "7", "--lib", "-o"]);
        assert_eq!(inv.words, ["7", "--lib", "-o"]);
        assert!(
            inv.standalone,
            "a flag after the source is a word, never a flag"
        );
    }

    #[test]
    fn the_link_mode_is_last_wins() {
        assert!(run(["--lib", "--exe", "x.lua"]).standalone);
        assert!(!run(["--exe", "--lib", "x.lua"]).standalone);
    }

    #[test]
    fn help_before_the_source_is_help_and_after_it_is_a_word() {
        assert!(matches!(parse(&words(["--help"])), Ok(Parsed::Help)));
        assert!(matches!(parse(&words(["-h", "x.lua"])), Ok(Parsed::Help)));
        assert_eq!(run(["x.lua", "--help"]).words, ["--help"]);
    }

    #[test]
    fn no_source_file_is_a_usage_error_naming_every_dump() {
        let err = parse(&words([])).unwrap_err();
        assert_eq!(
            err,
            "alm compiler error: Usage: alm [flags] [--dump-tokens | --dump-ast | --dump-shape \
             | --dump-ir | --dump-llvm] <file.lua> (see --help)"
        );
        // A flag alone is not a source file.
        assert_eq!(parse(&words(["--dump-llvm"])).unwrap_err(), err);
    }
}

#[cfg(test)]
mod build_mode_tests {
    use super::*;

    fn run<const N: usize>(args: [&str; N]) -> Invocation {
        match parse(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>())
            .expect("the invocation parses")
        {
            Parsed::Run(inv) => inv,
            Parsed::Help => panic!("a help request, not an invocation"),
        }
    }

    /// The build trigger is `-o`/`--output`: the artifact names the
    /// build, a bare source stays a silent check.
    #[test]
    fn an_output_flag_turns_the_invocation_into_a_build() {
        assert!(matches!(run(["x.lua"]).mode, Mode::Check));
        assert!(matches!(run(["-o", "x.so", "x.lua"]).mode, Mode::Build));
        assert!(matches!(run(["--output=x.so", "x.lua"]).mode, Mode::Build));
        assert!(matches!(run(["--exe", "x.lua"]).mode, Mode::Check));
    }
}
