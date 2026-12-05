/// [surface] The resolved surface: one struct, private fields, built
/// only via `Flag::apply`, passed by reference, read at named seams —
/// the surface is data. Every toggle adds a field here and nowhere
/// else; no options-struct fan-out exists alongside it.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Surface {
    pub(crate) index_base: i64,
    pub(crate) for_limit_inclusive: bool,
    pub(crate) len_mode: LenMode,
    pub(crate) floor_div_refused: bool,
    pub(crate) div_mode: DivMode,
}

impl Surface {
    /// [index-base] The base the parser's ctor-key mint shifts by.
    /// Read at that seam only; the lowerer's key seam (`lower_index_key`)
    /// is its second reader.
    pub fn index_base(&self) -> i64 {
        self.index_base
    }

    /// [for-limit] True is inclusive: the desugar latch folds
    /// `limit + 1` once. Read at that seam only.
    pub fn for_limit_inclusive(&self) -> bool {
        self.for_limit_inclusive
    }

    /// [len-run] The surface's len law: the reserve stamp, or the run
    /// border. Read at the lowerer's one witness chokepoint only.
    pub fn len_mode(&self) -> LenMode {
        self.len_mode
    }

    /// [floor-div] True refuses `//` at the parser's binary-op seam —
    /// the LuaJIT preset's law, the 5.1 grammar has no floor division.
    /// Read at that seam only.
    pub fn floor_div_refused(&self) -> bool {
        self.floor_div_refused
    }

    /// [div-mode] The integer `//`/`%` divisor law. `Const` — the
    /// default surface's carve — admits only a compile-time constant,
    /// non-zero divisor; `Runtime` admits any divisor behind the zero
    /// guard, which is what the two Lua presets set. Read at the
    /// checker's one divisor-law seam only.
    pub fn div_mode(&self) -> DivMode {
        self.div_mode
    }
}

/// [surface] One command-line toggle. The flag loop folds these into a
/// `Surface`; a new toggle is a new variant and every consumer decides.
/// [len-run] The virtualized unary len's surface mode: the default
/// reserve law, or the run law whose `#t` answers the contiguous
/// prefix.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum LenMode {
    /// `#t` reports the reserve's stamp (the default).
    #[default]
    Reserve,
    /// `#t` reports the contiguous run border.
    Run,
}

/// [div-mode] The integer `//`/`%` divisor law: the default surface's
/// compile-time constant carve (D5 = b), or Lua's guarded runtime
/// lane.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum DivMode {
    /// `//` and `%` admit a compile-time constant, non-zero divisor
    /// only; the lowering is trap-free by construction — a runtime
    /// divisor, and the constant `0`, are named compile-time refusals.
    #[default]
    Const,
    /// Any integer divisor compiles behind the zero guard — Lua's law,
    /// what `--compat=lua5.4` and `--compat=luajit` set.
    Runtime,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Flag {
    /// [index-base] `--index-base=0|1` — strictly a toggle.
    IndexBase(i64),
    /// [for-limit] `--for-limit=exclusive|inclusive`.
    ForLimitInclusive(bool),
    /// [len-run] `--len=reserve|run`.
    LenMode(LenMode),
    /// [floor-div] `--floor-div=allow|refuse` — the bool is `refuse`
    /// (the default surface allows; the LuaJIT preset refuses).
    FloorDiv(bool),
    /// [div-mode] `--div=const|runtime`.
    DivMode(DivMode),
}

impl Flag {
    /// Parses one `--flag=value` word. Refusals have pinned wording:
    /// the surface is a declared toggle, not a number, and the error
    /// says so.
    pub fn parse(word: &str) -> Result<Flag, String> {
        if let Some(raw) = word.strip_prefix("--index-base=") {
            match raw.parse::<i64>() {
                Ok(0) => Ok(Flag::IndexBase(0)),
                Ok(1) => Ok(Flag::IndexBase(1)),
                _ => Err(format!(
                    "alm compiler error: --index-base must be 0 or 1, got '{raw}' \
                     (the machinery is base-parametric; the surface is a toggle)"
                )),
            }
        } else if let Some(raw) = word.strip_prefix("--for-limit=") {
            match raw {
                "exclusive" => Ok(Flag::ForLimitInclusive(false)),
                "inclusive" => Ok(Flag::ForLimitInclusive(true)),
                _ => Err(format!(
                    "alm compiler error: --for-limit must be 'exclusive' or 'inclusive', \
                     got '{raw}' (inclusive latches limit + 1 and keeps the guard; \
                     the value is a declared surface, not a number)"
                )),
            }
        } else if let Some(raw) = word.strip_prefix("--len=") {
            match raw {
                "reserve" => Ok(Flag::LenMode(LenMode::Reserve)),
                "run" => Ok(Flag::LenMode(LenMode::Run)),
                _ => Err(format!(
                    "alm compiler error: --len must be 'reserve' or 'run', got '{raw}' \
                     (the value is a declared surface, not a number)"
                )),
            }
        } else if let Some(raw) = word.strip_prefix("--floor-div=") {
            match raw {
                "refuse" => Ok(Flag::FloorDiv(true)),
                "allow" => Ok(Flag::FloorDiv(false)),
                _ => Err(format!(
                    "alm compiler error: --floor-div must be 'allow' or 'refuse', got '{raw}' \
                     (the value is a declared surface, not a number)"
                )),
            }
        } else if let Some(raw) = word.strip_prefix("--div=") {
            match raw {
                "const" => Ok(Flag::DivMode(DivMode::Const)),
                "runtime" => Ok(Flag::DivMode(DivMode::Runtime)),
                _ => Err(format!(
                    "alm compiler error: --div must be 'const' or 'runtime', got '{raw}' \
                     (compile-time constant divisors vs runtime zero guards)"
                )),
            }
        } else {
            Err(format!(
                "alm compiler error: Unknown flag '{word}'. Flags must come before the source file."
            ))
        }
    }

    /// [surface] The one write path into a `Surface`.
    pub fn apply(self, surface: &mut Surface) {
        match self {
            Flag::IndexBase(base) => surface.index_base = base,
            Flag::ForLimitInclusive(inclusive) => surface.for_limit_inclusive = inclusive,
            Flag::LenMode(mode) => surface.len_mode = mode,
            Flag::FloorDiv(refuse) => surface.floor_div_refused = refuse,
            Flag::DivMode(mode) => surface.div_mode = mode,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{DivMode, Flag, Surface};

    fn surface_of(words: &[&str]) -> Surface {
        let mut surface = Surface::default();
        for word in words {
            Flag::parse(word)
                .expect("test uses legal flags only")
                .apply(&mut surface);
        }
        surface
    }

    #[test]
    fn default_is_base_zero_exclusive() {
        let s = Surface::default();
        assert_eq!(s.index_base(), 0);
        assert!(!s.for_limit_inclusive());
        // The default surface allows `//` — the alm corpus uses it.
        assert!(!s.floor_div_refused());
        // The default surface's carve: the constant-divisor law is on.
        assert_eq!(s.div_mode(), DivMode::Const);
    }

    #[test]
    fn flags_fold_into_the_surface() {
        let s = surface_of(&["--index-base=1", "--for-limit=inclusive"]);
        assert_eq!(s.index_base(), 1);
        assert!(s.for_limit_inclusive());
        // Last write wins, as in `Surface`'s plain assignment loop.
        let s = surface_of(&["--index-base=1", "--index-base=0"]);
        assert_eq!(s.index_base(), 0);
    }

    #[test]
    fn index_base_refusal_wording_is_mirror_exact() {
        assert_eq!(
            Flag::parse("--index-base=2").unwrap_err(),
            "alm compiler error: --index-base must be 0 or 1, got '2' \
             (the machinery is base-parametric; the surface is a toggle)"
        );
        assert_eq!(
            Flag::parse("--index-base=x").unwrap_err(),
            "alm compiler error: --index-base must be 0 or 1, got 'x' \
             (the machinery is base-parametric; the surface is a toggle)"
        );
    }

    #[test]
    fn for_limit_refusal_wording_is_mirror_exact() {
        assert_eq!(
            Flag::parse("--for-limit=both").unwrap_err(),
            "alm compiler error: --for-limit must be 'exclusive' or 'inclusive', \
             got 'both' (inclusive latches limit + 1 and keeps the guard; \
             the value is a declared surface, not a number)"
        );
    }

    #[test]
    fn floor_div_refusal_wording_is_mirror_exact() {
        assert_eq!(
            Flag::parse("--floor-div=maybe").unwrap_err(),
            "alm compiler error: --floor-div must be 'allow' or 'refuse', \
             got 'maybe' (the value is a declared surface, not a number)"
        );
        // The two spellings fold opposite ways into the surface.
        let s = surface_of(&["--floor-div=refuse"]);
        assert!(s.floor_div_refused());
        let s = surface_of(&["--floor-div=allow"]);
        assert!(!s.floor_div_refused());
    }

    #[test]
    fn div_refusal_wording_is_mirror_exact() {
        assert_eq!(
            Flag::parse("--div=maybe").unwrap_err(),
            "alm compiler error: --div must be 'const' or 'runtime', \
             got 'maybe' (compile-time constant divisors vs runtime zero guards)"
        );
        // The two spellings fold opposite ways into the surface, and
        // `const` is the default (the carve is the default surface's
        // law); last write wins as everywhere else.
        let s = surface_of(&["--div=runtime"]);
        assert_eq!(s.div_mode(), DivMode::Runtime);
        let s = surface_of(&["--div=runtime", "--div=const"]);
        assert_eq!(s.div_mode(), DivMode::Const);
    }

    #[test]
    fn unknown_flag_refusal_wording_is_mirror_exact() {
        // The example flag is not `--module-root=`: that flag parses
        // as pipeline configuration, not an unknown surface toggle;
        // the wording law itself is unchanged.
        assert_eq!(
            Flag::parse("--unknown-toggle=foo").unwrap_err(),
            "alm compiler error: Unknown flag '--unknown-toggle=foo'. \
             Flags must come before the source file."
        );
    }
}
