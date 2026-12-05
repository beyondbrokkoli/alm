//! [surface] The compat presets: cumulative base toggles named once and
//! expanded through the same [`Flag`] law every explicit flag rides.
//! Membership is data — a new toggle is a new `Flag` variant and a new
//! row here, and the expansion mechanism never learns which preset
//! carried it. Stages below the parse see only a resolved `Surface`.

use crate::surface::{Flag, LenMode};

/// The named compat presets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Preset {
    /// The alm default: base 0, exclusive for-limit.
    Alm,
    /// The Lua 5.4 surface: base 1, inclusive for-limit.
    Lua54,
    /// The LuaJIT surface: the Lua 5.4 surface with `//` refused —
    /// the 5.1 grammar has no floor division.
    Luajit,
}

impl Preset {
    /// Parses one `--compat=` value. The refusal names every preset.
    pub fn parse(name: &str) -> Result<Preset, String> {
        match name {
            "alm" => Ok(Preset::Alm),
            "lua5.4" => Ok(Preset::Lua54),
            "luajit" => Ok(Preset::Luajit),
            _ => Err(format!(
                "alm compiler error: unknown compat preset '{name}' — \
                 the presets are alm, lua5.4, luajit"
            )),
        }
    }

    /// The preset's name, for conflict messages.
    pub fn name(self) -> &'static str {
        match self {
            Preset::Alm => "alm",
            Preset::Lua54 => "lua5.4",
            Preset::Luajit => "luajit",
        }
    }

    /// The preset's toggles, as the same `Flag` values the explicit
    /// spellings parse into — one write path into `Surface`.
    pub fn flags(self) -> &'static [Flag] {
        match self {
            Preset::Alm => &[
                Flag::IndexBase(0),
                Flag::ForLimitInclusive(false),
                Flag::LenMode(LenMode::Reserve),
                Flag::FloorDiv(false),
            ],
            Preset::Lua54 => &[
                Flag::IndexBase(1),
                Flag::ForLimitInclusive(true),
                Flag::LenMode(LenMode::Run),
                Flag::FloorDiv(false),
            ],
            Preset::Luajit => &[
                Flag::IndexBase(1),
                Flag::ForLimitInclusive(true),
                Flag::LenMode(LenMode::Run),
                Flag::FloorDiv(true),
            ],
        }
    }
}

/// The surface family a flag belongs to: the four families the
/// presets own, indexed `0` (index-base), `1` (for-limit), `2`
/// (len-mode) and `3` (floor-div).
pub fn family(flag: &Flag) -> usize {
    match flag {
        Flag::IndexBase(_) => 0,
        Flag::ForLimitInclusive(_) => 1,
        Flag::LenMode(_) => 2,
        Flag::FloorDiv(_) => 3,
    }
}

/// The flag's explicit spelling, for conflict messages.
pub fn word(flag: &Flag) -> String {
    match flag {
        Flag::IndexBase(v) => format!("--index-base={v}"),
        Flag::ForLimitInclusive(true) => "--for-limit=inclusive".to_string(),
        Flag::ForLimitInclusive(false) => "--for-limit=exclusive".to_string(),
        Flag::LenMode(LenMode::Reserve) => "--len=reserve".to_string(),
        Flag::LenMode(LenMode::Run) => "--len=run".to_string(),
        Flag::FloorDiv(true) => "--floor-div=refuse".to_string(),
        Flag::FloorDiv(false) => "--floor-div=allow".to_string(),
    }
}

/// The conflict law's state: what each surface family holds from a
/// `--compat=` preset and from an explicit flag. The law is
/// order-independent: a preset value and an explicit value for the
/// same family must agree, whichever came second; two presets must
/// agree with each other; two explicit flags never conflict — the
/// plain last-wins assignment in `surface.rs`.
#[derive(Default)]
pub struct PresetState {
    compat: [Option<Flag>; 4],
    compat_name: [Option<&'static str>; 4],
    explicit: [Option<Flag>; 4],
}

impl PresetState {
    /// Records one explicit flag. A preset value for the same family
    /// with a different value refuses; the same value is a no-op.
    pub fn add_explicit(&mut self, flag: Flag) -> Result<(), String> {
        let k = family(&flag);
        if let Some(pv) = self.compat[k]
            && pv != flag
        {
            return Err(conflict(
                self.compat_name[k].expect("a recorded preset"),
                pv,
                &flag,
            ));
        }
        self.explicit[k] = Some(flag);
        Ok(())
    }

    /// Records one compat preset's toggles. An explicit value for the
    /// same family with a different value refuses; an earlier preset
    /// value with a different value refuses; agreements are no-ops.
    pub fn add_preset(&mut self, preset: Preset) -> Result<(), String> {
        for flag in preset.flags() {
            let k = family(flag);
            if let Some(ev) = self.explicit[k]
                && ev != *flag
            {
                return Err(conflict(preset.name(), *flag, &ev));
            }
            if let Some(pv) = self.compat[k]
                && pv != *flag
            {
                return Err(format!(
                    "alm compiler error: --compat={} sets {}, which conflicts with \
                     --compat={}'s {}",
                    preset.name(),
                    word(flag),
                    self.compat_name[k].expect("a recorded preset"),
                    word(&pv),
                ));
            }
            self.compat[k] = Some(*flag);
            self.compat_name[k] = Some(preset.name());
        }
        Ok(())
    }
}

/// The one conflict wording, symmetric in argument order: the preset
/// named first, the value it demands, the differing value it collided
/// with.
fn conflict(preset: &str, preset_flag: Flag, other: &Flag) -> String {
    format!(
        "alm compiler error: --compat={} sets {}, which conflicts with the explicit {}",
        preset,
        word(&preset_flag),
        word(other),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface::{LenMode, Surface};

    fn surface_of(flags: &[Flag]) -> Surface {
        let mut s = Surface::default();
        for f in flags {
            f.apply(&mut s);
        }
        s
    }

    /// Every preset's resolved surface: `alm` is the defaults, the two
    /// Lua surfaces agree on base 1 + inclusive, and the preset split
    /// lives on floor-div alone — `//` is lua5.4 syntax, not LuaJIT's.
    #[test]
    fn each_preset_resolves_its_surface() {
        let alm = surface_of(Preset::Alm.flags());
        assert_eq!(alm.index_base(), 0);
        assert!(!alm.for_limit_inclusive());
        assert_eq!(alm.len_mode(), LenMode::Reserve);
        assert!(!alm.floor_div_refused());
        assert_eq!(alm, Surface::default(), "alm is the default surface");
        assert_eq!(
            surface_of(Preset::parse("lua5.4").unwrap().flags()).len_mode(),
            LenMode::Run
        );
        for name in ["lua5.4", "luajit"] {
            let p = Preset::parse(name).expect("a named preset");
            let s = surface_of(p.flags());
            assert_eq!(s.index_base(), 1, "{name}");
            assert!(s.for_limit_inclusive(), "{name}");
        }
        assert!(
            !surface_of(Preset::parse("lua5.4").unwrap().flags()).floor_div_refused(),
            "lua5.4 allows '//'"
        );
        assert!(
            surface_of(Preset::parse("luajit").unwrap().flags()).floor_div_refused(),
            "luajit refuses '//' — the 5.1 grammar has no floor division"
        );
    }

    /// The refusal names every preset.
    #[test]
    fn unknown_preset_refusal_names_the_table() {
        assert_eq!(
            Preset::parse("nope").unwrap_err(),
            "alm compiler error: unknown compat preset 'nope' — \
             the presets are alm, lua5.4, luajit"
        );
    }

    /// The conflict law, order-independent: preset vs explicit
    /// disagreement refuses both ways; agreement passes both ways.
    #[test]
    fn preset_and_explicit_conflicts_are_order_independent() {
        // Preset first, disagreeing explicit second.
        let mut st = PresetState::default();
        st.add_preset(Preset::parse("lua5.4").unwrap()).unwrap();
        let err = st
            .add_explicit(Flag::IndexBase(0))
            .expect_err("a conflicting explicit flag");
        assert_eq!(
            err,
            "alm compiler error: --compat=lua5.4 sets --index-base=1, \
             which conflicts with the explicit --index-base=0"
        );
        // Explicit first, disagreeing preset second.
        let mut st = PresetState::default();
        st.add_explicit(Flag::IndexBase(0)).unwrap();
        let err = st
            .add_preset(Preset::parse("lua5.4").unwrap())
            .expect_err("a conflicting preset");
        assert_eq!(
            err,
            "alm compiler error: --compat=lua5.4 sets --index-base=1, \
             which conflicts with the explicit --index-base=0"
        );
        // Agreement in both orders is a no-op.
        let mut st = PresetState::default();
        st.add_preset(Preset::parse("lua5.4").unwrap()).unwrap();
        st.add_explicit(Flag::IndexBase(1)).unwrap();
        st.add_explicit(Flag::ForLimitInclusive(true)).unwrap();
        let mut st = PresetState::default();
        st.add_explicit(Flag::IndexBase(1)).unwrap();
        st.add_preset(Preset::parse("luajit").unwrap()).unwrap();
    }

    /// Two presets that disagree on any toggle refuse — and since the
    /// I-42 split the two Lua presets disagree on floor-div, the one
    /// family that separates them.
    #[test]
    fn preset_vs_preset_conflicts_refuse() {
        let mut st = PresetState::default();
        st.add_preset(Preset::parse("alm").unwrap()).unwrap();
        let err = st
            .add_preset(Preset::parse("lua5.4").unwrap())
            .expect_err("two disagreeing presets");
        assert_eq!(
            err,
            "alm compiler error: --compat=lua5.4 sets --index-base=1, \
             which conflicts with --compat=alm's --index-base=0"
        );
        let mut st = PresetState::default();
        st.add_preset(Preset::parse("lua5.4").unwrap()).unwrap();
        let err = st
            .add_preset(Preset::parse("luajit").unwrap())
            .expect_err("the two Lua presets split on floor-div");
        assert_eq!(
            err,
            "alm compiler error: --compat=luajit sets --floor-div=refuse, \
             which conflicts with --compat=lua5.4's --floor-div=allow"
        );
    }

    /// Two explicit flags without a preset keep the last-wins law.
    #[test]
    fn explicit_flags_keep_last_wins() {
        let mut st = PresetState::default();
        st.add_explicit(Flag::IndexBase(1)).unwrap();
        st.add_explicit(Flag::IndexBase(0)).unwrap();
        st.add_explicit(Flag::ForLimitInclusive(true)).unwrap();
        // No refusal: the law lives in Surface's plain assignment.
        let mut s = Surface::default();
        for f in [Flag::IndexBase(1), Flag::IndexBase(0)] {
            f.apply(&mut s);
        }
        assert_eq!(s.index_base(), 0);
    }
}
