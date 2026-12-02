//! The IR vocabulary — mirror `ir.rs` (1,280 lines), split to four
//! modules; every name re-exported so `crate::ir::X` paths stay
//! mirror's (`L7_PORT_MAP.md` §1).
//!
//! 7.4 adds the fifth, `instr::bridges` — the only mint (law 4) —
//! reachable as `crate::ir::bridges`. It is a child of the module
//! that defines the instruction's shape, which is what lets that
//! shape stay sealed.

pub mod cell;
pub mod instr;
pub mod program;
pub mod reg;
mod render;

pub use cell::*;
pub use instr::bridges;
pub use instr::*;
pub use program::*;
pub use reg::*;
