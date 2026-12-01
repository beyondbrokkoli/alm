//! The IR vocabulary — mirror `ir.rs` (1,280 lines), split to four
//! modules; every name re-exported so `crate::ir::X` paths stay
//! mirror's (`L7_PORT_MAP.md` §1).

pub mod cell;
pub mod instr;
pub mod program;
pub mod reg;
mod render;

pub use cell::*;
pub use instr::*;
pub use program::*;
pub use reg::*;
