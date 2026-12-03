//! The IR vocabulary, split to four modules; every name re-exported
//! so `crate::ir::X` paths work.
//!
//! The fifth, `instr::bridges` — the only mint — is reachable as
//! `crate::ir::bridges`. It is a child of the module that defines the
//! instruction's shape, which is what lets that shape stay sealed.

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
