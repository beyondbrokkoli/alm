//! The alm runtime: the `AlmTable` machinery, the exported C faces the
//! compiled modules call, and the async sidecar the build script links
//! beside it. The ABI contract is `alm-abi`'s — this crate consumes it.

#![allow(clippy::missing_safety_doc)]

pub mod rt;
