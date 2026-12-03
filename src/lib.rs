//! The alm compiler: source text in, LLVM IR text out.
//!
//! The front end lexes and parses, the elaborator desugars, and the
//! require splice amalgamates module chunks into the one AST
//! everything downstream walks. The shape analyzer walks once with the
//! `Ty` lattice and the interleaved checker; the fast lane — the
//! fill-loop detector's reserve plans plus the post-walk scan's store
//! eligibility facts — is minted at one chokepoint, with `ShapeFacts`
//! the merged output and `Surface` the walk's second input. The
//! ownership exit planner tracks temp fates, scope-death and root
//! frees, and the return and break edges — the frees/keeps algebra
//! the lowerer will emit — and the omni watcher is an `ALM_OMNI`-gated
//! observer of the scope law that writes to stderr only, and only when
//! enabled. The ffi gate rides the pipeline behind the checker's verb
//! table. The typed IR (`src/ir`, with its `[abi]` home) is what the
//! lowerer mints from the checked facts, and the observatory renders
//! it — `--dump-ir` prints what an instruction does, never the variant
//! that carried it. The backend (`src/backend`) turns the IR program
//! into LLVM IR text, and the CLI module dispatches the modes,
//! `--dump-llvm` among them.

pub mod abi;
pub mod analysis;
pub mod ast;
pub mod backend;
pub mod cli;
pub mod debug;
pub mod diag;
pub mod dump;
pub mod elaborate;
pub mod ir;
pub mod lexer;
pub mod lowerer;
pub mod parser;
pub mod pipeline;
pub mod presets;
pub mod require;
pub mod shape;
pub mod source;
pub mod surface;
pub mod visit;
