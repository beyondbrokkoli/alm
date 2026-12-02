//! The driver's build script: names the workspace's own
//! `target/<profile>` directory so the clang link never reaches into
//! another checkout. `OUT_DIR` is `target/<profile>/build/<pkg>/out` —
//! the climb stops at `build`, whose parent is `target/<profile>`.

use std::env;
use std::path::PathBuf;

fn main() {
    println!(
        "cargo:rustc-env=ALM_PROFILE={}",
        env::var("PROFILE").unwrap_or_else(|_| "debug".into())
    );
    let out = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR is set by cargo"));
    let build_dir = out
        .ancestors()
        .find(|p| p.file_name().is_some_and(|n| n == "build"))
        .expect("OUT_DIR lives under target/<profile>/build/");
    let target_profile = build_dir
        .parent()
        .expect("build/ has a parent")
        .to_path_buf();
    println!(
        "cargo:rustc-env=ALM_TARGET_DIR={}",
        target_profile.display()
    );
}
