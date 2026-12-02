//! The clang link: mirror's exact args (`L8_REMAINDER_PLAN.md` §3),
//! resolved against this workspace's own `target/<profile>` — the
//! staticlib and the async sidecar the runtime's build script places
//! there. Zero reference to any other checkout; `ALM_RUNTIME_DIR`
//! overrides the directory for exotic setups.

use std::process::{Command, Stdio};

/// The runtime directory: this workspace's own `target/<profile>` —
/// `ALM_TARGET_DIR` (baked by the build script from `OUT_DIR`'s climb)
/// is already profile-scoped, and `ALM_PROFILE` rides with it. The
/// `ALM_RUNTIME_DIR` environment variable overrides the directory for
/// exotic setups.
pub fn runtime_dir() -> String {
    std::env::var("ALM_RUNTIME_DIR").unwrap_or_else(|_| env!("ALM_TARGET_DIR").to_string())
}

/// Assemble and link the LLVM IR into a shared library (the default)
/// or a standalone executable. clang's own stderr rides through
/// (inherited), so a failure shows the compiler's words and this
/// returns a clean error for the driver to report — exit 1, no panic.
pub fn link(
    ll_name: &str,
    output_file: &str,
    debug: bool,
    verbose: bool,
    standalone: bool,
) -> Result<(), String> {
    let runtime_dir = runtime_dir();
    let runtime = format!("{runtime_dir}/libalm_rt.a");
    let link_kind = if standalone {
        "executable"
    } else {
        "Shared library"
    };
    let mut cmd = Command::new("clang");
    cmd.arg(if debug { "-O0" } else { "-O3" })
        .arg("-Wno-override-module")
        .arg("-fuse-ld=lld")
        .arg("-g");
    if debug {
        cmd.arg("-fno-omit-frame-pointer").arg("-fno-inline");
    }
    if !standalone {
        cmd.arg("-shared").arg("-fPIC");
    }
    if verbose {
        cmd.stdout(Stdio::inherit()).stderr(Stdio::inherit());
    }
    let status = cmd
        .arg(ll_name)
        .arg(&runtime)
        .arg(format!("-L{runtime_dir}"))
        .arg("-lalm_async")
        .arg(format!("-Wl,-rpath,{runtime_dir}"))
        .arg("-Wl,-rpath,$ORIGIN")
        .arg("-lpthread")
        .arg("-ldl")
        .arg("-lm")
        .arg("-o")
        .arg(output_file)
        .status()
        .map_err(|e| format!("alm driver error: failed to execute clang: {e}"))?;
    if !status.success() {
        return Err(format!(
            "alm driver error: Clang failed to assemble and link the {link_kind}."
        ));
    }
    Ok(())
}
