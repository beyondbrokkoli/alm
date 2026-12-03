//! The boundary host: dlopen the compiled module, resolve the eight
//! C-ABI symbols, pack the boundary words into the arg table, run
//! `alm_exec`, and render the result. The ABI types ride `alm-abi` —
//! no kind table or packer is duplicated here.

use alm_abi::{
    ALM_ARG_ANY, ALM_ARG_BOOL, ALM_ARG_FLOAT, ALM_ARG_INT, ALM_ARG_NONE, ALM_ARG_STRING,
    AlmArgKind, AlmExec, AlmStrIntern, AlmTblFree, AlmTblGet, AlmTblNew, AlmTblSet, AlmTblSetAny,
    RawAlmTable, alm_any_pack, arg_kind_table, arg_kind_words, classify_word,
};
use std::ffi::{CString, c_void};

enum HostArg {
    Int(i64),
    Float(f64),
    Bool(bool),
    Str(Vec<u8>),
    Any(i128),
}

fn parse_word(raw: &str, kind: i32) -> Result<HostArg, ()> {
    match kind {
        ALM_ARG_INT => raw.parse::<i64>().map(HostArg::Int).map_err(|_| ()),
        ALM_ARG_FLOAT => raw.parse::<f64>().map(HostArg::Float).map_err(|_| ()),
        ALM_ARG_BOOL => match raw {
            "true" => Ok(HostArg::Bool(true)),
            "false" => Ok(HostArg::Bool(false)),
            _ => Err(()),
        },
        ALM_ARG_STRING => Ok(HostArg::Str(raw.as_bytes().to_vec())),
        ALM_ARG_ANY => {
            use ALM_ARG_FLOAT as K_FLOAT;
            use ALM_ARG_INT as K_INT;
            let cell = match classify_word(raw.as_bytes()) {
                alm_abi::AnyWord::Int(v) => alm_any_pack(K_INT, v as u64),
                alm_abi::AnyWord::Float(v) => alm_any_pack(K_FLOAT, v.to_bits()),
                alm_abi::AnyWord::Bool(v) => alm_any_pack(ALM_ARG_BOOL, u64::from(v)),
                alm_abi::AnyWord::Str => {
                    return Ok(HostArg::Str(raw.as_bytes().to_vec()));
                }
            };
            Ok(HostArg::Any(cell))
        }
        _ => Err(()),
    }
}

const RTLD_NOW: i32 = 0x2;
const RTLD_LOCAL: i32 = 0x1;

unsafe extern "C" {
    fn dlopen(filename: *const i8, flags: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const i8) -> *mut c_void;
}

unsafe fn resolve_symbol<T>(dylib: *mut c_void, name: &[u8]) -> Result<T, String> {
    let sym = unsafe { dlsym(dylib, name.as_ptr().cast()) };
    if sym.is_null() {
        let sym_name = String::from_utf8_lossy(&name[..name.len() - 1]);
        return Err(format!("dlsym: '{sym_name}' not found"));
    }
    Ok(unsafe { std::mem::transmute_copy::<*mut c_void, T>(&sym) })
}

pub unsafe fn run_boundary(words: &[String], out_path: &str) -> Result<(), String> {
    let dl_path = if out_path.contains('/') {
        out_path.to_string()
    } else {
        format!("./{out_path}")
    };

    let path = CString::new(dl_path).unwrap();
    let dylib = unsafe { dlopen(path.as_ptr(), RTLD_NOW | RTLD_LOCAL) };
    if dylib.is_null() {
        return Err(format!("dlopen: could not load {out_path}"));
    }

    let alm_exec: AlmExec = unsafe { resolve_symbol(dylib, b"alm_exec\0")? };
    let alm_tbl_new: AlmTblNew = unsafe { resolve_symbol(dylib, b"alm_tbl_new\0")? };
    let alm_tbl_set: AlmTblSet = unsafe { resolve_symbol(dylib, b"alm_tbl_set\0")? };
    let alm_tbl_set_any: AlmTblSetAny = unsafe { resolve_symbol(dylib, b"alm_tbl_set_any\0")? };
    let alm_tbl_get: AlmTblGet = unsafe { resolve_symbol(dylib, b"alm_tbl_get\0")? };
    let alm_tbl_free: AlmTblFree = unsafe { resolve_symbol(dylib, b"alm_tbl_free\0")? };
    let alm_str_intern: AlmStrIntern = unsafe { resolve_symbol(dylib, b"alm_str_intern\0")? };
    let alm_arg_kind: AlmArgKind = unsafe { resolve_symbol(dylib, b"alm_arg_kind\0")? };

    let kind = unsafe { alm_arg_kind() };
    let mut args = std::ptr::null_mut::<RawAlmTable>();
    if kind != ALM_ARG_NONE {
        let esize = match kind {
            ALM_ARG_BOOL => 1,
            ALM_ARG_ANY => 16,
            _ => 8,
        };
        args = unsafe { alm_tbl_new(esize, ((kind as u8) & 0x07) << 1) };
        let mut parsed = Vec::with_capacity(words.len());
        for raw in words {
            match parse_word(raw, kind) {
                Ok(v) => parsed.push(v),
                Err(()) => {
                    eprintln!(
                        "alm host error: boundary args must be {}, got '{raw}' — \
                         the arg table is {}",
                        arg_kind_words(kind),
                        arg_kind_table(kind),
                    );
                    unsafe { alm_tbl_free(args) };
                    std::process::exit(1);
                }
            }
        }
        for (i, v) in parsed.iter().enumerate() {
            match v {
                HostArg::Int(x) => unsafe {
                    alm_tbl_set(args, i as i64, (x as *const i64).cast::<u8>())
                },
                HostArg::Float(x) => unsafe {
                    alm_tbl_set(args, i as i64, (x as *const f64).cast::<u8>())
                },
                HostArg::Bool(b) => unsafe {
                    alm_tbl_set(args, i as i64, (&u8::from(*b) as *const u8).cast::<u8>())
                },
                HostArg::Str(bytes) => unsafe {
                    let p = alm_str_intern(bytes.as_ptr(), bytes.len());
                    if kind == ALM_ARG_ANY {
                        let cell = alm_any_pack(ALM_ARG_STRING, p as u64);
                        alm_tbl_set_any(args, i as i64, cell);
                    } else {
                        alm_tbl_set(args, i as i64, (&p as *const *const u8).cast::<u8>());
                    }
                },
                HostArg::Any(v) => unsafe { alm_tbl_set_any(args, i as i64, *v) },
            }
        }
    }

    let result = unsafe { alm_exec(args) };

    if result.is_null() {
        eprintln!("[alm host] boundary: alm_exec returned null");
    } else {
        let report = unsafe { render_boundary(result, 0, alm_tbl_get) };
        eprintln!("[alm host] boundary: alm_exec returned {report}");
    }

    unsafe {
        if result != args {
            alm_tbl_free(args);
        }
        alm_tbl_free(result);
    }
    Ok(())
}

unsafe fn render_boundary(t: *mut RawAlmTable, depth: u32, alm_tbl_get: AlmTblGet) -> String {
    let body = unsafe { render_cells(t, depth, alm_tbl_get) };
    if depth == 0 {
        format!("a table {body}")
    } else {
        format!("row{body}")
    }
}

unsafe fn render_cells(t: *mut RawAlmTable, depth: u32, alm_tbl_get: AlmTblGet) -> String {
    let (len, esize, contains_tables) = unsafe { ((*t).len, (*t).esize, (*t).contains_tables) };
    let rows = contains_tables != 0 && esize == 8;
    let shown = len.clamp(0, if depth == 0 { 8 } else { 4 }) as usize;
    let mut cells = Vec::with_capacity(shown);
    for i in 0..shown as i64 {
        let mut buf = [0u8; 16];
        unsafe { alm_tbl_get(t, i, buf.as_mut_ptr(), esize) };
        if rows {
            let row = usize::from_ne_bytes(buf[..8].try_into().unwrap()) as *mut RawAlmTable;
            cells.push(if row.is_null() {
                "null".to_string()
            } else if !is_plausible_row(row as usize) {
                format!("row@{:#x}?", row as usize)
            } else if depth < 2 {
                unsafe { render_boundary(row, depth + 1, alm_tbl_get) }
            } else {
                "row…".to_string()
            });
        } else if esize == 16 {
            let payload = u64::from_ne_bytes(buf[..8].try_into().unwrap());
            let tag = i32::from_ne_bytes(buf[8..12].try_into().unwrap());
            cells.push(match tag {
                k if k == ALM_ARG_INT => format!("{}:int", payload as i64),
                k if k == ALM_ARG_FLOAT => {
                    format!("{}:float", f64::from_bits(payload))
                }
                k if k == ALM_ARG_BOOL => format!("{}:bool", payload != 0),
                k if k == ALM_ARG_STRING => format!("{payload:#x}:string"),
                _ => format!("{payload}:int"),
            });
        } else if esize == 8 {
            cells.push(i64::from_ne_bytes(buf[..8].try_into().unwrap()).to_string());
        } else {
            cells.push((buf[0] != 0).to_string());
        }
    }
    let flag = if rows { ", contains-rows" } else { "" };
    format!("(len={len}, esize={esize}{flag}): [{}]", cells.join(", "))
}

fn is_plausible_row(addr: usize) -> bool {
    #[cfg(all(target_pointer_width = "64", target_arch = "x86_64"))]
    let (raw, is_user_space) = (addr, addr < (1usize << 56));
    #[cfg(all(target_pointer_width = "64", target_arch = "aarch64"))]
    let (raw, is_user_space) = (addr & 0x00FF_FFFF_FFFF_FFFF, (addr & (1usize << 55)) == 0);
    #[cfg(all(
        target_pointer_width = "64",
        not(any(target_arch = "x86_64", target_arch = "aarch64"))
    ))]
    let (raw, is_user_space) = (addr, (addr as isize) >= 0);
    #[cfg(not(target_pointer_width = "64"))]
    let (raw, is_user_space) = (addr, true);
    raw > 0x0100_0000 && is_user_space && (raw & 7) == 0
}
