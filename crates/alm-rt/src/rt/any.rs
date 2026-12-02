//! The `Any` cell faces: print, equality, `#`-length and the four
//! widening constructors. The packed-cell law and the `ALM_ARG_*` kind
//! table are `alm-abi`'s — this module only mints and reads cells.

use std::ffi::CStr;
use std::ptr;

use super::*;

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_print(v: i128) {
    match any_tag(v) {
        ALM_ARG_INT => print!("{}", any_payload(v) as i64),
        ALM_ARG_FLOAT => print!("{}", f64::from_bits(any_payload(v))),
        ALM_ARG_BOOL => print!("{}", any_payload(v) != 0),
        ALM_ARG_STRING => {
            let p = ptr::with_exposed_provenance::<u8>(any_payload(v) as usize);
            if !p.is_null() {
                let bytes = unsafe { cstr_bytes(p) };
                print!("{}", String::from_utf8_lossy(bytes));
            }
        }
        _ => print!("{}", any_payload(v) as i64),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_eq(l: i128, r: i128) -> i32 {
    i32::from(l == r)
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_len(v: i128) -> i64 {
    match any_tag(v) {
        ALM_ARG_STRING => {
            let p = ptr::with_exposed_provenance::<u8>(any_payload(v) as usize);
            if p.is_null() {
                return 0;
            }
            unsafe { alm_str_len(p) }
        }
        k => alm_fatal!(
            "alm runtime error: alm_any_len: '#' demands a string cell, got kind {} ({})",
            k,
            arg_kind_short(k)
        ),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_from_int(v: i64) -> i128 {
    any_pack(ALM_ARG_INT, v as u64)
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_from_float(v: f64) -> i128 {
    any_pack(ALM_ARG_FLOAT, v.to_bits())
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_from_bool(v: bool) -> i128 {
    any_pack(ALM_ARG_BOOL, u64::from(v))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_any_from_str(p: *const u8) -> i128 {
    any_pack(ALM_ARG_STRING, p as u64)
}

pub(crate) unsafe fn any_of_word(w: &[u8]) -> i128 {
    match classify_word(w) {
        AnyWord::Int(v) => any_pack(ALM_ARG_INT, v as u64),
        AnyWord::Float(v) => any_pack(ALM_ARG_FLOAT, v.to_bits()),
        AnyWord::Bool(v) => any_pack(ALM_ARG_BOOL, u64::from(v)),
        AnyWord::Str => {
            let p = unsafe { alm_str_intern(w.as_ptr(), w.len()) };
            any_pack(ALM_ARG_STRING, p as u64)
        }
    }
}

#[inline]
pub(crate) unsafe fn cstr_bytes(p: *const u8) -> &'static [u8] {
    unsafe { CStr::from_ptr(p.cast()).to_bytes() }
}
