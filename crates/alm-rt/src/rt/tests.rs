//! The unit pins: strkey/ownership/reclaim laws and the free_except
//! faces. Verbatim semantics from the pre-split single-file runtime.

use std::ptr;

use super::*;

#[cfg(test)]
mod strkey_tests {
    use super::*;

    /// The highest integer key inside the reserved `STR_KEY_TAG` slice
    /// (`[i64::MIN, -(1 << 62) - 1]`): integer ABI faces refuse it so
    /// integer writes can never alias `string_keys`.
    const REFUSED_STR_RANGE_KEY: i64 = -(1i64 << 62) - 1;

    #[test]
    fn refused_row_store_reclaims_the_child() {
        // The ownership contract: a store the destination refuses (a
        // `STR_KEY_TAG`-range integer key no-ops) must free the incoming
        // row -- static ownership already moved it into the store's
        // hands, so nobody else holds it. The row symbol itself is the
        // proof; the free poisons the child's header, which is race-free
        // proof against parallel tests (ALLOC_COUNT itself is
        // process-wide).
        assert!(is_str_key(REFUSED_STR_RANGE_KEY));
        let parent = unsafe { alm_tbl_new(8, 0x80) };
        let child = unsafe { alm_tbl_new(8, 0) };

        let slot: *const u8 = std::ptr::addr_of!(child).cast();
        unsafe { alm_tbl_set_row(parent, REFUSED_STR_RANGE_KEY, slot) };

        // The poison read is a real-allocator law: the header's memory
        // is freed, and the detector reads it only because the system
        // allocator recycles lazily. Under Miri a freed read is UB by
        // definition, so the interpreter proves the reclaim through the
        // laws around it (the refuse no-growth, the parent's exit free
        // without a second free of the child).
        #[cfg(not(miri))]
        assert_eq!(
            unsafe { std::ptr::addr_of!((*child).esize).read() },
            FREE_POISON_ESIZE,
            "the refused row is freed at the store"
        );
        assert_eq!(
            unsafe { alm_tbl_len(parent) },
            0,
            "the refuse path must not grow #t"
        );
        unsafe { alm_tbl_free(parent) };
    }

    #[test]
    fn refused_row_store_reclaims_without_the_header_bit() {
        // The row symbol carries the ownership proof, not the
        // destination's contains_tables bit: a row-housing parent the
        // header never flagged still reclaims its refused child.
        assert!(is_str_key(REFUSED_STR_RANGE_KEY));
        let parent = unsafe { alm_tbl_new(8, 0) };
        let child = unsafe { alm_tbl_new(8, 0) };

        let slot: *const u8 = std::ptr::addr_of!(child).cast();
        unsafe { alm_tbl_set_row(parent, REFUSED_STR_RANGE_KEY, slot) };

        // The poison read: real-allocator law (see the twin above).
        #[cfg(not(miri))]
        assert_eq!(
            unsafe { std::ptr::addr_of!((*child).esize).read() },
            FREE_POISON_ESIZE,
            "the refused row is freed with no header bit to consult"
        );
        unsafe { alm_tbl_free(parent) };
    }

    #[test]
    fn refused_handle_store_drops_even_when_the_bit_is_set() {
        // The twin face law: a pooled handle (an interned string or a
        // closure's creation env) is never owned by the destination,
        // so the handle symbol drops a refused store even into a
        // bit-set parent -- the old bit-consulted reclaim could have
        // freed a borrowed env as a table.
        assert!(is_str_key(REFUSED_STR_RANGE_KEY));
        let parent = unsafe { alm_tbl_new(8, 0x80) };
        let child = unsafe { alm_tbl_new(8, 0) };

        let slot: *const u8 = std::ptr::addr_of!(child).cast();
        unsafe { alm_tbl_set(parent, REFUSED_STR_RANGE_KEY, slot) };

        assert_ne!(
            unsafe { std::ptr::addr_of!((*child).esize).read() },
            FREE_POISON_ESIZE,
            "the refused handle is dropped, never freed as a table"
        );
        assert_eq!(
            unsafe { alm_tbl_len(parent) },
            0,
            "the refuse path must not grow #t"
        );
        unsafe { alm_tbl_free(parent) };
        unsafe { alm_tbl_free(child) };
    }

    #[test]
    fn replaced_row_store_reclaims_the_displaced_child() {
        // The replace law: a slot that already houses a table stores a
        // second one, so the displaced occupant is left with zero owners
        // the moment its last pointer is clobbered — set_core frees it
        // before the write, and the replacement rides the slot after.
        let parent = unsafe { alm_tbl_new(8, 0x80) };
        let first = unsafe { alm_tbl_new(8, 0) };
        let second = unsafe { alm_tbl_new(8, 0) };

        let a: *const u8 = std::ptr::addr_of!(first).cast();
        unsafe { alm_tbl_set_row(parent, 0, a) };
        let b: *const u8 = std::ptr::addr_of!(second).cast();
        unsafe { alm_tbl_set_row(parent, 0, b) };

        // The poison read on the displaced (freed) header: real-allocator
        // law (see refused_row_store_reclaims_the_child).
        #[cfg(not(miri))]
        assert_eq!(
            unsafe { std::ptr::addr_of!((*first).esize).read() },
            FREE_POISON_ESIZE,
            "the displaced row is freed at the store that displaces it"
        );
        assert_ne!(
            unsafe { std::ptr::addr_of!((*second).esize).read() },
            FREE_POISON_ESIZE,
            "the replacement rides the slot untouched"
        );
        assert_eq!(
            unsafe { alm_tbl_len(parent) },
            1,
            "a replace holds the border, never grows it"
        );
        // The slot's owner is the replacement now; the parent's exit
        // free walks its valid slot words and collects it.
        unsafe { alm_tbl_free(parent) };
    }

    #[test]
    fn overflow_parked_row_is_reclaimed_when_dense_grows_into_it() {
        // The park seam (probes/p22_overflow_park_dense_grow_leak.lua):
        // a store above `len + SPARSE_THRESHOLD` rides Branch 2 and parks
        // the row in the overflow map (which IS tbl.sparse_map --
        // dense_overflow_mut lazily allocates it) while tbl.mode stays Dense.
        // If tbl.len later grows so the SAME index flips into Branch 3's
        // dense envelope, the span word reads 0 (a parked index has never
        // had a span write) and the map entry drops. The bare remove used
        // to orphan the parked row behind the write's back; set_core now
        // feeds the removed lane through reclaim_displaced_child, the
        // same law the span word already obeys.
        let parent = unsafe { alm_tbl_new(8, 0x80) };
        let parked = unsafe { alm_tbl_new(8, 0) };
        let filler = unsafe { alm_tbl_new(8, 0) };
        let replacement = unsafe { alm_tbl_new(8, 0) };

        // Park: 100001 > 0 + SPARSE_THRESHOLD. The map allocates, the
        // border stretches to the parked index + 1, and the span stays
        // empty -- the park must never be a span write.
        let parked_lane: *const u8 = std::ptr::addr_of!(parked).cast();
        unsafe { alm_tbl_set_row(parent, 100_001, parked_lane) };
        assert_eq!(
            unsafe { (*parent).len },
            0,
            "the overflow park must not grow the span"
        );
        assert_eq!(unsafe { alm_tbl_len(parent) }, 100_002);
        assert!(unsafe { (*parent).dense_overflow() }.is_some());
        assert_eq!(
            unsafe { &*parent }
                .dense_overflow()
                .and_then(|m| m.get(&100_001))
                .copied(),
            Some(parked as usize as u128),
            "the row's lane lives in the overflow map"
        );

        // Grow the dense span past the seam: index 9 (<= 10 +
        // SPARSE_THRESHOLD) spands to len 10, so the next write to
        // 100001 (<= 10 + SPARSE_THRESHOLD) takes Branch 3.
        let filler_lane: *const u8 = std::ptr::addr_of!(filler).cast();
        unsafe { alm_tbl_set_row(parent, 9, filler_lane) };
        assert_eq!(unsafe { (*parent).len }, 10);
        assert_eq!(
            unsafe { &*parent }
                .dense_overflow()
                .and_then(|m| m.get(&100_001))
                .copied(),
            Some(parked as usize as u128),
            "the unrelated grow keeps the park parked"
        );

        // Branch 3 over the parked index: the span word was 0, the map
        // entry drops, and -- the fix -- the parked row frees before the
        // replacement takes the slot.
        let replacement_lane: *const u8 = std::ptr::addr_of!(replacement).cast();
        unsafe { alm_tbl_set_row(parent, 100_001, replacement_lane) };

        // The reclaim's poison read: real-allocator law (see
        // replaced_row_store_reclaims_the_displaced_child). Under Miri
        // the freed header is exhausted, and the zero-leak exit (the
        // interpreter's own detector) carries the proof: the parked row
        // is nobody's child anymore, so only the reclaim could have
        // collected it.
        #[cfg(not(miri))]
        assert_eq!(
            unsafe { std::ptr::addr_of!((*parked).esize).read() },
            FREE_POISON_ESIZE,
            "the parked row frees at the dense flip, not at the drop"
        );
        assert!(
            unsafe { &*parent }
                .dense_overflow()
                .and_then(|m| m.get(&100_001))
                .is_none()
        );
        assert_eq!(unsafe { (*parent).len }, 100_002);
        let lane = unsafe { ((*parent).data as *const u64).add(100_001).read() };
        assert_eq!(
            lane as usize, replacement as usize,
            "the replacement's lane is the span slot's answer"
        );
        unsafe {
            let mut got: u64 = 0;
            alm_tbl_get(parent, 100_001, ptr::addr_of_mut!(got).cast(), 8);
            assert_eq!(
                got as usize, replacement as usize,
                "the read face answers the replacement through the span"
            );
        };
        assert_ne!(
            unsafe { std::ptr::addr_of!((*replacement).esize).read() },
            FREE_POISON_ESIZE,
            "the replacement rides the slot untouched"
        );

        // The span's rows collect at the exit: the filler and the
        // replacement are the parent's valid slot words now.
        unsafe { alm_tbl_free(parent) };
    }

    #[test]
    fn row_store_self_replace_reclaims_nothing() {
        // Resetting a slot to its own row is not a replace: the old and
        // the new are the same table, and freeing the lane the incoming
        // store is about to house would clobber a live owner.
        let parent = unsafe { alm_tbl_new(8, 0x80) };
        let child = unsafe { alm_tbl_new(8, 0) };

        let slot: *const u8 = std::ptr::addr_of!(child).cast();
        unsafe { alm_tbl_set_row(parent, 0, slot) };
        let border = unsafe { alm_tbl_len(parent) };
        unsafe { alm_tbl_set_row(parent, 0, slot) };

        assert_ne!(
            unsafe { std::ptr::addr_of!((*child).esize).read() },
            FREE_POISON_ESIZE,
            "a self-replace holds the child, never frees it"
        );
        assert_eq!(
            unsafe { alm_tbl_len(parent) },
            border,
            "a self-replace rewrites one slot, nothing else"
        );
        unsafe { alm_tbl_free(parent) };
    }

    #[test]
    fn handle_replace_drops_the_displaced_row_as_before() {
        // The non-owned faces keep their recorded no-op-store law: a
        // pooled handle (interned string, closure env) is never owned
        // by the destination, so its replace drops the old cell without
        // the free — freeing could reach a borrowed env. The orphaning
        // that law implies for row slots is the static Row/Handle
        // split's problem to never mint, not the runtime's to guess.
        let parent = unsafe { alm_tbl_new(8, 0x80) };
        let child = unsafe { alm_tbl_new(8, 0) };

        let row: *const u8 = std::ptr::addr_of!(child).cast();
        unsafe { alm_tbl_set_row(parent, 0, row) };
        let word: u64 = 5;
        unsafe { alm_tbl_set(parent, 0, ptr::addr_of!(word).cast()) };

        assert_ne!(
            unsafe { std::ptr::addr_of!((*child).esize).read() },
            FREE_POISON_ESIZE,
            "the handle replace drops, never frees, the displaced row"
        );
        let word_slot = unsafe { (*parent).data } as *const u64;
        assert_eq!(
            unsafe { word_slot.read() },
            5,
            "the scalar landed in the displaced slot"
        );
        // The orphaned child is this test's own; free it directly. The
        // 5-word slot fails valid_slot_addr, so the parent's exit walk
        // skips it instead of freeing the scalar as a table.
        unsafe { alm_tbl_free(child) };
        unsafe { alm_tbl_free(parent) };
    }

    #[test]
    fn negative_keys_never_pollute_border() {
        for flags in [0u8, 1u8] {
            let t = unsafe { alm_tbl_new(std::mem::size_of::<i128>(), flags) };
            let key = str_key_of_bytes(b"health");

            unsafe { alm_tbl_set_any(t, 0, 41) };
            unsafe { alm_tbl_set_any(t, 1, 7) };
            unsafe { alm_tbl_set_any_skey(t, key, alm_any_pack(3, 0x1234)) };

            assert_eq!(
                unsafe { alm_tbl_len(t) },
                2,
                "record write must not touch #t"
            );
            assert_eq!(
                unsafe { alm_tbl_get_any_skey(t, key) },
                alm_any_pack(3, 0x1234)
            );
            assert_eq!(unsafe { alm_tbl_get_any(t, 0) }, 41);
            assert_eq!(unsafe { alm_tbl_get_any(t, 1) }, 7);
            assert_eq!(
                unsafe { alm_tbl_get_any_skey(t, str_key_of_bytes(b"missing")) },
                0
            );
            unsafe { alm_tbl_free(t) };
        }
    }

    #[test]
    fn str_range_integers_drop_through_the_int_faces() {
        let t = unsafe { alm_tbl_new(std::mem::size_of::<i128>(), 0) };
        let forged = str_key_of_bytes(b"health");
        assert!(is_str_key(forged));

        unsafe { alm_tbl_set_any(t, forged, alm_any_pack(3, 0x1234)) };
        assert_eq!(
            unsafe { alm_tbl_len(t) },
            0,
            "a forged str-range int must not grow #t"
        );
        assert_eq!(
            unsafe { alm_tbl_get_any_skey(t, str_key_of_bytes(b"health")) },
            0,
            "a forged str-range int must not create the record cell"
        );
        assert_eq!(
            unsafe { alm_tbl_get_any(t, forged) },
            0,
            "a forged str-range int reads the zero lane, not a cell"
        );
        unsafe { alm_tbl_free(t) };
    }

    #[test]
    fn interned_strings_carry_their_key_in_the_prefix() {
        let a = unsafe { alm_str_intern(b"player".as_ptr(), 6) };
        let b = unsafe { alm_str_intern(b"player".as_ptr(), 6) };
        assert_eq!(a, b, "intern dedup within the process pool");

        let key = unsafe { alm_str_key(a) };
        assert!(is_str_key(key), "pooled strings carry negative str keys");
        assert_eq!(key, str_key_of_bytes(b"player"), "prefix cache == derive");

        assert_eq!(unsafe { alm_str_len(a) }, 6);
        assert_eq!(unsafe { *a }, b'p');
    }

    #[test]
    fn key_derive_is_stable_and_disjoint_from_program_integers() {
        let k1 = str_key_of_bytes(b"health");
        let k2 = str_key_of_bytes(b"health");
        assert_eq!(k1, k2);
        assert_ne!(str_key_of_bytes(b"health"), str_key_of_bytes(b"wealth"));
        assert!(k1 < 0);
        assert!(is_str_key(k1));
        assert!(!is_str_key(-1) && !is_str_key(-42) && !is_str_key(5));
    }

    #[test]
    fn null_handle_keys_as_the_empty_string() {
        let empty = str_key_of_bytes(b"");
        assert_eq!(unsafe { alm_str_key(std::ptr::null()) }, empty);
        assert!(is_str_key(empty));
        let t = unsafe { alm_tbl_new(std::mem::size_of::<i128>(), 0) };
        unsafe { alm_tbl_set_any_skey(t, alm_str_key(std::ptr::null()), alm_any_pack(3, 0x1234)) };
        assert_eq!(
            unsafe { alm_tbl_get_any_skey(t, empty) },
            alm_any_pack(3, 0x1234),
            "a store through the null handle lands in t[\"\"], the empty string's own slot"
        );
        // A negative non-`STR_KEY_TAG` integer key (-1) lives in the
        // overflow map disjoint from both `EMPTY_STR_KEY` and slot 0,
        // without touching `#t`.
        unsafe { alm_tbl_set_any(t, -1, alm_any_pack(3, 0x5678)) };
        assert_eq!(
            unsafe { alm_tbl_len(t) },
            0,
            "a store through a negative index must not grow #t"
        );
        assert_eq!(
            unsafe { alm_tbl_get_any(t, -1) },
            alm_any_pack(3, 0x5678),
            "a non-STR_KEY_TAG negative integer key round-trips in the overflow map"
        );
        assert_eq!(
            unsafe { alm_tbl_get_any_skey(t, empty) },
            alm_any_pack(3, 0x1234),
            "negative integer key -1 must not alias the empty string key"
        );
        assert_eq!(
            unsafe { alm_tbl_get_any(t, 0) },
            0,
            "array slot 0 must stay untouched (answering 0 would alias it)"
        );
        unsafe { alm_tbl_free(t) };
    }

    #[test]
    fn negative_keys_store_and_read_in_dense_and_sparse_modes() {
        let min_non_str_neg: i64 = -(1i64 << 62);
        assert!(!is_str_key(min_non_str_neg));
        assert!(is_str_key(REFUSED_STR_RANGE_KEY));

        for flags in [0u8, TABLE_FLAG_SPARSE] {
            let expected_mode = if flags == TABLE_FLAG_SPARSE {
                TableMode::Sparse
            } else {
                TableMode::Dense
            };

            // u64 cells (esize 8)
            let t = unsafe { alm_tbl_new(8, flags) };
            for (k, v) in [(-1i64, 5u64), (-5, 99), (min_non_str_neg, 777)] {
                let cell = v;
                unsafe { alm_tbl_set(t, k, ptr::addr_of!(cell).cast()) };
            }
            // Boundary check: STR_KEY_TAG-range integer is refused and reads 0.
            let refused_val: u64 = 1234;
            unsafe { alm_tbl_set(t, REFUSED_STR_RANGE_KEY, ptr::addr_of!(refused_val).cast()) };

            assert_eq!(unsafe { (*t).mode }, expected_mode);
            assert_eq!(
                unsafe { (*t).len },
                0,
                "negative keys never grow dense span"
            );
            assert_eq!(unsafe { alm_tbl_len(t) }, 0, "negative keys never grow #t");

            for (k, want) in [
                (-1i64, 5u64),
                (-5, 99),
                (min_non_str_neg, 777),
                (REFUSED_STR_RANGE_KEY, 0),
            ] {
                let mut got: u64 = 0xDEAD;
                unsafe { alm_tbl_get(t, k, ptr::addr_of_mut!(got).cast(), 8) };
                assert_eq!(
                    got, want,
                    "u64 readback mismatch at key {k} (flags={flags})"
                );
            }
            unsafe { alm_tbl_free(t) };

            // u8 cells (esize 1)
            let tb = unsafe { alm_tbl_new(1, flags) };
            let b: u8 = 1;
            unsafe { alm_tbl_set(tb, -1, ptr::addr_of!(b)) };
            let mut got_b: u8 = 0;
            unsafe { alm_tbl_get(tb, -1, ptr::addr_of_mut!(got_b), 1) };
            assert_eq!(got_b, 1);
            assert_eq!(unsafe { (*tb).len }, 0);
            unsafe { alm_tbl_free(tb) };

            // u128 cells (esize 16 / Any)
            let ta = unsafe { alm_tbl_new(16, flags) };
            let payload = alm_any_pack(ALM_ARG_INT, 42);
            unsafe { alm_tbl_set_any(ta, -1, payload) };
            assert_eq!(unsafe { alm_tbl_get_any(ta, -1) }, payload);
            assert_eq!(unsafe { (*ta).len }, 0);
            unsafe { alm_tbl_free(ta) };
        }
    }

    #[test]
    fn negative_key_owned_row_stores_overwrites_and_frees_cleanly() {
        for base_flags in [0u8, TABLE_FLAG_SPARSE] {
            let parent = unsafe { alm_tbl_new(8, TABLE_FLAG_CONTAINS_TABLES | base_flags) };
            let first = unsafe { alm_tbl_new(8, 0) };
            let second = unsafe { alm_tbl_new(8, 0) };

            let first_val: u64 = 11;
            let second_val: u64 = 22;
            unsafe { alm_tbl_set(first, 0, ptr::addr_of!(first_val).cast()) };
            unsafe { alm_tbl_set(second, 0, ptr::addr_of!(second_val).cast()) };

            unsafe { alm_tbl_set_row(parent, -1, ptr::addr_of!(first).cast()) };
            assert_eq!(unsafe { alm_tbl_len(parent) }, 0);
            assert_eq!(unsafe { (*parent).len }, 0);

            let mut got_ptr: usize = 0;
            unsafe { alm_tbl_get(parent, -1, ptr::addr_of_mut!(got_ptr).cast(), 8) };
            assert_eq!(got_ptr, first as usize);

            // Overwriting -1 with a second OwnedRow reclaims `first` immediately.
            unsafe { alm_tbl_set_row(parent, -1, ptr::addr_of!(second).cast()) };
            #[cfg(not(miri))]
            assert_eq!(
                unsafe { std::ptr::addr_of!((*first).esize).read() },
                FREE_POISON_ESIZE,
                "overwritten OwnedRow at -1 must be reclaimed immediately"
            );
            assert_ne!(
                unsafe { std::ptr::addr_of!((*second).esize).read() },
                FREE_POISON_ESIZE
            );

            let mut got_ptr2: usize = 0;
            unsafe { alm_tbl_get(parent, -1, ptr::addr_of_mut!(got_ptr2).cast(), 8) };
            assert_eq!(got_ptr2, second as usize);

            // Freeing parent walks sparse_map and reclaims `second` cleanly.
            unsafe { alm_tbl_free(parent) };
            #[cfg(not(miri))]
            assert_eq!(
                unsafe { std::ptr::addr_of!((*second).esize).read() },
                FREE_POISON_ESIZE,
                "free_tbl must reclaim OwnedRow housed at -1 in sparse_map"
            );
        }
    }

    #[test]
    fn negative_keys_keep_border_and_len_isolated_across_policies() {
        unsafe fn put_u64(t: *mut AlmTable, i: i64, v: u64) {
            let cell = v;
            unsafe { alm_tbl_set(t, i, ptr::addr_of!(cell).cast()) };
        }
        unsafe fn get_u64(t: *mut AlmTable, i: i64) -> u64 {
            let mut out: u64 = 0;
            unsafe { alm_tbl_get(t, i, ptr::addr_of_mut!(out).cast(), 8) };
            out
        }

        // Reserve: t[-1] = 5 before and t[-5] = 9 after positive write t[0] = 10 -> #t == 1.
        for mode_flag in [0u8, TABLE_FLAG_SPARSE] {
            let t = unsafe { alm_tbl_new(8, mode_flag) };
            unsafe { put_u64(t, -1, 5) };
            assert_eq!(unsafe { alm_tbl_len(t) }, 0);
            assert_eq!(unsafe { (*t).len }, 0);
            unsafe { put_u64(t, 0, 10) };
            assert_eq!(unsafe { alm_tbl_len(t) }, 1);
            unsafe { put_u64(t, -5, 9) };
            assert_eq!(unsafe { alm_tbl_len(t) }, 1);
            assert_eq!(unsafe { get_u64(t, -1) }, 5);
            assert_eq!(unsafe { get_u64(t, 0) }, 10);
            assert_eq!(unsafe { get_u64(t, -5) }, 9);
            unsafe { alm_tbl_free(t) };
        }

        // RunBase1: t[-1] (user 0) before/after t[0] (user 1) -> #t == 1.
        for mode_flag in [0u8, TABLE_FLAG_SPARSE] {
            let t = unsafe { alm_tbl_new(8, TABLE_FLAG_LEN_RUN | TABLE_FLAG_BASE1 | mode_flag) };
            unsafe { put_u64(t, -1, 5) };
            assert_eq!(unsafe { alm_tbl_len(t) }, 0);
            unsafe { put_u64(t, 0, 10) };
            assert_eq!(unsafe { alm_tbl_len(t) }, 1);
            unsafe { put_u64(t, -2, 7) };
            assert_eq!(unsafe { alm_tbl_len(t) }, 1);
            assert_eq!(unsafe { get_u64(t, -1) }, 5);
            assert_eq!(unsafe { get_u64(t, 0) }, 10);
            assert_eq!(unsafe { get_u64(t, -2) }, 7);
            unsafe { alm_tbl_free(t) };
        }

        // RunBase0: t[-1] before/after t[0], t[1] -> #t == 1 (contiguous 1..1).
        for mode_flag in [0u8, TABLE_FLAG_SPARSE] {
            let t = unsafe { alm_tbl_new(8, TABLE_FLAG_LEN_RUN | mode_flag) };
            unsafe { put_u64(t, -1, 5) };
            assert_eq!(unsafe { alm_tbl_len(t) }, 0);
            unsafe { put_u64(t, 0, 10) };
            assert_eq!(unsafe { alm_tbl_len(t) }, 0);
            unsafe { put_u64(t, 1, 20) };
            assert_eq!(unsafe { alm_tbl_len(t) }, 1);
            unsafe { put_u64(t, -3, 8) };
            assert_eq!(unsafe { alm_tbl_len(t) }, 1);
            assert_eq!(unsafe { get_u64(t, -1) }, 5);
            assert_eq!(unsafe { get_u64(t, -3) }, 8);
            unsafe { alm_tbl_free(t) };
        }
    }

    #[test]
    fn absent_negative_key_reads_zero_without_indexing_data() {
        // 1. Fresh Dense table: data == null, sparse_map == null, len == 0.
        let t = unsafe { alm_tbl_new(8, 0) };
        let mut got: u64 = 0xCAFE;
        unsafe { alm_tbl_get(t, -1, ptr::addr_of_mut!(got).cast(), 8) };
        assert_eq!(got, 0);
        assert!(unsafe { (*t).data }.is_null());
        assert!(unsafe { (*t).sparse_map }.is_null());

        // 2. Dense table with populated span (len > 0) and null sparse_map.
        let pos: u64 = 42;
        unsafe { alm_tbl_set(t, 0, ptr::addr_of!(pos).cast()) };
        assert!(unsafe { (*t).len } > 0);
        got = 0xCAFE;
        unsafe { alm_tbl_get(t, -1, ptr::addr_of_mut!(got).cast(), 8) };
        assert_eq!(got, 0);
        got = 0xCAFE;
        unsafe { alm_tbl_get(t, -999, ptr::addr_of_mut!(got).cast(), 8) };
        assert_eq!(got, 0);

        // 3. Dense table with materialized sparse_map (-2 present, -1 absent).
        let other: u64 = 77;
        unsafe { alm_tbl_set(t, -2, ptr::addr_of!(other).cast()) };
        got = 0xCAFE;
        unsafe { alm_tbl_get(t, -1, ptr::addr_of_mut!(got).cast(), 8) };
        assert_eq!(got, 0);
        unsafe { alm_tbl_free(t) };

        // 4. Sparse table: absent negative key reads 0.
        let ts = unsafe { alm_tbl_new(8, TABLE_FLAG_SPARSE) };
        got = 0xCAFE;
        unsafe { alm_tbl_get(ts, -1, ptr::addr_of_mut!(got).cast(), 8) };
        assert_eq!(got, 0);
        unsafe { alm_tbl_free(ts) };
    }

    #[test]
    fn the_empty_string_interns_as_the_null_handle() {
        // The one-empty law, at every producing face: zero-length
        // interning answers the null handle — the Rust export, the C
        // pool beneath it, concat's product — so the literal "" and a
        // missing cell's zero lane are one value. Pointer equality is
        // all `==` ever does, and one value needs no normalization.
        assert_eq!(unsafe { alm_str_intern(b"".as_ptr(), 0) }, ptr::null());
        assert_eq!(
            unsafe { alm_str_concat(ptr::null(), ptr::null()) },
            ptr::null(),
            "concat of two empties is the one empty"
        );
        assert_eq!(
            unsafe { alm_str_key(ptr::null()) },
            EMPTY_STR_KEY,
            "the one empty keys as the empty string's own minted key"
        );
    }
}

#[cfg(test)]
mod free_except_tests {
    use super::*;

    // The keep faces behind every returned-table borrow: free_tbl
    // walks the parent's valid slot words and the keep set is the
    // exact-match veto at each recursion step. These seams carried
    // zero unit tests until W2 — the closure-over-rows corpus case
    // exercises them end to end; these pin the veto law at the seam.

    #[test]
    fn free_except_spares_the_kept_row_and_frees_the_rest() {
        let parent = unsafe { alm_tbl_new(8, 0x80) };
        let keep = unsafe { alm_tbl_new(8, 0) };
        let dropme = unsafe { alm_tbl_new(8, 0) };

        unsafe { alm_tbl_set_row(parent, 0, std::ptr::addr_of!(keep).cast()) };
        unsafe { alm_tbl_set_row(parent, 1, std::ptr::addr_of!(dropme).cast()) };
        assert_eq!(unsafe { alm_tbl_len(parent) }, 2);

        unsafe { alm_tbl_free_except(parent, keep) };

        // The unkept sibling died at the walk (real-allocator law; the
        // Miri stance is the strkey_tests poison note).
        #[cfg(not(miri))]
        assert_eq!(
            unsafe { std::ptr::addr_of!((*dropme).esize).read() },
            FREE_POISON_ESIZE,
            "the unkept row is reclaimed by the parent's walk"
        );
        // The kept row is alive and usable, then freeable clean — the
        // keep was a skip, not a mark: validate_header_before_free
        // must still pass on it.
        let word: u64 = 7;
        unsafe { alm_tbl_set(keep, 0, ptr::addr_of!(word).cast()) };
        let mut back: u64 = 0;
        unsafe { alm_tbl_get(keep, 0, ptr::addr_of_mut!(back).cast(), 8) };
        assert_eq!(back, 7, "the kept row survived the parent's free");
        unsafe { alm_tbl_free(keep) };
    }

    #[test]
    fn free_except_n_spares_every_kept_row() {
        let parent = unsafe { alm_tbl_new(8, 0x80) };
        let a = unsafe { alm_tbl_new(8, 0) };
        let b = unsafe { alm_tbl_new(8, 0) };
        let c = unsafe { alm_tbl_new(8, 0) };

        unsafe { alm_tbl_set_row(parent, 0, std::ptr::addr_of!(a).cast()) };
        unsafe { alm_tbl_set_row(parent, 1, std::ptr::addr_of!(b).cast()) };
        unsafe { alm_tbl_set_row(parent, 2, std::ptr::addr_of!(c).cast()) };

        let keeps = [a, c];
        unsafe { alm_tbl_free_except_n(parent, keeps.as_ptr(), keeps.len()) };

        #[cfg(not(miri))]
        assert_eq!(
            unsafe { std::ptr::addr_of!((*b).esize).read() },
            FREE_POISON_ESIZE,
            "only the listed rows are spared"
        );
        for (i, t) in [a, c].into_iter().enumerate() {
            let word = 10 + i as u64;
            unsafe { alm_tbl_set(t, 0, ptr::addr_of!(word).cast()) };
            let mut back: u64 = 0;
            unsafe { alm_tbl_get(t, 0, ptr::addr_of_mut!(back).cast(), 8) };
            assert_eq!(back, word, "kept row {i} survived the parent's free");
            unsafe { alm_tbl_free(t) };
        }
    }

    #[test]
    fn free_except_n_null_keeps_frees_everything() {
        // The null slice is the plain-free arm by contract: no veto,
        // every valid slot word reclaimed.
        let parent = unsafe { alm_tbl_new(8, 0x80) };
        let child = unsafe { alm_tbl_new(8, 0) };
        unsafe { alm_tbl_set_row(parent, 0, std::ptr::addr_of!(child).cast()) };

        unsafe { alm_tbl_free_except_n(parent, std::ptr::null(), 0) };

        #[cfg(not(miri))]
        assert_eq!(
            unsafe { std::ptr::addr_of!((*child).esize).read() },
            FREE_POISON_ESIZE,
            "a null keep list reclaims the whole subtree"
        );
    }
}

/// [len-run] The run law's border extension, pinned at the faces: an
/// in-order lua key extends the border by one, holes and re-stores
/// hold it still, and the Reserve law is untouched.
#[test]
fn run_law_border_extension_rules() {
    use crate::rt::{alm_tbl_border_set, alm_tbl_len, alm_tbl_new, alm_tbl_reserve, alm_tbl_set};
    use alm_abi::{TABLE_FLAG_BASE1, TABLE_FLAG_LEN_RUN};

    // A u64 cell through the byte-pointer face: the value's address
    // rides a local binding (addr_of! needs an lvalue).
    unsafe fn put_u64(t: *mut AlmTable, i: i64, v: u64) {
        let cell = v;
        unsafe { alm_tbl_set(t, i, ptr::addr_of!(cell).cast()) };
    }

    // Reserve (default, flags 0): every store stamps max(index + 1).
    let t = unsafe { alm_tbl_new(8, 0) };
    unsafe { put_u64(t, 0, 7) };
    unsafe { put_u64(t, 5, 7) };
    assert_eq!(unsafe { alm_tbl_len(t) }, 6, "Reserve stamps max(index+1)");
    unsafe { alm_tbl_free(t) };

    // RunBase1: in-order lua keys extend; holes and re-stores hold.
    let t = unsafe { alm_tbl_new(8, TABLE_FLAG_LEN_RUN | TABLE_FLAG_BASE1) };
    unsafe { put_u64(t, 0, 1) }; // lua 1 == border + 1 -> border 1
    unsafe { put_u64(t, 1, 2) }; // lua 2 -> border 2
    assert_eq!(unsafe { alm_tbl_len(t) }, 2);
    unsafe { put_u64(t, 1, 2) }; // re-store at the border: holds
    assert_eq!(unsafe { alm_tbl_len(t) }, 2, "a re-store never extends");
    unsafe { put_u64(t, 7, 9) }; // lua 8: a hole holds the border
    assert_eq!(unsafe { alm_tbl_len(t) }, 2, "a hole never extends");
    unsafe { put_u64(t, 2, 3) }; // lua 3 closes the hole
    assert_eq!(unsafe { alm_tbl_len(t) }, 3);
    unsafe { put_u64(t, -1, 0) }; // negative keys never stamp
    assert_eq!(unsafe { alm_tbl_len(t) }, 3);
    // Reserves stamp nothing under the run law.
    unsafe { alm_tbl_reserve(t, 500) };
    assert_eq!(
        unsafe { alm_tbl_len(t) },
        3,
        "a run-law reserve never stamps"
    );
    unsafe { alm_tbl_free(t) };

    // RunBase0: the lua key is the physical index.
    let t = unsafe { alm_tbl_new(8, TABLE_FLAG_LEN_RUN) };
    unsafe { put_u64(t, 0, 1) }; // lua 0: never extends
    assert_eq!(unsafe { alm_tbl_len(t) }, 0);
    unsafe { put_u64(t, 1, 2) }; // lua 1 == border + 1 -> border 1
    unsafe { put_u64(t, 2, 3) }; // -> border 2
    assert_eq!(unsafe { alm_tbl_len(t) }, 2);
    unsafe { alm_tbl_free(t) };

    // The ctor's positional stamp: monotone, one additive face.
    let t = unsafe { alm_tbl_new(8, TABLE_FLAG_LEN_RUN | TABLE_FLAG_BASE1) };
    unsafe { alm_tbl_border_set(t, 4) };
    unsafe { alm_tbl_border_set(t, 2) };
    assert_eq!(unsafe { alm_tbl_len(t) }, 4, "border_set is monotone");
    unsafe { alm_tbl_free(t) };
}

#[test]
fn skey_row_overwrite_reclaims_displaced_child() {
    let parent = unsafe { alm_tbl_new(8, TABLE_FLAG_CONTAINS_TABLES) };
    let first = unsafe { alm_tbl_new(8, 0) };
    let second = unsafe { alm_tbl_new(8, 0) };
    let key = str_key_of_bytes(b"x");

    let a: *const u8 = ptr::addr_of!(first).cast();
    unsafe { alm_tbl_set_row_skey(parent, key, a) };
    let b: *const u8 = ptr::addr_of!(second).cast();
    unsafe { alm_tbl_set_row_skey(parent, key, b) };

    #[cfg(not(miri))]
    assert_eq!(
        unsafe { ptr::addr_of!((*first).esize).read() },
        FREE_POISON_ESIZE,
        "displaced string-keyed row must be reclaimed on overwrite"
    );
    assert_ne!(
        unsafe { ptr::addr_of!((*second).esize).read() },
        FREE_POISON_ESIZE,
        "replacement string-keyed row must stay live"
    );
    let mut got: u64 = 0;
    unsafe { alm_tbl_get_skey(parent, key, ptr::addr_of_mut!(got).cast(), 8) };
    assert_eq!(got as usize, second as usize);
    unsafe { alm_tbl_free(parent) };
}

#[test]
fn skey_row_self_replace_reclaims_nothing() {
    let parent = unsafe { alm_tbl_new(8, TABLE_FLAG_CONTAINS_TABLES) };
    let child = unsafe { alm_tbl_new(8, 0) };
    let key = str_key_of_bytes(b"self");

    let slot: *const u8 = ptr::addr_of!(child).cast();
    unsafe { alm_tbl_set_row_skey(parent, key, slot) };
    unsafe { alm_tbl_set_row_skey(parent, key, slot) };

    assert_ne!(
        unsafe { ptr::addr_of!((*child).esize).read() },
        FREE_POISON_ESIZE,
        "self-replacing a string-keyed row must not free it"
    );
    unsafe { alm_tbl_free(parent) };
}

#[test]
fn skey_handle_overwrite_drops_displaced_row_without_free() {
    let parent = unsafe { alm_tbl_new(8, TABLE_FLAG_CONTAINS_TABLES) };
    let child = unsafe { alm_tbl_new(8, 0) };
    let key = str_key_of_bytes(b"env");

    let row: *const u8 = ptr::addr_of!(child).cast();
    unsafe { alm_tbl_set_row_skey(parent, key, row) };
    let word: u64 = 5;
    unsafe { alm_tbl_set_skey(parent, key, ptr::addr_of!(word).cast()) };

    assert_ne!(
        unsafe { ptr::addr_of!((*child).esize).read() },
        FREE_POISON_ESIZE,
        "handle skey store must drop without reclaiming borrowed cells"
    );
    unsafe { alm_tbl_free(child) };
    unsafe { alm_tbl_free(parent) };
}

#[test]
fn refused_null_row_store_is_safe() {
    let parent = unsafe { alm_tbl_new(8, TABLE_FLAG_CONTAINS_TABLES) };
    let null_row: u64 = 0;
    let refused_key: i64 = -(1i64 << 62) - 1;
    assert!(is_str_key(refused_key));
    unsafe { alm_tbl_set_row(parent, refused_key, ptr::addr_of!(null_row).cast()) };
    assert_eq!(unsafe { alm_tbl_len(parent) }, 0);
    unsafe { alm_tbl_free(parent) };
}

#[test]
fn stamp_border_does_not_overflow_at_i64_max() {
    unsafe fn put_u64(t: *mut AlmTable, i: i64, v: u64) {
        let cell = v;
        unsafe { alm_tbl_set(t, i, ptr::addr_of!(cell).cast()) };
    }

    // RunBase0 with border already at i64::MAX must not panic or wrap.
    let t0 = unsafe { alm_tbl_new(8, TABLE_FLAG_SPARSE | TABLE_FLAG_LEN_RUN) };
    unsafe { alm_tbl_border_set(t0, i64::MAX) };
    unsafe { put_u64(t0, i64::MAX, 1) };
    assert_eq!(unsafe { alm_tbl_len(t0) }, i64::MAX);
    unsafe { alm_tbl_free(t0) };

    // RunBase1 with border at i64::MAX must not panic or wrap; and at
    // border = i64::MAX - 1, physical index i64::MAX (lua = i64::MAX + 1)
    // must not saturate to i64::MAX and falsely extend the border.
    let t1 = unsafe { alm_tbl_new(8, TABLE_FLAG_SPARSE | TABLE_FLAG_LEN_RUN | TABLE_FLAG_BASE1) };
    unsafe { alm_tbl_border_set(t1, i64::MAX - 1) };
    unsafe { put_u64(t1, i64::MAX, 1) };
    assert_eq!(unsafe { alm_tbl_len(t1) }, i64::MAX - 1);
    unsafe { alm_tbl_border_set(t1, i64::MAX) };
    unsafe { put_u64(t1, i64::MAX, 2) };
    assert_eq!(unsafe { alm_tbl_len(t1) }, i64::MAX);
    unsafe { alm_tbl_free(t1) };
}

#[test]
fn valid_slot_addr_bounds_and_alignment() {
    assert!(!table::valid_slot_addr(0));
    assert!(!table::valid_slot_addr(5));
    assert!(!table::valid_slot_addr(0x0100_0008 + 1));
    #[cfg(not(miri))]
    assert!(!table::valid_slot_addr(0x0100_0000));
    assert!(table::valid_slot_addr(0x0100_0008));

    #[cfg(all(target_pointer_width = "64", target_arch = "x86_64"))]
    {
        // Both 4-level and LA57 user addresses pass; kernel and normal
        // finite f64 bit patterns (e.g. 1.0 = 0x3FF0_...) reject.
        assert!(table::valid_slot_addr(0x0000_7FFF_FFFF_FFF8));
        assert!(table::valid_slot_addr(0x0080_0000_0000_0000));
        assert!(table::valid_slot_addr(0x00FF_FFFF_FFFF_FFF8));
        assert!(!table::valid_slot_addr(0x0100_0000_0000_0000));
        assert!(!table::valid_slot_addr(1.0_f64.to_bits() as usize));
        assert!(!table::valid_slot_addr(0xFFFF_8000_0000_0000));
    }
    #[cfg(all(target_pointer_width = "64", target_arch = "aarch64"))]
    {
        // Upper 48-bit user VA and TBI-tagged user addresses pass;
        // TTBR1 kernel addresses (bit 55 set) and tagged small offsets reject.
        assert!(table::valid_slot_addr(0x0000_FFFF_FFFF_FFF8));
        assert!(table::valid_slot_addr(0xAB00_FFFF_1234_5678));
        assert!(!table::valid_slot_addr(0xAB00_0000_0000_0000));
        assert!(!table::valid_slot_addr(0xFFFF_8000_0000_0000));
    }
}

#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "caller esize mismatch")]
fn ptr_load_esize_mismatch_trips_debug_assert() {
    struct Guard(*mut AlmTable);
    impl Drop for Guard {
        fn drop(&mut self) {
            unsafe { alm_tbl_free(self.0) };
        }
    }
    let guard = Guard(unsafe { alm_tbl_new(16, 0) });
    let mut dst: u128 = 0;
    unsafe {
        table::ptr_load_lane::<u128>(
            guard.0,
            0,
            ptr::addr_of_mut!(dst).cast(),
            8,
            table::get_core::<u128>,
            "alm_tbl_get",
        )
    };
}
