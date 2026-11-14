// Standalone harness (std only). Copies write_range_fits_v1 and root_page_append_one_v1 verbatim from
// 4dceeaab48e / history.rs and compares with the old boundary body `data[start..end].copy_from_slice(bytes)`.
use std::cell::RefCell;
use std::panic::{catch_unwind, AssertUnwindSafe};

#[inline(never)]
fn write_range_fits_v1(data_len: usize, start: usize, end: usize, bytes_len: usize) -> bool {
    start <= end && end - start == bytes_len && end <= data_len
}
// old boundary body (account_write.rs), minus the borrow
#[inline(never)]
fn old_write(data: &mut [u8], start: usize, end: usize, bytes: &[u8]) { data[start..end].copy_from_slice(bytes); }

struct App { root_start: usize, root_end: usize, filled_start: usize, filled_end: usize, filled_bytes: [u8;2] }
#[inline(never)]
fn root_page_append_one_v1(filled: u16) -> App {
    let root_start = 64 + usize::from(filled) * 32;
    App { root_start, root_end: root_start + 32, filled_start: 56, filled_end: 58, filled_bytes: (filled + 1).to_le_bytes() }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    // 1. range check vs old boundary panic condition, small grid plus extremes
    let vals: Vec<usize> = (0..12).chain([usize::MAX-2, usize::MAX-1, usize::MAX, usize::MAX/2, 1<<32, (1<<32)-1]).collect();
    let mut n = 0u64; let mut bad = 0u64;
    for &dl in vals.iter().filter(|&&v| v < 4096) {
        let mut data = vec![0u8; dl];
        for &s in &vals { for &e in &vals { for bl in (0..12).chain([usize::MAX]).collect::<Vec<_>>() {
            // bytes of length bl only when materialisable
            if bl > 64 { continue; }
            let bytes = vec![7u8; bl];
            let panics = catch_unwind(AssertUnwindSafe(|| old_write(&mut data, s, e, &bytes))).is_err();
            let fits = write_range_fits_v1(dl, s, e, bl);
            n += 1; if panics == fits { bad += 1; println!("MISMATCH dl={dl} s={s} e={e} bl={bl} panics={panics} fits={fits}"); }
        }}}
    }
    println!("grid: {n} cases, {bad} mismatches");
    // 2. page append over every u16 `filled` (page = 8256 bytes)
    let mut bad2 = 0u32; let mut first_unfit = None;
    for f in 0..=u16::MAX {
        let r = catch_unwind(|| root_page_append_one_v1(f));
        match r {
            Err(_) => { println!("root_page_append_one_v1 panics at filled={f} (overflow checks on)"); }
            Ok(a) => {
                let fits = write_range_fits_v1(8256, a.root_start, a.root_end, 32) && write_range_fits_v1(8256, a.filled_start, a.filled_end, a.filled_bytes.len());
                if fits != (f <= 255) { bad2 += 1; }
                if !fits && first_unfit.is_none() { first_unfit = Some(f); }
            }
        }
    }
    println!("page: mismatches against (filled<=255): {bad2}; first filled that does not fit: {:?}", first_unfit);
    // 3. data_len on a RefCell with an outstanding mutable borrow panics (SDK: data_len = self.data.borrow().len())
    let c = RefCell::new(vec![0u8; 4]);
    let _m = c.try_borrow_mut().unwrap();
    println!("data_len-like borrow() while mutably borrowed panics: {}", catch_unwind(AssertUnwindSafe(|| c.borrow().len())).is_err());
    println!("try_borrow_mut while mutably borrowed is Err (boundary returns AccountBorrowFailed): {}", c.try_borrow_mut().is_err());
}
