//! Y2 negative control: a shape that this tool pair (Charon 454586e9, Aeneas 0d21a9ec) is known to translate with the
//! write lost and exit 0 (the privacy lead's control2 `r_rev_iter_mut`, REVIEW.md section G of
//! codex/pv-aspis-rev2b-20261112). The same method as the positive cases is run on it: the Lean result must differ
//! from the Rust result. A tool record; nothing here is a proof.

fn w_rev_iter_mut(a: &mut [u32]) {
    let mut k = 1u32;
    for x in a.iter_mut().rev() {
        *x = 1000 + k;
        k += 1;
    }
}
// Rev<IterMut>: the write `*x = ..` is dropped by the translation.
pub fn n01_rev_iter_mut(x: [u32; 3]) -> [u64; 8] {
    let mut a = x;
    w_rev_iter_mut(&mut a);
    [a[0] as u64, a[1] as u64, a[2] as u64, 0, 0, 0, 0, 0]
}

// The same shape without the write (control of the control): the Lean result must equal the Rust result.
pub fn n02_rev_iter_mut_count(x: [u32; 3]) -> [u64; 8] {
    let mut a = x;
    let mut n = 0u64;
    for _ in a.iter_mut().rev() {
        n += 1;
    }
    [a[0] as u64, a[1] as u64, a[2] as u64, n, 0, 0, 0, 0]
}

// Cell::set: the privacy lead's `c_cell_set` shape (section 3 of ASPIS-PIN-RULES: lost with exit 0). The write goes
// through a shared reference; the emitted call returns Unit and no new cell, so the write cannot reach the caller.
fn w_cell_set(c: &core::cell::Cell<u32>, v: u32) {
    c.set(v);
}
pub fn n03_cell_set(x: [u32; 1]) -> [u64; 8] {
    let c = core::cell::Cell::new(x[0]);
    w_cell_set(&c, 3003);
    [c.get() as u64, 0, 0, 0, 0, 0, 0, 0]
}

// The same cell without the write (control of the control): the Lean result must equal the Rust result.
pub fn n04_cell_no_set(x: [u32; 1]) -> [u64; 8] {
    let c = core::cell::Cell::new(x[0]);
    [c.get() as u64, 0, 0, 0, 0, 0, 0, 0]
}
