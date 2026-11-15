//! Y2 exploratory cases: adapters over a mutable iterator and closure shapes that the specification names (Zip,
//! Enumerate, step_by, take, skip over IterMut) or that the prover emission reaches (Enumerate over IterMut in
//! weights::Weights::materialize; `for x in &mut vec`; from_fn with a closure that writes a captured local, the shape
//! of opening::points_from_alphas before its rewrite). Emitted with Aeneas WITHOUT -abort-on-error so that one failing
//! shape does not hide the others; the outcome of each (translator error, Lean error, evaluation result) is recorded.
//! A tool record; nothing here is a proof.

fn w_enum_iter_mut(s: &mut [u32]) {
    for (i, x) in s.iter_mut().enumerate() {
        *x = *x * 10 + i as u32;
    }
}
pub fn x01_enumerate_iter_mut(x: [u32; 3]) -> [u64; 8] {
    let mut a = x;
    w_enum_iter_mut(&mut a);
    [a[0] as u64, a[1] as u64, a[2] as u64, 0, 0, 0, 0, 0]
}

fn w_zip_iter_mut(s: &mut [u32], t: &[u32]) {
    for (x, y) in s.iter_mut().zip(t.iter()) {
        *x += *y;
    }
}
pub fn x02_zip_iter_mut(x: [u32; 3], y: [u32; 3]) -> [u64; 8] {
    let mut a = x;
    w_zip_iter_mut(&mut a, &y);
    [a[0] as u64, a[1] as u64, a[2] as u64, 0, 0, 0, 0, 0]
}

fn w_step_by_iter_mut(s: &mut [u32]) {
    for x in s.iter_mut().step_by(2) {
        *x = 0;
    }
}
pub fn x03_step_by_iter_mut(x: [u32; 4]) -> [u64; 8] {
    let mut a = x;
    w_step_by_iter_mut(&mut a);
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, 0, 0, 0, 0]
}

fn w_take_iter_mut(s: &mut [u32]) {
    for x in s.iter_mut().take(2) {
        *x = 9;
    }
}
pub fn x04_take_iter_mut(x: [u32; 3]) -> [u64; 8] {
    let mut a = x;
    w_take_iter_mut(&mut a);
    [a[0] as u64, a[1] as u64, a[2] as u64, 0, 0, 0, 0, 0]
}

fn w_skip_iter_mut(s: &mut [u32]) {
    for x in s.iter_mut().skip(1) {
        *x = 8;
    }
}
pub fn x05_skip_iter_mut(x: [u32; 3]) -> [u64; 8] {
    let mut a = x;
    w_skip_iter_mut(&mut a);
    [a[0] as u64, a[1] as u64, a[2] as u64, 0, 0, 0, 0, 0]
}

fn w_mut_vec(v: &mut Vec<u32>) {
    for x in v {
        *x += 5;
    }
}
pub fn x06_mut_vec_into_iter(x: [u32; 2]) -> [u64; 8] {
    let mut v = x.to_vec();
    w_mut_vec(&mut v);
    [v[0] as u64, v[1] as u64, 0, 0, 0, 0, 0, 0]
}

pub fn x07_from_fn_mut_capture(x: [u32; 3]) -> [u64; 8] {
    let mut carry = 1u32;
    let p: [u32; 3] = core::array::from_fn(|i| {
        let v = x[i] + carry;
        carry = carry * 2;
        v
    });
    [p[0] as u64, p[1] as u64, p[2] as u64, carry as u64, 0, 0, 0, 0]
}

fn w_chunks_exact_mut(s: &mut [u8]) {
    for c in s.chunks_exact_mut(2) {
        c[0] = c[1];
    }
}
pub fn x08_chunks_exact_mut(x: [u8; 4]) -> [u64; 8] {
    let mut a = x;
    w_chunks_exact_mut(&mut a);
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, 0, 0, 0, 0]
}

fn w_enum_vec_iter_mut(v: &mut Vec<u32>) {
    for (i, x) in v.iter_mut().enumerate() {
        *x += i as u32;
    }
}
pub fn x09_vec_iter_mut_enumerate(x: [u32; 3]) -> [u64; 8] {
    let mut v = x.to_vec();
    w_enum_vec_iter_mut(&mut v);
    [v[0] as u64, v[1] as u64, v[2] as u64, 0, 0, 0, 0, 0]
}

// IteratorSliceIter.next_back on a shared slice iterator held in a local (moved here from y2_pos: Aeneas
// "Unimplemented: found a loan and its corresponding borrow in the same region abstraction", run r1).
pub fn x10_slice_iter_next_back(x: [u32; 3]) -> [u64; 8] {
    let mut it = x.iter();
    let a = match it.next_back() {
        Some(v) => *v as u64,
        None => 0,
    };
    let b = match it.next() {
        Some(v) => *v as u64,
        None => 0,
    };
    let c = match it.next_back() {
        Some(v) => *v as u64,
        None => 0,
    };
    let d = match it.next_back() {
        Some(_) => 1,
        None => 2,
    };
    [a, b, c, d, 0, 0, 0, 0]
}

// The two-loop helper of run r2's e01 (moved here): Aeneas emits loop 0 returning only the back function, and the
// caller applies the slice's back function to it (Lean: application type mismatch).
#[derive(Clone, Copy)]
pub struct F(pub u32);
fn w_iter_mut_two(s: &mut [F], t: &mut [u32]) {
    for e in s.iter_mut() {
        e.0 += 1;
    }
    for e in t.iter_mut() {
        *e *= 3;
    }
}
pub fn x11_iter_mut_two_loops(x: [u32; 3]) -> [u64; 8] {
    let mut a = [F(x[0]), F(x[1]), F(x[2])];
    let mut b = x;
    w_iter_mut_two(&mut a, &mut b);
    [a[0].0 as u64, a[1].0 as u64, a[2].0 as u64, b[0] as u64, b[1] as u64, b[2] as u64, 0, 0]
}

// Zip over two shared iterators of local arrays (run r2's d08, moved here: Aeneas Unimplemented).
pub fn x12_zip_local(x: [u32; 3], y: [u32; 3]) -> [u64; 8] {
    let mut out = [0u64; 8];
    let mut i = 0usize;
    for (a, b) in x.iter().zip(y.iter()) {
        out[i] = (*a as u64) * 1000 + *b as u64;
        i += 1;
    }
    out
}

// A forward `for` loop over chunks_mut (IntoIterator::into_iter on ChunksMut, then ChunksMut::next).
fn w_chunks_mut(s: &mut [u8]) {
    for c in s.chunks_mut(2) {
        c[0] = c[1] + 1;
    }
}
pub fn x13_chunks_mut_forward(x: [u8; 6]) -> [u64; 8] {
    let mut a = x;
    w_chunks_mut(&mut a);
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, a[4] as u64, a[5] as u64, 0, 0]
}

// A std method that walks a mutable iterator itself: for_each with a writing closure.
fn w_for_each(s: &mut [u32]) {
    s.iter_mut().for_each(|x| *x += 5);
}
pub fn x14_for_each_iter_mut(x: [u32; 3]) -> [u64; 8] {
    let mut a = x;
    w_for_each(&mut a);
    [a[0] as u64, a[1] as u64, a[2] as u64, 0, 0, 0, 0, 0]
}

// position over a mutable iterator with a closure that writes before it tests.
fn w_position(s: &mut [u32]) -> usize {
    match s.iter_mut().position(|x| {
        *x += 1;
        *x > 3
    }) {
        Some(i) => i,
        None => 9,
    }
}
pub fn x15_position_iter_mut(x: [u32; 4]) -> [u64; 8] {
    let mut a = x;
    let k = w_position(&mut a);
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, k as u64, 0, 0, 0]
}

// A forward walk, no adaptor, of a generic iterator taken by value whose item is `&mut u32` (the privacy lead's
// x_fwd_generic shape, REVIEW.md H.3 of codex/pv-aspis-rev2b-20261112: "write dropped, no error and no warning", read
// from uncompiled text). Here: compiled and evaluated.
#[inline(never)]
fn helper_fwd_generic<'a, I: Iterator<Item = &'a mut u32>>(it: I) {
    for x in it {
        *x = 4007;
    }
}
pub fn x16_fwd_generic(x: [u32; 3]) -> [u64; 8] {
    let mut a = x;
    helper_fwd_generic(a.iter_mut());
    [a[0] as u64, a[1] as u64, a[2] as u64, 0, 0, 0, 0, 0]
}
