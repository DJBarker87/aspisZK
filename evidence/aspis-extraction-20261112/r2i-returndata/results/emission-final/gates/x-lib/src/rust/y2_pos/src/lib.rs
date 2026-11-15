//! Y2 positive cases: one small function per library definition of the translator's Lean library (Aeneas 0d21a9ec)
//! that the Aspis emissions reach and that takes or yields a mutable borrow. Each `pub fn` takes its input as
//! parameters (so that optimized MIR cannot fold it to a constant), writes through the library definition the way the
//! Aspis code does (same shape, a similar element type), and returns `[u64; 8]` so that the Rust result and the Lean
//! result compare as eight numbers. Helpers named `w_*` take the mutable borrow as a parameter, as the Aspis code does.
//! A tool record; nothing here is a proof.

// Element types shaped like the Aspis ones: M31 (a u32 newtype), CM31/QM31 (nested structs), WideExact (two QM31).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct F(pub u32);
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct C {
    pub a: F,
    pub b: F,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Q {
    pub c0: C,
    pub c1: C,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct W {
    pub c0: Q,
    pub c1: Q,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct S {
    pub salt: u32,
    pub tag: u8,
}

fn q(x: u32) -> Q {
    Q { c0: C { a: F(x), b: F(x + 1) }, c1: C { a: F(x + 2), b: F(x + 3) } }
}
fn qs(v: Q) -> u64 {
    // shift amounts typed u32, as in the Aspis rewrites (an i32 amount has no form in the library)
    ((v.c0.a.0 as u64) << 48u32) | ((v.c0.b.0 as u64) << 32u32) | ((v.c1.a.0 as u64) << 16u32) | (v.c1.b.0 as u64)
}

// ---------------------------------------------------------------- A. indexing
// Array.update: `a[i] = v` on an array (u32, and a struct element through a field path).
pub fn a01_array_update(x: [u32; 4]) -> [u64; 8] {
    let mut a = x;
    a[1] = 70;
    a[3] = a[0] + 5;
    let mut b = [F(x[0]), F(x[1]), F(x[2])];
    b[2] = F(900);
    b[0].0 = 800;
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, b[0].0 as u64, b[1].0 as u64, b[2].0 as u64, 0]
}

fn w_bump(e: &mut F, by: u32) {
    e.0 += by;
}
fn w_set_q(e: &mut Q, v: u32) {
    e.c1.a = F(v);
}
// Array.index_mut_usize: a borrowed array element written through `&mut a[i]` (passed to a helper, and directly).
pub fn a02_array_index_mut_usize(x: [u32; 3]) -> [u64; 8] {
    let mut a = [F(x[0]), F(x[1]), F(x[2])];
    w_bump(&mut a[1], 40);
    let e = &mut a[2];
    e.0 = 7;
    let mut qa = [q(x[0]), q(x[1])];
    w_set_q(&mut qa[1], 99);
    [a[0].0 as u64, a[1].0 as u64, a[2].0 as u64, qs(qa[0]), qs(qa[1]), 0, 0, 0]
}

fn w_row(r: &mut [u8; 3], v: u8) {
    r[1] = v;
}
// Nested arrays: `a[i][j] = v`, a row borrowed as `&mut a[i]` and written in a helper.
pub fn a03_array_nested(x: [u8; 6]) -> [u64; 8] {
    let mut a = [[x[0], x[1], x[2]], [x[3], x[4], x[5]]];
    a[1][2] = 50;
    w_row(&mut a[0], 60);
    let r = &mut a[1];
    r[0] = 70;
    [a[0][0] as u64, a[0][1] as u64, a[0][2] as u64, a[1][0] as u64, a[1][1] as u64, a[1][2] as u64, 0, 0]
}

fn w_tail(s: &mut [u8]) {
    s[0] = 33;
}
fn w_q_slice(s: &mut [Q]) {
    s[0].c0.a = F(77);
}
// core.array.Array.index_mut with the range forms of SliceIndex (Range, RangeTo, RangeFrom): `&mut a[i..j]` etc.
pub fn a04_array_range_index_mut(x: [u8; 6], y: [u32; 3]) -> [u64; 8] {
    let mut a = x;
    a[1..3].copy_from_slice(&[9, 8]);
    w_tail(&mut a[4..]);
    let h = &mut a[..1];
    h[0] = 1;
    let mut qa = [q(y[0]), q(y[1]), q(y[2])];
    w_q_slice(&mut qa[..2]);
    w_q_slice(&mut qa[2..]);
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, a[4] as u64, a[5] as u64, qs(qa[0]), qs(qa[2])]
}

fn w_slice_ranges(s: &mut [u8]) {
    s[1..3].copy_from_slice(&[21, 22]);
    let t = &mut s[3..];
    t[0] = 23;
    let h = &mut s[..1];
    h[0] = 24;
}
// core.slice.index.Slice.index_mut with Range / RangeFrom / RangeTo on a `&mut [u8]` parameter.
pub fn a05_slice_range_index_mut(x: [u8; 5]) -> [u64; 8] {
    let mut a = x;
    w_slice_ranges(&mut a);
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, a[4] as u64, 0, 0, 0]
}

fn w_slice_elems(s: &mut [u8], t: &mut [Q]) {
    s[0] = 3;
    s[1] += 2;
    let e = &mut s[2];
    *e = 7;
    t[1].c1.b = F(55);
    let r = &mut t[0];
    r.c0.b = F(66);
}
// Slice.update, Slice.index_mut_usize (and core.slice.index.Usize.index_mut) on slice parameters.
pub fn a06_slice_index_usize(x: [u8; 3], y: [u32; 2]) -> [u64; 8] {
    let mut a = x;
    let mut qa = [q(y[0]), q(y[1])];
    w_slice_elems(&mut a, &mut qa);
    [a[0] as u64, a[1] as u64, a[2] as u64, qs(qa[0]), qs(qa[1]), 0, 0, 0]
}

fn w_fill_slice(s: &mut [u8]) {
    s[0] = 11;
    s[2] = 12;
}
fn w_u64s(s: &mut [u64]) {
    s[1] = 1_000_000;
}
// Array.to_slice_mut: `a.as_mut_slice()` and the unsizing coercion `&mut a` -> `&mut [T]`.
pub fn a07_array_to_slice_mut(x: [u8; 3], y: [u64; 2]) -> [u64; 8] {
    let mut a = x;
    w_fill_slice(&mut a);
    let mut b = y;
    let s = b.as_mut_slice();
    s[0] = 5;
    w_u64s(b.as_mut_slice());
    [a[0] as u64, a[1] as u64, a[2] as u64, b[0], b[1], 0, 0, 0]
}

// Array.Insts.CoreConvertAsMutSlice.as_mut: `<[T; N] as AsMut<[T]>>::as_mut`.
pub fn a08_array_as_mut(x: [u8; 3]) -> [u64; 8] {
    let mut a = x;
    let s: &mut [u8] = a.as_mut();
    s[1] = 44;
    [a[0] as u64, a[1] as u64, a[2] as u64, 0, 0, 0, 0, 0]
}

fn w_try_from(s: &mut [u8]) -> u64 {
    match <&mut [u8; 2]>::try_from(&mut s[1..3]) {
        Ok(r) => {
            r[0] = 91;
            r[1] = 92;
            1
        }
        Err(_) => 2,
    }
}
// core.array.TryFromMutArraySlice.try_from: `<&mut [T; N]>::try_from(&mut [T])`, then a write through the array.
pub fn a09_try_from_mut(x: [u8; 4]) -> [u64; 8] {
    let mut a = x;
    let k = w_try_from(&mut a);
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, k, 0, 0, 0]
}

fn w_vec_slice(s: &mut [F]) {
    s[2].0 = 9;
}
// alloc.vec.Vec.index_mut (usize and RangeFull), alloc.vec.Vec.deref_mut (`&mut v` as `&mut [T]`).
pub fn a10_vec_index_mut_deref_mut(x: [u32; 3], y: [u64; 2]) -> [u64; 8] {
    let mut v = [F(x[0]), F(x[1]), F(x[2])].to_vec();
    v[1] = F(5);
    let e = &mut v[0];
    e.0 += 1;
    w_vec_slice(&mut v);
    let mut u = y.to_vec();
    let all = &mut u[..];
    all[0] = 3;
    [v[0].0 as u64, v[1].0 as u64, v[2].0 as u64, u[0], u[1], 0, 0, 0]
}

fn w_split(s: &mut [u32]) {
    let (l, r) = s.split_at_mut(2);
    l[1] = 5;
    r[0] = 6;
    r[1] += l[0];
}
// core.slice.Slice.split_at_mut.
pub fn a11_split_at_mut(x: [u32; 4]) -> [u64; 8] {
    let mut a = x;
    w_split(&mut a);
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, 0, 0, 0, 0]
}

fn w_acc(acc: &mut [u64; 416], v: u64) {
    acc[0] = v;
    acc[415] += v;
    for i in 1..4 {
        acc[i] = acc[i - 1] + 1;
    }
}
// The verifier's base_lanes_tight shape (one_tx.rs 483-490 at 0e08c52c3ca): a Vec<u64> of 416, `(&mut acc[..])
// .try_into()` to `&mut [u64; 416]` (core.array.TryFromMutArraySlice.try_from with N = 416, through Vec.index_mut with
// RangeFull), the array reference passed to a helper that writes through it; the writes must land in the Vec.
pub fn a12_try_into_u64_416(x: [u64; 2]) -> [u64; 8] {
    let mut v = [x[0]; 416].to_vec();
    {
        let acc: &mut [u64; 416] = match (&mut v[..]).try_into() {
            Ok(array) => array,
            Err(_) => return [0, 0, 0, 0, 0, 0, 0, 1],
        };
        w_acc(acc, x[1]);
    }
    [v.len() as u64, v[0], v[1], v[2], v[3], v[4], v[414], v[415]]
}

// ---------------------------------------------------------------- B. slice methods
fn w_copy(dst: &mut [u8], src: &[u8]) {
    dst[1..3].copy_from_slice(&src[..2]);
}
fn w_copy_q(dst: &mut [Q], src: &[Q]) {
    dst.copy_from_slice(src);
}
// core.slice.Slice.copy_from_slice (u8 sub-slice, and a whole slice of structs).
pub fn b01_copy_from_slice(x: [u8; 4], y: [u8; 2], z: [u32; 2]) -> [u64; 8] {
    let mut a = x;
    w_copy(&mut a, &y);
    let mut d = [q(0), q(0)];
    let s = [q(z[0]), q(z[1])];
    w_copy_q(&mut d, &s);
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, qs(d[0]), qs(d[1]), 0, 0]
}

fn w_fill(s: &mut [u8], t: &mut [u64]) {
    s[1..].fill(7);
    t.fill(0);
}
// core.slice.Slice.fill (u8 and u64).
pub fn b02_fill(x: [u8; 3], y: [u64; 2]) -> [u64; 8] {
    let mut a = x;
    let mut b = y;
    w_fill(&mut a, &mut b);
    [a[0] as u64, a[1] as u64, a[2] as u64, b[0], b[1], 0, 0, 0]
}

fn w_swap(s: &mut [u32], t: &mut [Vec<u32>]) {
    s.swap(0, 3);
    t.swap(0, 1);
}
// core.slice.Slice.swap (u32, and a slice of Vec<u32> as in the prover).
pub fn b03_swap(x: [u32; 4]) -> [u64; 8] {
    let mut a = x;
    let mut t = [[x[0]].to_vec(), [x[1], x[2]].to_vec()];
    w_swap(&mut a, &mut t);
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, t[0].len() as u64, t[1].len() as u64, t[0][0] as u64, t[1][0] as u64]
}

// ---------------------------------------------------------------- C. Vec methods taking &mut self
fn w_push(v: &mut Vec<u32>, w: &mut Vec<F>, r: &mut Vec<[u8; 2]>, x: u32) {
    v.push(x);
    w.push(F(x + 1));
    r.push([1, 2]);
}
// alloc.vec.Vec.push (u32, a struct, an array element).
pub fn c01_vec_push(x: [u32; 2]) -> [u64; 8] {
    let mut v = [x[0]].to_vec();
    let mut w: Vec<F> = Vec::new();
    let mut r: Vec<[u8; 2]> = Vec::new();
    w_push(&mut v, &mut w, &mut r, x[1]);
    [v.len() as u64, v[0] as u64, v[1] as u64, w.len() as u64, w[0].0 as u64, r.len() as u64, r[0][1] as u64, 0]
}

// alloc.vec.Vec.extend_from_slice.
pub fn c02_vec_extend_from_slice(x: [u8; 2], y: [u8; 3]) -> [u64; 8] {
    let mut v = x.to_vec();
    v.extend_from_slice(&y);
    v.extend_from_slice(&y[1..]);
    [v.len() as u64, v[0] as u64, v[2] as u64, v[4] as u64, v[5] as u64, v[6] as u64, 0, 0]
}

// alloc.vec.Vec.resize (grow, then shrink).
pub fn c03_vec_resize(x: [u8; 2]) -> [u64; 8] {
    let mut v = x.to_vec();
    v.resize(4, 9);
    let a = v.len() as u64;
    let b = v[3] as u64;
    v.resize(1, 0);
    [a, b, v.len() as u64, v[0] as u64, 0, 0, 0, 0]
}

// alloc.vec.Vec.insert: in the middle, and at index == len (allowed in Rust; the prover's sorted_unique_indices
// inserts at `at == out.len()`).
pub fn c04_vec_insert(x: [u32; 2]) -> [u64; 8] {
    let mut v = x.to_vec();
    v.insert(1, 50);
    let n = v.len();
    v.insert(n, 60);
    [v.len() as u64, v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, 0, 0, 0]
}

// alloc.vec.Vec.insert at index 0 of an empty vector (the first insertion of sorted_unique_indices).
pub fn c05_vec_insert_empty(x: [u32; 1]) -> [u64; 8] {
    let mut v: Vec<u32> = Vec::new();
    v.insert(0, x[0]);
    [v.len() as u64, v[0] as u64, 0, 0, 0, 0, 0, 0]
}

// ---------------------------------------------------------------- D. iterators that take &mut self (state only)
// core.iter.range.IteratorRange.next.
pub fn d01_range_next(x: [u32; 1]) -> [u64; 8] {
    let mut a = [0u32; 4];
    for i in 0..4 {
        a[i] = x[0] * (i as u32) + 1;
    }
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, 0, 0, 0, 0]
}

// RangeInclusive next.
pub fn d02_range_inclusive_next(x: [u32; 4]) -> [u64; 8] {
    let mut a = x;
    for i in 1..=3 {
        a[i] += 10;
    }
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, 0, 0, 0, 0]
}

// core.iter.adapters.step_by.IteratorStepBy.next (and skipN) over a Range.
pub fn d03_step_by_next(x: [u32; 7]) -> [u64; 8] {
    let mut a = x;
    for i in (0..7).step_by(3) {
        a[i] = 100 + i as u32;
    }
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, a[4] as u64, a[5] as u64, a[6] as u64, 0]
}

// IteratorEnumerate.next over a slice Iter and over ChunksExact; IteratorChunksExact.next; IteratorSliceIter.next.
pub fn d04_enumerate_chunks_exact(x: [u8; 6]) -> [u64; 8] {
    let mut out = [0u64; 8];
    for (i, b) in x.iter().enumerate() {
        if i < 3 {
            out[i] = *b as u64 + i as u64;
        }
    }
    for (i, c) in x.chunks_exact(2).enumerate() {
        out[3 + i] = c[0] as u64 * 256 + c[1] as u64;
    }
    let mut n = 0u64;
    for c in x[1..].chunks_exact(2) {
        n += c[1] as u64;
    }
    out[6] = n;
    let mut s = 0u64;
    for b in x.iter() {
        s = s * 3 + *b as u64;
    }
    out[7] = s;
    out
}

// Rev<Range>.next (core.iter.adapters.rev ... next with Range next_back), as in the prover's probe::points.
pub fn d05_rev_range(x: [u32; 4]) -> [u64; 8] {
    let mut a = x;
    let mut k = 1u32;
    for i in (0..4).rev() {
        a[i] = a[i] * 10 + k;
        k += 1;
    }
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, 0, 0, 0, 0]
}

// alloc.vec.into_iter.IteratorIntoIter.next: `for x in v` consuming a Vec.
pub fn d07_vec_into_iter(x: [u32; 3]) -> [u64; 8] {
    let v = x.to_vec();
    let mut out = [0u64; 8];
    let mut i = 0usize;
    for e in v {
        out[i] = e as u64 * 2;
        i += 1;
    }
    out[7] = i as u64;
    out
}

fn w_zip(x: &[u32], y: &[u32], out: &mut [u64; 8]) {
    let mut i = 0usize;
    for (a, b) in x.iter().zip(y.iter()) {
        out[i] = (*a as u64) * 1000 + *b as u64;
        i += 1;
    }
}
// Zip.next over two shared slice iterators, the slices passed as parameters (the shape on local arrays of run r2 is
// exploratory case x12: Aeneas Unimplemented).
pub fn d08_zip_shared(x: [u32; 3], y: [u32; 3]) -> [u64; 8] {
    let mut out = [0u64; 8];
    w_zip(&x, &y, &mut out);
    out
}

// ---------------------------------------------------------------- E. mutable iterators (prover)
fn w_iter_mut_u32(t: &mut [u32]) {
    for e in t.iter_mut() {
        *e *= 3;
    }
}
// core.slice.Slice.iter_mut + core.slice.iter.IteratorIterMut.next, u32 elements (one loop per function: the
// two-loop helper of run r2 is exploratory case x11).
pub fn e01_iter_mut_u32(x: [u32; 3]) -> [u64; 8] {
    let mut b = x;
    w_iter_mut_u32(&mut b);
    [b[0] as u64, b[1] as u64, b[2] as u64, 0, 0, 0, 0, 0]
}

fn w_iter_mut_f(s: &mut [F]) {
    for e in s.iter_mut() {
        e.0 += 1;
    }
}
// The same over a struct element (M31-like newtype).
pub fn e03_iter_mut_struct(x: [u32; 3]) -> [u64; 8] {
    let mut a = [F(x[0]), F(x[1]), F(x[2])];
    w_iter_mut_f(&mut a);
    [a[0].0 as u64, a[1].0 as u64, a[2].0 as u64, 0, 0, 0, 0, 0]
}

fn w_mut_array_q(a: &mut [Q; 2]) {
    for e in a {
        e.c0.a = F(e.c0.a.0 + 100);
    }
}
// MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter: `for e in &mut array` (QM31-like element).
pub fn e02_mut_array_into_iter(x: [u32; 2]) -> [u64; 8] {
    let mut a = [q(x[0]), q(x[1])];
    w_mut_array_q(&mut a);
    [qs(a[0]), qs(a[1]), 0, 0, 0, 0, 0, 0]
}

fn w_mut_array_u32(b: &mut [u32; 3]) {
    for e in b {
        *e += 7;
    }
}
// The same over u32 elements.
pub fn e04_mut_array_into_iter_u32(x: [u32; 3]) -> [u64; 8] {
    let mut b = x;
    w_mut_array_u32(&mut b);
    [b[0] as u64, b[1] as u64, b[2] as u64, 0, 0, 0, 0, 0]
}

// ---------------------------------------------------------------- F. Option::take
fn w_take(o: &mut Option<S>) -> Option<S> {
    o.take()
}
// core.option.Option.take.
pub fn f01_option_take(x: [u32; 1]) -> [u64; 8] {
    let mut o = Some(S { salt: x[0], tag: 3 });
    let t = w_take(&mut o);
    let t2 = w_take(&mut o);
    let a = match t {
        Some(s) => s.salt as u64 + s.tag as u64,
        None => 0,
    };
    [a, o.is_some() as u64, t2.is_some() as u64, 0, 0, 0, 0, 0]
}

// ---------------------------------------------------------------- G. closures (FnMut state threaded by the library)
// core.array.from_fn with a stateless closure (the verifier's shape) and with a closure that mutates the state it
// owns (moved in).
pub fn g01_from_fn(x: [u32; 4]) -> [u64; 8] {
    let a: [u32; 4] = core::array::from_fn(|i| x[3 - i] * 2);
    let mut c = 0u32;
    let b: [u32; 3] = core::array::from_fn(move |i| {
        c += 1;
        c * 10 + i as u32
    });
    [a[0] as u64, a[1] as u64, a[2] as u64, a[3] as u64, b[0] as u64, b[1] as u64, b[2] as u64, 0]
}

// take_while (TakeWhile.next with an FnMut predicate) over a shared slice iterator.
pub fn g02_take_while(x: [u32; 5]) -> [u64; 8] {
    let mut s = 0u64;
    let mut n = 0u64;
    for v in x.iter().take_while(|v| **v < 5) {
        s += *v as u64;
        n += 1;
    }
    [s, n, 0, 0, 0, 0, 0, 0]
}
