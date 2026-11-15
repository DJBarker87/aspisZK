//! Y1 planted crate for gate (ix), the dropped-give-back catch-all on the emitted Lean.
//! Every function writes its own constant (1xx, 2xx, 3xx, 4xx), so that a kept write can be found in the emitted
//! Lean by its constant. p* = shapes expected to lose the write (privacy lead's five, the reversed IterMut, the Box
//! copy forms); x* = further write shapes of the X7 plant crate (i3, i4, i7, s1, s3 to s13), outcome to be read;
//! c* = controls where the write is kept, or is to a value that is dead in Rust as well (c6).
//! Mapping to the X7 plant crate (fv_emit_plant/lib): p1 = i1, p2 = i2, p3 = i5, p4b = i6, p5 = s2, p6 = s6,
//! x3 = i3, x4 = i4, x7 = i7, s1/s3..s13 keep their numbers. p4 is the privacy lead's split form (control2).
#![allow(clippy::all)]
use core::cell::{Cell, RefCell, UnsafeCell};

// ---------------------------------------------------------------- reversed mutable iteration
/// The reversed IterMut, direct.
pub fn p1_iter_mut_rev(a: &mut [u32]) { for x in a.iter_mut().rev() { *x = 101; } }
/// The same over an array (control2 r_rev_iter_mut).
pub fn p1b_iter_mut_rev_array(a: &mut [u32; 8]) { for x in a.iter_mut().rev() { *x = 111; } }
/// Privacy shape 1: `(&mut *a).into_iter().rev()`.
pub fn p2_into_iter_rev(a: &mut [u32]) { for x in (&mut *a).into_iter().rev() { *x = 102; } }
/// Privacy shape 2: `rev()` on an IterMut returned by a helper.
pub fn p3_helper(a: &mut [u32]) -> core::slice::IterMut<'_, u32> { a.iter_mut() }
pub fn p3_helper_rev(a: &mut [u32]) { for x in p3_helper(a).rev() { *x = 103; } }
/// Privacy shape 3: `iter_mut` and `rev` split across two functions (control2 form: the loop in the generic helper).
pub fn p4_helper(a: &mut [u32]) -> core::slice::IterMut<'_, u32> { a.iter_mut() }
#[inline(never)]
pub fn p4_rev<'a, I: DoubleEndedIterator<Item = &'a mut u32>>(it: I) { for x in it.rev() { *x = 104; } }
pub fn p4_split(a: &mut [u32]) { p4_rev(p4_helper(a)) }
/// Privacy shape 3, X7 form (i6): a generic `rev` helper, the loop in the caller.
pub fn p4b_rev_of<I: DoubleEndedIterator>(i: I) -> core::iter::Rev<I> { i.rev() }
pub fn p4b_split(a: &mut [u32]) { for x in p4b_rev_of(a.iter_mut()) { *x = 114; } }

// ---------------------------------------------------------------- cells
/// Privacy shape 4: `RefCell::replace`.
pub fn p5_refcell_replace(c: &RefCell<u32>) -> u32 { c.replace(105) }
/// Privacy shape 5: `Cell::set`.
pub fn p6_cell_set(c: &Cell<u32>) { c.set(106) }

// ---------------------------------------------------------------- Box (read from optimized MIR in the dependency form)
pub struct S { pub x: u32, pub ys: [u32; 3] }
pub struct Holder { pub k: u32, pub boxed: Box<S> }
pub fn bump(s: &mut S) { s.x = s.x.wrapping_add(107); }
/// pv-singles u2 n_mut: a mutable reborrow through the box passed to a callee.
pub fn p7_box_mut(b: &mut Box<S>) { bump(&mut **b) }
/// X1 n_set: a field write through the box.
pub fn p7b_box_set(b: &mut Box<S>, v: u32) { b.x = v.wrapping_add(117) }
/// A slice box.
pub fn p7c_box_slice(b: &mut Box<[u32]>) { b[0] = 127 }
/// A reference taken through the box, then written.
pub fn p7d_box_ref(b: &mut Box<S>) { let r: &mut S = &mut *b; r.ys[1] = 137; }
/// A box behind a struct field, reborrowed through the field (deref of a field of type Box).
pub fn p7e_field_box_mut(h: &mut Holder) { bump(&mut *h.boxed) }
/// A field write through a box behind a struct field.
pub fn p7f_field_box_set(h: &mut Holder) { h.boxed.ys[2] = 157; h.k = 1; }
/// A box behind a shared reference to a holder that is itself behind a mutable reference to a Vec.
pub fn p7g_vec_box(v: &mut Vec<Box<S>>) { if let Some(b) = v.get_mut(0) { b.x = 167; } }
/// The box behind a shared reference read, a write elsewhere (read-only copy: no write through the box).
pub fn p7h_box_read(b: &Box<S>, k: &mut u32) { *k = b.x.wrapping_add(177) }

// ---------------------------------------------------------------- further shapes of the X7 plant crate
pub fn x3_next_back(a: &mut [u32]) { let mut it = a.iter_mut(); while let Some(x) = it.next_back() { *x = 203; } }
pub fn x4_rchunks_mut(a: &mut [u32]) { for c in a.rchunks_mut(2) { c[0] = 204; } }
pub fn x7_chunks_mut_rev(a: &mut [u32]) { for c in a.chunks_mut(2).rev() { c[0] = 207; } }
pub fn s1_refcell_borrow_mut(c: &RefCell<u32>) { *c.borrow_mut() = 301; }
pub fn s3_refcell_replace_with(c: &RefCell<u32>) -> u32 { c.replace_with(|v| v.wrapping_add(303)) }
pub fn s4_refcell_swap(c: &RefCell<u32>, d: &RefCell<u32>) { c.swap(d) }
pub fn s5_refcell_take(c: &RefCell<u32>) -> u32 { c.take() }
pub fn s7_cell_replace(c: &Cell<u32>) -> u32 { c.replace(307) }
pub fn s8_cell_swap(c: &Cell<u32>, d: &Cell<u32>) { c.swap(d) }
pub fn s9_cell_take(c: &Cell<u32>) -> u32 { c.take() }
pub fn s10_unsafecell_get(c: &UnsafeCell<u32>) { unsafe { *c.get() = 310 } }
pub fn s11_ptr_write(p: *mut u32) { unsafe { core::ptr::write(p, 311) } }
pub fn s12_ptr_method_write(p: *mut u32) { unsafe { p.write(312) } }
pub fn s13_ptr_copy(src: *const u32, dst: *mut u32) { unsafe { core::ptr::copy_nonoverlapping(src, dst, 1) } }

// ---------------------------------------------------------------- controls: the write is kept
pub struct T2 { pub a: u32, pub arr: [u32; 4] }
pub struct S2 { pub n: u32, pub inner: T2 }
pub fn set_a(t: &mut T2, v: u32) { t.a = v }
pub fn c1_fwd_iter_mut(a: &mut [u32]) { for x in a.iter_mut() { *x = 401; } }
pub fn c2_index_mut(a: &mut [u32; 8], i: usize) { a[i] = 402 }
pub fn c3_subslice_copy(a: &mut [u8; 32], src: &[u8; 4]) { a[4..8].copy_from_slice(src) }
pub fn c4_field_helper(s: &mut S2) { set_a(&mut s.inner, 404) }
pub fn c5_chunks_mut_fwd(a: &mut [u32]) { for c in a.chunks_mut(2) { c[0] = 405; } }
/// A write to a local that is dead afterwards, in Rust as well: Aeneas may drop the give-back legitimately.
pub fn c6_dead_local(x: u32) -> u32 { let mut t = [0u32; 4]; let r = &mut t[1]; *r = x.wrapping_add(406); x }
pub fn c7_field_iter_mut(s: &mut S2) { for x in s.inner.arr.iter_mut() { *x = 407; } s.n = 1; }
pub fn c8_returned_borrow(a: &mut [u32; 8]) -> &mut u32 { &mut a[3] }
pub fn c9_use_returned_borrow(a: &mut [u32; 8]) { let r = c8_returned_borrow(a); *r = 409; }

// ---------------------------------------------------------------- second batch (lead, 15 November; privacy lead's
// section H, branch codex/pv-aspis-rev2b-20261112 d56f70c663e): a std method other than next/next_back that walks a
// mutable iterator itself, and a forward walk of a generic `I: Iterator<Item = &mut u32>` taken by value.
pub fn m1_nth_back(a: &mut [u32]) { let mut it = a.iter_mut(); if let Some(x) = it.nth_back(0) { *x = 501; } }
pub fn m2_rposition(a: &mut [u32]) -> Option<usize> { a.iter_mut().rposition(|x| { *x = 502; false }) }
pub fn m3_find(a: &mut [u32]) { if let Some(x) = a.iter_mut().find(|x| **x == 0) { *x = 503; } }
pub fn m4_position(a: &mut [u32]) -> Option<usize> { a.iter_mut().position(|x| { *x = 504; false }) }
pub fn m5_for_each(a: &mut [u32]) { a.iter_mut().for_each(|x| *x = 505) }
pub fn m6_rfold(a: &mut [u32]) { a.iter_mut().rfold((), |(), x| *x = 506) }
pub fn m7_last(a: &mut [u32]) { if let Some(x) = a.iter_mut().last() { *x = 507; } }
#[inline(never)]
pub fn m8_walk<'a, I: Iterator<Item = &'a mut u32>>(it: I) { for x in it { *x = 508; } }
pub fn m8_generic_fwd(a: &mut [u32]) { m8_walk(a.iter_mut()) }

// ---------------------------------------------------------------- third batch (lead, 15 November): rule E2's
// shared-only exemption. The callees are generic helpers of ext_y1_opaque, a crate outside the inspected prefix
// y1_plant (as core and std are outside aspis_), instantiated with T = &mut u32. Y1-ixe2-1 used the name
// y1_plant_opaque, inside the prefix; Charon 0.1.315 extracts these generic bodies, so the calls were exempt by the
// body rule and the plants did not test the shared-only rule. Renamed for Y1-ixe2-2.
/// Control: T only behind a shared reference, no mutable parameter: must be exempt.
pub fn m9_shared_generic(a: &mut u32) -> usize { let r = &a; ext_y1_opaque::peek(r) }
/// Positive: T by value: must not be exempt.
pub fn m10_byvalue_generic(a: &mut u32) -> usize { ext_y1_opaque::take_val(a) }
/// Positive: T behind a shared reference, but the callee has a mutable parameter: must not be exempt.
pub fn m11_shared_with_mut_param(a: &mut u32, b: &mut u32) -> usize { let r = &a; ext_y1_opaque::peek_and_poke(r, b) }
