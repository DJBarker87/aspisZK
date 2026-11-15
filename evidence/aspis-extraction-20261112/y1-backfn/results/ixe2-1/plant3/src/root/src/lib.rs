//! Y1 planted crate, dependency form: one wrapper per planted entry function, so that Charon reads y1_plant_lib
//! from optimized MIR (as it reads the Aspis library crates in the program emissions).
#![allow(clippy::all)]
use core::cell::{Cell, RefCell, UnsafeCell};
use y1_plant_lib::*;
pub fn r_p1_iter_mut_rev(a: &mut [u32]) { p1_iter_mut_rev(a) }
pub fn r_p1b_iter_mut_rev_array(a: &mut [u32; 8]) { p1b_iter_mut_rev_array(a) }
pub fn r_p2_into_iter_rev(a: &mut [u32]) { p2_into_iter_rev(a) }
pub fn r_p3_helper_rev(a: &mut [u32]) { p3_helper_rev(a) }
pub fn r_p4_split(a: &mut [u32]) { p4_split(a) }
pub fn r_p4b_split(a: &mut [u32]) { p4b_split(a) }
pub fn r_p5_refcell_replace(c: &RefCell<u32>) -> u32 { p5_refcell_replace(c) }
pub fn r_p6_cell_set(c: &Cell<u32>) { p6_cell_set(c) }
pub fn r_p7_box_mut(b: &mut Box<S>) { p7_box_mut(b) }
pub fn r_p7b_box_set(b: &mut Box<S>, v: u32) { p7b_box_set(b, v) }
pub fn r_p7c_box_slice(b: &mut Box<[u32]>) { p7c_box_slice(b) }
pub fn r_p7d_box_ref(b: &mut Box<S>) { p7d_box_ref(b) }
pub fn r_p7e_field_box_mut(h: &mut Holder) { p7e_field_box_mut(h) }
pub fn r_p7f_field_box_set(h: &mut Holder) { p7f_field_box_set(h) }
pub fn r_p7g_vec_box(v: &mut Vec<Box<S>>) { p7g_vec_box(v) }
pub fn r_p7h_box_read(b: &Box<S>, k: &mut u32) { p7h_box_read(b, k) }
pub fn r_x3_next_back(a: &mut [u32]) { x3_next_back(a) }
pub fn r_x4_rchunks_mut(a: &mut [u32]) { x4_rchunks_mut(a) }
pub fn r_x7_chunks_mut_rev(a: &mut [u32]) { x7_chunks_mut_rev(a) }
pub fn r_s1_refcell_borrow_mut(c: &RefCell<u32>) { s1_refcell_borrow_mut(c) }
pub fn r_s3_refcell_replace_with(c: &RefCell<u32>) -> u32 { s3_refcell_replace_with(c) }
pub fn r_s4_refcell_swap(c: &RefCell<u32>, d: &RefCell<u32>) { s4_refcell_swap(c, d) }
pub fn r_s5_refcell_take(c: &RefCell<u32>) -> u32 { s5_refcell_take(c) }
pub fn r_s7_cell_replace(c: &Cell<u32>) -> u32 { s7_cell_replace(c) }
pub fn r_s8_cell_swap(c: &Cell<u32>, d: &Cell<u32>) { s8_cell_swap(c, d) }
pub fn r_s9_cell_take(c: &Cell<u32>) -> u32 { s9_cell_take(c) }
pub fn r_s10_unsafecell_get(c: &UnsafeCell<u32>) { s10_unsafecell_get(c) }
pub fn r_s11_ptr_write(p: *mut u32) { s11_ptr_write(p) }
pub fn r_s12_ptr_method_write(p: *mut u32) { s12_ptr_method_write(p) }
pub fn r_s13_ptr_copy(src: *const u32, dst: *mut u32) { s13_ptr_copy(src, dst) }
pub fn r_c1_fwd_iter_mut(a: &mut [u32]) { c1_fwd_iter_mut(a) }
pub fn r_c2_index_mut(a: &mut [u32; 8], i: usize) { c2_index_mut(a, i) }
pub fn r_c3_subslice_copy(a: &mut [u8; 32], src: &[u8; 4]) { c3_subslice_copy(a, src) }
pub fn r_c4_field_helper(s: &mut S2) { c4_field_helper(s) }
pub fn r_c5_chunks_mut_fwd(a: &mut [u32]) { c5_chunks_mut_fwd(a) }
pub fn r_c6_dead_local(x: u32) -> u32 { c6_dead_local(x) }
pub fn r_c7_field_iter_mut(s: &mut S2) { c7_field_iter_mut(s) }
pub fn r_c9_use_returned_borrow(a: &mut [u32; 8]) { c9_use_returned_borrow(a) }
pub fn r_m1_nth_back(a: &mut [u32]) { m1_nth_back(a) }
pub fn r_m2_rposition(a: &mut [u32]) -> Option<usize> { m2_rposition(a) }
pub fn r_m3_find(a: &mut [u32]) { m3_find(a) }
pub fn r_m4_position(a: &mut [u32]) -> Option<usize> { m4_position(a) }
pub fn r_m5_for_each(a: &mut [u32]) { m5_for_each(a) }
pub fn r_m6_rfold(a: &mut [u32]) { m6_rfold(a) }
pub fn r_m7_last(a: &mut [u32]) { m7_last(a) }
pub fn r_m8_generic_fwd(a: &mut [u32]) { m8_generic_fwd(a) }
pub fn r_m9_shared_generic(a: &mut u32) -> usize { m9_shared_generic(a) }
pub fn r_m10_byvalue_generic(a: &mut u32) -> usize { m10_byvalue_generic(a) }
pub fn r_m11_shared_with_mut_param(a: &mut u32, b: &mut u32) -> usize { m11_shared_with_mut_param(a, b) }
