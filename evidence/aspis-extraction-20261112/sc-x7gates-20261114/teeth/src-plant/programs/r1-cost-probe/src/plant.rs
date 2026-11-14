// sc-x7gates teeth plant: zk-72s five shapes (control2 w_rev_into_iter, w_rev_from_helper, w_rev_split_two_helpers,
// c_refcell_replace, c_cell_set), bodies verbatim, in a copy of the verifier program.
use core::cell::{Cell, RefCell};
pub fn w_rev_into_iter(a: &mut [u32]) { for x in (&mut *a).into_iter().rev() { *x = 2001; } }
fn helper_iter_mut(a: &mut [u32]) -> core::slice::IterMut<'_, u32> { a.iter_mut() }
pub fn w_rev_from_helper(a: &mut [u32]) { for x in helper_iter_mut(a).rev() { *x = 2004; } }
#[inline(never)]
fn helper_rev<'a, I: DoubleEndedIterator<Item = &'a mut u32>>(it: I) { for x in it.rev() { *x = 2005; } }
pub fn w_rev_split_two_helpers(a: &mut [u32]) { helper_rev(helper_iter_mut(a)) }
pub fn c_refcell_replace(c: &RefCell<u32>) -> u32 { c.replace(3002) }
pub fn c_cell_set(c: &Cell<u32>) { c.set(3003); }
pub fn all() { let mut b = [0u32; 8]; let r = RefCell::new(0u32); let c = Cell::new(0u32);
  w_rev_into_iter(&mut b); w_rev_from_helper(&mut b); w_rev_split_two_helpers(&mut b); c_refcell_replace(&r); c_cell_set(&c); }
