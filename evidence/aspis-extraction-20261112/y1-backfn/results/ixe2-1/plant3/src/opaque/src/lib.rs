//! Y1 third plant batch: generic helpers in a crate that Charon never includes, so their bodies are not in the LLBC
//! (the callee side of rule E2's shared-only exemption).
/// Takes the instantiated type only behind a shared reference and has no mutable parameter: reads only.
#[inline(never)]
pub fn peek<T>(x: &T) -> usize { core::mem::size_of_val(x) }
/// Takes the instantiated type by value.
#[inline(never)]
pub fn take_val<T>(x: T) -> usize { let n = core::mem::size_of_val(&x); drop(x); n }
/// Takes the instantiated type behind a shared reference but also has a mutable parameter.
#[inline(never)]
pub fn peek_and_poke<T>(x: &T, y: &mut u32) -> usize { *y = 1; core::mem::size_of_val(x) }
