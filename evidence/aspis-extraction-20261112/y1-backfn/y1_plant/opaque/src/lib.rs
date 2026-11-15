//! Y1 third plant batch: generic helpers in a crate outside the inspected prefix y1_plant (the callee side of rule
//! E2's shared-only exemption). Charon 0.1.315 extracts these generic bodies into the LLBC (as it does for core's), but
//! fv_emit_gate_iterwalk.py inspects bodies only of crates named by the prefix, so a call here is classified by E2
//! exactly as a call into core or std is on-chain.
/// Takes the instantiated type only behind a shared reference and has no mutable parameter: reads only.
#[inline(never)]
pub fn peek<T>(x: &T) -> usize { core::mem::size_of_val(x) }
/// Takes the instantiated type by value.
#[inline(never)]
pub fn take_val<T>(x: T) -> usize { let n = core::mem::size_of_val(&x); drop(x); n }
/// Takes the instantiated type behind a shared reference but also has a mutable parameter.
#[inline(never)]
pub fn peek_and_poke<T>(x: &T, y: &mut u32) -> usize { *y = 1; core::mem::size_of_val(x) }
