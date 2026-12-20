//! Feasibility probe: the two constructs the browser SHA-256 kernel
//! (speed_kernels.rs:522-1096) is built from, in host-target form so the pinned
//! Charon/Aeneas tools can be run without a wasm32 sysroot.
//! (1) raw-pointer arithmetic and loads, as in `load4_be_t` and `salts_x4_transposed`;
//! (2) 128-bit SIMD vector type and lane intrinsics, as in `rotr`, `compress_x4`
//!     (x86_64 SSE2 stands in for `core::arch::wasm32::{v128, u32x4_add, ...}`).
#![allow(dead_code)]

/// Kernel shape (1): `p0.add(off)` followed by an unaligned 16-byte load.
pub fn load_word(buf: &[u8], off: usize) -> u32 {
    let p = buf.as_ptr();
    unsafe { core::ptr::read_unaligned(p.add(off) as *const u32) }
}

/// Kernel shape (2): rotate four 32-bit lanes right by 7, as `rotr::<7>` does.
#[cfg(target_arch = "x86_64")]
pub fn rotr7_x4(x: [u32; 4]) -> [u32; 4] {
    use core::arch::x86_64::*;
    unsafe {
        let v = _mm_loadu_si128(x.as_ptr() as *const __m128i);
        let r = _mm_or_si128(_mm_srli_epi32(v, 7), _mm_slli_epi32(v, 25));
        let mut out = [0u32; 4];
        _mm_storeu_si128(out.as_mut_ptr() as *mut __m128i, r);
        out
    }
}

/// Safe scalar reference for comparison: the extractable fragment.
pub fn rotr7_scalar(x: [u32; 4]) -> [u32; 4] {
    x.map(|w| w.rotate_right(7))
}
