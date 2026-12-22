//! High-throughput byte-identical prover kernels for Aspis V2 (F5H-A2T and F5H-A4T).
//!
//! Includes:
//! - 4-lane M31 SIMD (`M31x4`): WASM SIMD128 (`u64x2_extmul` + branchless `u32x4_min`)
//!   and auto-vectorizing native `[u32; 4]`.
//! - 4-way SIMD128 SHA-256 (`wasm32` `simd128`) for leaf salts (fused directly into
//!   leaf hashing without byte round-trips), C1/C2/folded leaves, inactive folded
//!   midstate precomputation (1 block instead of 2), and binary/4-ary Merkle parents.
//! - Native direct `sha2::Sha256` fast path (hardware SHA-NI on x86_64 / ARMv8 SHA2
//!   on Apple Silicon) with precomputed inactive folded midstate and contiguous buffers.
//! - Zero-dependency parallel work-stealing dispatcher: `std::thread::scope` natively
//!   and a SharedArrayBuffer atomic-futex worker pool on `wasm32` (`+atomics`).

#![allow(clippy::needless_range_loop, clippy::too_many_arguments)]

use alloc::vec;
use aspis_core::field::M31;
use core::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use sha2::{Digest as _, Sha256};

pub const P_M31: u32 = 0x7fff_ffff;
pub const C1_LEAF_BYTES_K: usize = 4 * (27 * 4 + 20); // 512
pub const C2_LEAF_BYTES_K: usize = 4 * 40; // 160
pub const FOLDED_LEAF_BYTES_K: usize = 4 * 20; // 80
pub const FOLDED_G_LEAF_BYTES_K: usize = 4 * 40; // 160

// ============================================================================
// 1. Thread count & parallel work-stealing dispatcher
// ============================================================================

static CONFIGURED_THREADS: AtomicUsize = AtomicUsize::new(1);

pub fn set_num_threads(n: usize) {
    let clamped = n.clamp(1, 32);
    CONFIGURED_THREADS.store(clamped, Ordering::Relaxed);
}

pub fn num_threads() -> usize {
    #[cfg(not(target_arch = "wasm32"))]
    {
        if let Ok(val) = std::env::var("ASPIS_PROVER_THREADS") {
            if let Ok(n) = val.parse::<usize>() {
                if n >= 1 {
                    return n.clamp(1, 32);
                }
            }
        }
    }
    CONFIGURED_THREADS.load(Ordering::Relaxed).max(1)
}

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
mod wasm_pool {
    use core::arch::wasm32::{memory_atomic_notify, memory_atomic_wait32};
    use core::sync::atomic::{AtomicU32, AtomicUsize, Ordering};

    #[repr(C, align(64))]
    struct PoolState {
        num_threads: AtomicU32,
        gen: AtomicU32,
        fn_ptr: AtomicUsize,
        ctx_ptr: AtomicUsize,
        total_items: AtomicUsize,
        next_item: AtomicUsize,
        done_count: AtomicU32,
        shutdown: AtomicU32,
    }

    static POOL: PoolState = PoolState {
        num_threads: AtomicU32::new(1),
        gen: AtomicU32::new(0),
        fn_ptr: AtomicUsize::new(0),
        ctx_ptr: AtomicUsize::new(0),
        total_items: AtomicUsize::new(0),
        next_item: AtomicUsize::new(0),
        done_count: AtomicU32::new(0),
        shutdown: AtomicU32::new(0),
    };

    pub fn set_pool_threads(n: u32) {
        POOL.num_threads.store(n.clamp(1, 32), Ordering::Release);
    }

    pub fn pool_threads() -> usize {
        POOL.num_threads.load(Ordering::Acquire).max(1) as usize
    }

    pub fn shutdown_pool() {
        POOL.shutdown.store(1, Ordering::Release);
        POOL.gen.fetch_add(1, Ordering::AcqRel);
        unsafe {
            memory_atomic_notify(&POOL.gen as *const AtomicU32 as *mut i32, u32::MAX);
        }
    }

    pub fn reset_pool(n: u32) {
        POOL.shutdown.store(0, Ordering::Release);
        POOL.num_threads.store(n.clamp(1, 32), Ordering::Release);
    }

    #[inline]
    fn run_active_job() {
        let f_addr = POOL.fn_ptr.load(Ordering::Acquire);
        let ctx = POOL.ctx_ptr.load(Ordering::Acquire) as *const ();
        let total = POOL.total_items.load(Ordering::Acquire);
        let f: fn(*const (), &AtomicUsize, usize) = unsafe { core::mem::transmute(f_addr) };
        f(ctx, &POOL.next_item, total);
    }

    /// Entry point called by each helper Web Worker (worker_id in 1..num_threads).
    pub fn worker_loop() {
        let mut seen_gen = POOL.gen.load(Ordering::Acquire);
        loop {
            while POOL.gen.load(Ordering::Acquire) == seen_gen {
                if POOL.shutdown.load(Ordering::Acquire) != 0 {
                    return;
                }
                unsafe {
                    memory_atomic_wait32(
                        &POOL.gen as *const AtomicU32 as *mut i32,
                        seen_gen as i32,
                        -1,
                    );
                }
            }
            if POOL.shutdown.load(Ordering::Acquire) != 0 {
                return;
            }
            seen_gen = POOL.gen.load(Ordering::Acquire);
            run_active_job();
            let target = POOL.num_threads.load(Ordering::Acquire);
            let prev = POOL.done_count.fetch_add(1, Ordering::AcqRel);
            if prev + 1 == target {
                unsafe {
                    memory_atomic_notify(&POOL.done_count as *const AtomicU32 as *mut i32, 1);
                }
            }
        }
    }

    pub fn dispatch<F>(total: usize, worker_fn: F)
    where
        F: Fn(&AtomicUsize, usize) + Sync,
    {
        let n = pool_threads();
        if n <= 1 || total <= 1 {
            let ctr = AtomicUsize::new(0);
            worker_fn(&ctr, total);
            return;
        }
        fn trampoline<F: Fn(&AtomicUsize, usize) + Sync>(
            ctx: *const (),
            next: &AtomicUsize,
            total: usize,
        ) {
            let f = unsafe { &*(ctx as *const F) };
            f(next, total);
        }
        POOL.fn_ptr
            .store(trampoline::<F> as usize, Ordering::Release);
        POOL.ctx_ptr
            .store(&worker_fn as *const F as usize, Ordering::Release);
        POOL.total_items.store(total, Ordering::Release);
        POOL.next_item.store(0, Ordering::Release);
        POOL.done_count.store(0, Ordering::Release);
        POOL.gen.fetch_add(1, Ordering::AcqRel);
        unsafe {
            memory_atomic_notify(&POOL.gen as *const AtomicU32 as *mut i32, (n - 1) as u32);
        }
        // Coordinator participates in work.
        worker_fn(&POOL.next_item, total);
        let target = n as u32;
        let prev = POOL.done_count.fetch_add(1, Ordering::AcqRel);
        if prev + 1 < target {
            loop {
                let cur = POOL.done_count.load(Ordering::Acquire);
                if cur >= target {
                    break;
                }
                unsafe {
                    memory_atomic_wait32(
                        &POOL.done_count as *const AtomicU32 as *mut i32,
                        cur as i32,
                        -1,
                    );
                }
            }
        }
    }
}

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
pub fn wasm_worker_loop() {
    wasm_pool::worker_loop();
}

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
pub fn wasm_set_pool_threads(n: u32) {
    set_num_threads(n as usize);
    wasm_pool::reset_pool(n);
}

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
pub fn wasm_shutdown_pool() {
    wasm_pool::shutdown_pool();
}

/// Runs `worker_fn(&next_item, total_items)` across `num_threads()` threads.
/// Each thread pulls unique indices via `next_item.fetch_add(1, Ordering::Relaxed)`.
pub fn parallel_work<F>(total_items: usize, worker_fn: F)
where
    F: Fn(&AtomicUsize, usize) + Sync,
{
    #[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
    {
        wasm_pool::dispatch(total_items, worker_fn);
    }
    #[cfg(all(target_arch = "wasm32", not(target_feature = "atomics")))]
    {
        let ctr = AtomicUsize::new(0);
        worker_fn(&ctr, total_items);
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let n = num_threads();
        if n <= 1 || total_items <= 1 {
            let ctr = AtomicUsize::new(0);
            worker_fn(&ctr, total_items);
            return;
        }
        let next = AtomicUsize::new(0);
        let f_ref = &worker_fn;
        let next_ref = &next;
        std::thread::scope(|s| {
            for _ in 0..(n - 1) {
                s.spawn(move || {
                    f_ref(next_ref, total_items);
                });
            }
            f_ref(next_ref, total_items);
        });
    }
}

/// Wrapper to allow disjoint writes to pre-allocated slice across scoped workers.
#[derive(Clone, Copy)]
pub struct DisjointMutPtr<T>(pub *mut T);
unsafe impl<T: Send> Send for DisjointMutPtr<T> {}
unsafe impl<T: Send> Sync for DisjointMutPtr<T> {}
impl<T> DisjointMutPtr<T> {
    #[inline(always)]
    pub unsafe fn write_at(&self, idx: usize, val: T) {
        *self.0.add(idx) = val;
    }
}

// ============================================================================
// 2. 4-lane M31 SIMD (`M31x4`)
// ============================================================================

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod m31_simd {
    use super::P_M31;
    use core::arch::wasm32::*;

    #[derive(Clone, Copy)]
    #[repr(transparent)]
    pub struct M31x4(pub v128);

    impl M31x4 {
        #[inline(always)]
        pub fn zero() -> Self {
            Self(u32x4_splat(0))
        }

        #[inline(always)]
        pub fn from_array(a: [u32; 4]) -> Self {
            Self(unsafe { v128_load(a.as_ptr() as *const v128) })
        }

        #[inline(always)]
        pub fn to_array(self) -> [u32; 4] {
            let mut out = [0u32; 4];
            unsafe { v128_store(out.as_mut_ptr() as *mut v128, self.0) };
            out
        }

        #[inline(always)]
        pub fn store_le_16(self, dst: &mut [u8]) {
            debug_assert!(dst.len() >= 16);
            unsafe { v128_store(dst.as_mut_ptr() as *mut v128, self.0) };
        }

        #[inline(always)]
        pub fn store_le_8(self, dst: &mut [u8]) {
            debug_assert!(dst.len() >= 8);
            let a = self.to_array();
            dst[0..4].copy_from_slice(&a[0].to_le_bytes());
            dst[4..8].copy_from_slice(&a[1].to_le_bytes());
        }

        #[inline(always)]
        pub fn add(self, rhs: Self) -> Self {
            let p = u32x4_splat(P_M31);
            let s = u32x4_add(self.0, rhs.0);
            Self(u32x4_min(s, u32x4_sub(s, p)))
        }

        #[inline(always)]
        pub fn sub(self, rhs: Self) -> Self {
            let p = u32x4_splat(P_M31);
            let d = u32x4_sub(self.0, rhs.0);
            Self(u32x4_min(d, u32x4_add(d, p)))
        }

        #[inline(always)]
        pub fn mul_scalar(self, s: u32) -> Self {
            let p = u32x4_splat(P_M31);
            let sv = u32x4_splat(s);
            let lo = u64x2_extmul_low_u32x4(self.0, sv);
            let hi = u64x2_extmul_high_u32x4(self.0, sv);
            let lo32 = i32x4_shuffle::<0, 2, 4, 6>(lo, hi);
            let hi32 = i32x4_shuffle::<1, 3, 5, 7>(lo, hi);
            let q = v128_or(u32x4_shl(hi32, 1), u32x4_shr(lo32, 31));
            let r = v128_and(lo32, p);
            let sum = u32x4_add(q, r);
            Self(u32x4_min(sum, u32x4_sub(sum, p)))
        }
    }
}

#[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
mod m31_simd {
    use super::P_M31;

    #[derive(Clone, Copy)]
    #[repr(C, align(16))]
    pub struct M31x4(pub [u32; 4]);

    impl M31x4 {
        #[inline(always)]
        pub fn zero() -> Self {
            Self([0; 4])
        }

        #[inline(always)]
        pub fn from_array(a: [u32; 4]) -> Self {
            Self(a)
        }

        #[inline(always)]
        pub fn to_array(self) -> [u32; 4] {
            self.0
        }

        #[inline(always)]
        pub fn store_le_16(self, dst: &mut [u8]) {
            debug_assert!(dst.len() >= 16);
            dst[0..4].copy_from_slice(&self.0[0].to_le_bytes());
            dst[4..8].copy_from_slice(&self.0[1].to_le_bytes());
            dst[8..12].copy_from_slice(&self.0[2].to_le_bytes());
            dst[12..16].copy_from_slice(&self.0[3].to_le_bytes());
        }

        #[inline(always)]
        pub fn store_le_8(self, dst: &mut [u8]) {
            debug_assert!(dst.len() >= 8);
            dst[0..4].copy_from_slice(&self.0[0].to_le_bytes());
            dst[4..8].copy_from_slice(&self.0[1].to_le_bytes());
        }

        #[inline(always)]
        pub fn add(self, rhs: Self) -> Self {
            let mut out = [0u32; 4];
            for i in 0..4 {
                let s = self.0[i].wrapping_add(rhs.0[i]);
                out[i] = s.min(s.wrapping_sub(P_M31));
            }
            Self(out)
        }

        #[inline(always)]
        pub fn sub(self, rhs: Self) -> Self {
            let mut out = [0u32; 4];
            for i in 0..4 {
                let d = self.0[i].wrapping_sub(rhs.0[i]);
                out[i] = d.min(d.wrapping_add(P_M31));
            }
            Self(out)
        }

        #[inline(always)]
        pub fn mul_scalar(self, s: u32) -> Self {
            let mut out = [0u32; 4];
            let s64 = s as u64;
            for i in 0..4 {
                let prod = (self.0[i] as u64) * s64;
                let sum = ((prod & (P_M31 as u64)) + (prod >> 31u32)) as u32;
                out[i] = sum.min(sum.wrapping_sub(P_M31));
            }
            Self(out)
        }
    }
}

pub use m31_simd::M31x4;

/// Factored 4-lane `phi_inverse` (8 add/subs instead of 12).
#[inline(always)]
pub fn phi_inverse_m31x4(x: M31, y: M31, h: [M31x4; 4]) -> [M31x4; 4] {
    let xy = x.mul(y).0;
    let a = h[1].mul_scalar(y.0);
    let b = h[2].mul_scalar(x.0);
    let c = h[3].mul_scalar(xy);
    let p0 = h[0].add(b);
    let p1 = h[0].sub(b);
    let q0 = a.add(c);
    let q1 = a.sub(c);
    [p0.add(q0), p0.sub(q0), p1.sub(q1), p1.add(q1)]
}

// ============================================================================
// 3. Fast SHA-256 (4-way WASM SIMD128 + direct hardware-accelerated native)
// ============================================================================

const SHA256_IV: [u32; 8] = [
    0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a,
    0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
];

const SHA256_K: [u32; 64] = [
    0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5,
    0x3956_c25b, 0x59f1_11f1, 0x923f_82a4, 0xab1c_5ed5,
    0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3,
    0x72be_5d74, 0x80de_b1fe, 0x9bdc_06a7, 0xc19b_f174,
    0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc,
    0x2de9_2c6f, 0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da,
    0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7,
    0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967,
    0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc, 0x5338_0d13,
    0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85,
    0xa2bf_e8a1, 0xa81a_664b, 0xc24b_8b70, 0xc76c_51a3,
    0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070,
    0x19a4_c116, 0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5,
    0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
    0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208,
    0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7, 0xc671_78f2,
];

/// Scalar SHA-256 single-block compression (used once to compute constant midstate).
fn sha256_compress_scalar(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for i in 0..16 {
        w[i] = u32::from_be_bytes([
            block[4 * i],
            block[4 * i + 1],
            block[4 * i + 2],
            block[4 * i + 3],
        ]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(SHA256_K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

#[inline]
pub fn inactive_folded_midstate() -> [u32; 8] {
    let mut blk = [0u8; 64];
    blk[0] = 0x10;
    blk[1] = 0x72;
    let mut st = SHA256_IV;
    sha256_compress_scalar(&mut st, &blk);
    st
}

#[inline]
pub fn inactive_folded_g_midstate() -> [u32; 8] {
    let mut blk0 = [0u8; 64];
    blk0[0] = 0x10;
    blk0[1] = 0x72;
    let blk1 = [0u8; 64];
    let mut st = SHA256_IV;
    sha256_compress_scalar(&mut st, &blk0);
    sha256_compress_scalar(&mut st, &blk1);
    st
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod sha256_fast {
    use super::{
        inactive_folded_g_midstate, inactive_folded_midstate, C1_LEAF_BYTES_K, C2_LEAF_BYTES_K,
        FOLDED_G_LEAF_BYTES_K, FOLDED_LEAF_BYTES_K, SHA256_IV, SHA256_K,
    };
    use core::arch::wasm32::*;
    use sha2::Digest as _;

    const BSWAP: v128 = u8x16(3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12);

    #[inline(always)]
    fn rotr<const N: u32>(x: v128) -> v128 {
        v128_or(u32x4_shr(x, N), u32x4_shl(x, 32 - N))
    }

    #[inline(always)]
    fn load4_be_t(p0: *const u8, p1: *const u8, p2: *const u8, p3: *const u8) -> [v128; 4] {
        unsafe {
            let r0 = u8x16_swizzle(v128_load(p0 as *const v128), BSWAP);
            let r1 = u8x16_swizzle(v128_load(p1 as *const v128), BSWAP);
            let r2 = u8x16_swizzle(v128_load(p2 as *const v128), BSWAP);
            let r3 = u8x16_swizzle(v128_load(p3 as *const v128), BSWAP);
            let t0 = i32x4_shuffle::<0, 4, 1, 5>(r0, r1);
            let t1 = i32x4_shuffle::<0, 4, 1, 5>(r2, r3);
            let t2 = i32x4_shuffle::<2, 6, 3, 7>(r0, r1);
            let t3 = i32x4_shuffle::<2, 6, 3, 7>(r2, r3);
            [
                i32x4_shuffle::<0, 1, 4, 5>(t0, t1),
                i32x4_shuffle::<2, 3, 6, 7>(t0, t1),
                i32x4_shuffle::<0, 1, 4, 5>(t2, t3),
                i32x4_shuffle::<2, 3, 6, 7>(t2, t3),
            ]
        }
    }

    #[inline(always)]
    fn store_state_x4(st: &[v128; 8], out: &mut [[u8; 32]; 4]) {
        unsafe {
            // First 4 words -> bytes 0..16 of each digest
            let t0 = i32x4_shuffle::<0, 4, 1, 5>(st[0], st[1]);
            let t1 = i32x4_shuffle::<0, 4, 1, 5>(st[2], st[3]);
            let t2 = i32x4_shuffle::<2, 6, 3, 7>(st[0], st[1]);
            let t3 = i32x4_shuffle::<2, 6, 3, 7>(st[2], st[3]);
            let d0 = u8x16_swizzle(i32x4_shuffle::<0, 1, 4, 5>(t0, t1), BSWAP);
            let d1 = u8x16_swizzle(i32x4_shuffle::<2, 3, 6, 7>(t0, t1), BSWAP);
            let d2 = u8x16_swizzle(i32x4_shuffle::<0, 1, 4, 5>(t2, t3), BSWAP);
            let d3 = u8x16_swizzle(i32x4_shuffle::<2, 3, 6, 7>(t2, t3), BSWAP);
            v128_store(out[0].as_mut_ptr() as *mut v128, d0);
            v128_store(out[1].as_mut_ptr() as *mut v128, d1);
            v128_store(out[2].as_mut_ptr() as *mut v128, d2);
            v128_store(out[3].as_mut_ptr() as *mut v128, d3);

            // Second 4 words -> bytes 16..32 of each digest
            let t0 = i32x4_shuffle::<0, 4, 1, 5>(st[4], st[5]);
            let t1 = i32x4_shuffle::<0, 4, 1, 5>(st[6], st[7]);
            let t2 = i32x4_shuffle::<2, 6, 3, 7>(st[4], st[5]);
            let t3 = i32x4_shuffle::<2, 6, 3, 7>(st[6], st[7]);
            let d0 = u8x16_swizzle(i32x4_shuffle::<0, 1, 4, 5>(t0, t1), BSWAP);
            let d1 = u8x16_swizzle(i32x4_shuffle::<2, 3, 6, 7>(t0, t1), BSWAP);
            let d2 = u8x16_swizzle(i32x4_shuffle::<0, 1, 4, 5>(t2, t3), BSWAP);
            let d3 = u8x16_swizzle(i32x4_shuffle::<2, 3, 6, 7>(t2, t3), BSWAP);
            v128_store(out[0].as_mut_ptr().add(16) as *mut v128, d0);
            v128_store(out[1].as_mut_ptr().add(16) as *mut v128, d1);
            v128_store(out[2].as_mut_ptr().add(16) as *mut v128, d2);
            v128_store(out[3].as_mut_ptr().add(16) as *mut v128, d3);
        }
    }

    #[inline(always)]
    fn init_state() -> [v128; 8] {
        [
            u32x4_splat(SHA256_IV[0]),
            u32x4_splat(SHA256_IV[1]),
            u32x4_splat(SHA256_IV[2]),
            u32x4_splat(SHA256_IV[3]),
            u32x4_splat(SHA256_IV[4]),
            u32x4_splat(SHA256_IV[5]),
            u32x4_splat(SHA256_IV[6]),
            u32x4_splat(SHA256_IV[7]),
        ]
    }

    #[inline(always)]
    fn round_x4(
        a: &mut v128,
        b: &mut v128,
        c: &mut v128,
        d: &mut v128,
        e: &mut v128,
        f: &mut v128,
        g: &mut v128,
        h: &mut v128,
        k: u32,
        w: v128,
    ) {
        let s1 = v128_xor(v128_xor(rotr::<6>(*e), rotr::<11>(*e)), rotr::<25>(*e));
        let ch = v128_bitselect(*f, *g, *e);
        let t1 = u32x4_add(
            u32x4_add(u32x4_add(*h, s1), ch),
            u32x4_add(u32x4_splat(k), w),
        );
        let s0 = v128_xor(v128_xor(rotr::<2>(*a), rotr::<13>(*a)), rotr::<22>(*a));
        let maj = v128_bitselect(*c, *a, v128_xor(*a, *b));
        let t2 = u32x4_add(s0, maj);
        *d = u32x4_add(*d, t1);
        *h = u32x4_add(t1, t2);
    }

    #[inline(always)]
    fn sched_x4(w: &mut [v128; 16], i: usize) -> v128 {
        let w15 = w[(i + 1) & 15];
        let w2 = w[(i + 14) & 15];
        let s0 = v128_xor(v128_xor(rotr::<7>(w15), rotr::<18>(w15)), u32x4_shr(w15, 3));
        let s1 = v128_xor(v128_xor(rotr::<17>(w2), rotr::<19>(w2)), u32x4_shr(w2, 10));
        let nw = u32x4_add(u32x4_add(w[i & 15], s0), u32x4_add(w[(i + 9) & 15], s1));
        w[i & 15] = nw;
        nw
    }

    #[inline(always)]
    fn compress_x4(st: &mut [v128; 8], w: &mut [v128; 16]) {
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *st;

        macro_rules! r8_init {
            ($base:expr) => {
                round_x4(&mut a, &mut b, &mut c, &mut d, &mut e, &mut f, &mut g, &mut h, SHA256_K[$base + 0], w[$base + 0]);
                round_x4(&mut h, &mut a, &mut b, &mut c, &mut d, &mut e, &mut f, &mut g, SHA256_K[$base + 1], w[$base + 1]);
                round_x4(&mut g, &mut h, &mut a, &mut b, &mut c, &mut d, &mut e, &mut f, SHA256_K[$base + 2], w[$base + 2]);
                round_x4(&mut f, &mut g, &mut h, &mut a, &mut b, &mut c, &mut d, &mut e, SHA256_K[$base + 3], w[$base + 3]);
                round_x4(&mut e, &mut f, &mut g, &mut h, &mut a, &mut b, &mut c, &mut d, SHA256_K[$base + 4], w[$base + 4]);
                round_x4(&mut d, &mut e, &mut f, &mut g, &mut h, &mut a, &mut b, &mut c, SHA256_K[$base + 5], w[$base + 5]);
                round_x4(&mut c, &mut d, &mut e, &mut f, &mut g, &mut h, &mut a, &mut b, SHA256_K[$base + 6], w[$base + 6]);
                round_x4(&mut b, &mut c, &mut d, &mut e, &mut f, &mut g, &mut h, &mut a, SHA256_K[$base + 7], w[$base + 7]);
            };
        }
        macro_rules! r8_sched {
            ($base:expr) => {
                let x = sched_x4(w, $base + 0); round_x4(&mut a, &mut b, &mut c, &mut d, &mut e, &mut f, &mut g, &mut h, SHA256_K[$base + 0], x);
                let x = sched_x4(w, $base + 1); round_x4(&mut h, &mut a, &mut b, &mut c, &mut d, &mut e, &mut f, &mut g, SHA256_K[$base + 1], x);
                let x = sched_x4(w, $base + 2); round_x4(&mut g, &mut h, &mut a, &mut b, &mut c, &mut d, &mut e, &mut f, SHA256_K[$base + 2], x);
                let x = sched_x4(w, $base + 3); round_x4(&mut f, &mut g, &mut h, &mut a, &mut b, &mut c, &mut d, &mut e, SHA256_K[$base + 3], x);
                let x = sched_x4(w, $base + 4); round_x4(&mut e, &mut f, &mut g, &mut h, &mut a, &mut b, &mut c, &mut d, SHA256_K[$base + 4], x);
                let x = sched_x4(w, $base + 5); round_x4(&mut d, &mut e, &mut f, &mut g, &mut h, &mut a, &mut b, &mut c, SHA256_K[$base + 5], x);
                let x = sched_x4(w, $base + 6); round_x4(&mut c, &mut d, &mut e, &mut f, &mut g, &mut h, &mut a, &mut b, SHA256_K[$base + 6], x);
                let x = sched_x4(w, $base + 7); round_x4(&mut b, &mut c, &mut d, &mut e, &mut f, &mut g, &mut h, &mut a, SHA256_K[$base + 7], x);
            };
        }

        r8_init!(0);
        r8_init!(8);
        r8_sched!(16);
        r8_sched!(24);
        r8_sched!(32);
        r8_sched!(40);
        r8_sched!(48);
        r8_sched!(56);

        st[0] = u32x4_add(st[0], a);
        st[1] = u32x4_add(st[1], b);
        st[2] = u32x4_add(st[2], c);
        st[3] = u32x4_add(st[3], d);
        st[4] = u32x4_add(st[4], e);
        st[5] = u32x4_add(st[5], f);
        st[6] = u32x4_add(st[6], g);
        st[7] = u32x4_add(st[7], h);
    }

    #[inline(always)]
    fn seed_to_words(seed: &[u8; 32]) -> [v128; 8] {
        core::array::from_fn(|i| {
            u32x4_splat(u32::from_be_bytes([
                seed[4 * i],
                seed[4 * i + 1],
                seed[4 * i + 2],
                seed[4 * i + 3],
            ]))
        })
    }

    #[inline(always)]
    fn salts_x4_transposed(seed_v: &[v128; 8], u0: u32) -> [v128; 8] {
        let mut st = init_state();
        let u_words = [
            u0.swap_bytes(),
            u0.wrapping_add(1).swap_bytes(),
            u0.wrapping_add(2).swap_bytes(),
            u0.wrapping_add(3).swap_bytes(),
        ];
        let mut w = [u32x4_splat(0); 16];
        for i in 0..8 {
            w[i] = seed_v[i];
        }
        w[8] = unsafe { v128_load(u_words.as_ptr() as *const v128) };
        w[9] = u32x4_splat(0x8000_0000);
        w[15] = u32x4_splat(36 * 8);
        compress_x4(&mut st, &mut w);
        st
    }

    #[inline(always)]
    fn shift_feed(x: v128, carry: &mut v128) -> v128 {
        let out = v128_or(*carry, u32x4_shr(x, 16));
        *carry = u32x4_shl(x, 16);
        out
    }

    /// Hash `n` (multiple of 4) C1 leaves (each 512 B) with fused on-the-fly salts.
    pub fn hash_c1_leaves_batch(
        tag: u8,
        salt_seed: &[u8; 32],
        start_u: usize,
        leaf_bufs: &[u8],
        out: &mut [[u8; 32]],
    ) {
        let n = out.len();
        debug_assert_eq!(n & 3, 0);
        debug_assert_eq!(leaf_bufs.len(), n * C1_LEAF_BYTES_K);
        let seed_v = seed_to_words(salt_seed);
        let prefix = u32x4_splat((0x10u32 << 24) | ((tag as u32) << 16));
        let pad80 = u32x4_splat(0x0000_8000);
        let len_bits = u32x4_splat((546 * 8) as u32);
        let zero = u32x4_splat(0);

        for k in (0..n).step_by(4) {
            let salts_t = salts_x4_transposed(&seed_v, (start_u + k) as u32);
            let mut st = init_state();
            let mut carry = prefix;
            let p0 = unsafe { leaf_bufs.as_ptr().add(k * C1_LEAF_BYTES_K) };
            let p1 = unsafe { p0.add(C1_LEAF_BYTES_K) };
            let p2 = unsafe { p1.add(C1_LEAF_BYTES_K) };
            let p3 = unsafe { p2.add(C1_LEAF_BYTES_K) };

            // 8 full blocks of payload (512 bytes)
            for blk in 0..8usize {
                let mut w = [zero; 16];
                let boff = blk * 64;
                for q in 0..4usize {
                    let off = boff + q * 16;
                    let t = unsafe {
                        load4_be_t(p0.add(off), p1.add(off), p2.add(off), p3.add(off))
                    };
                    w[4 * q] = shift_feed(t[0], &mut carry);
                    w[4 * q + 1] = shift_feed(t[1], &mut carry);
                    w[4 * q + 2] = shift_feed(t[2], &mut carry);
                    w[4 * q + 3] = shift_feed(t[3], &mut carry);
                }
                compress_x4(&mut st, &mut w);
            }
            // Block 8: 8 salt words + 2-byte tail + 0x80 + length
            let mut w = [zero; 16];
            for i in 0..8 {
                w[i] = shift_feed(salts_t[i], &mut carry);
            }
            w[8] = v128_or(carry, pad80);
            w[15] = len_bits;
            compress_x4(&mut st, &mut w);

            let out4: &mut [[u8; 32]; 4] = (&mut out[k..k + 4]).try_into().unwrap();
            store_state_x4(&st, out4);
        }
    }

    /// Hash `n` (multiple of 4) C2 leaves (each 160 B) with fused on-the-fly salts.
    pub fn hash_c2_leaves_batch(
        tag: u8,
        salt_seed: &[u8; 32],
        start_u: usize,
        leaf_bufs: &[u8],
        out: &mut [[u8; 32]],
    ) {
        let n = out.len();
        debug_assert_eq!(n & 3, 0);
        debug_assert_eq!(leaf_bufs.len(), n * C2_LEAF_BYTES_K);
        let seed_v = seed_to_words(salt_seed);
        let prefix = u32x4_splat((0x10u32 << 24) | ((tag as u32) << 16));
        let pad80 = u32x4_splat(0x0000_8000);
        let len_bits = u32x4_splat((194 * 8) as u32);
        let zero = u32x4_splat(0);

        for k in (0..n).step_by(4) {
            let salts_t = salts_x4_transposed(&seed_v, (start_u + k) as u32);
            let mut st = init_state();
            let mut carry = prefix;
            let p0 = unsafe { leaf_bufs.as_ptr().add(k * C2_LEAF_BYTES_K) };
            let p1 = unsafe { p0.add(C2_LEAF_BYTES_K) };
            let p2 = unsafe { p1.add(C2_LEAF_BYTES_K) };
            let p3 = unsafe { p2.add(C2_LEAF_BYTES_K) };

            // Blocks 0..2: 128 bytes of payload
            for blk in 0..2usize {
                let mut w = [zero; 16];
                let boff = blk * 64;
                for q in 0..4usize {
                    let off = boff + q * 16;
                    let t = unsafe {
                        load4_be_t(p0.add(off), p1.add(off), p2.add(off), p3.add(off))
                    };
                    w[4 * q] = shift_feed(t[0], &mut carry);
                    w[4 * q + 1] = shift_feed(t[1], &mut carry);
                    w[4 * q + 2] = shift_feed(t[2], &mut carry);
                    w[4 * q + 3] = shift_feed(t[3], &mut carry);
                }
                compress_x4(&mut st, &mut w);
            }
            // Block 2: remaining 32 bytes of payload + 32 bytes of salt
            let mut w = [zero; 16];
            for q in 0..2usize {
                let off = 128 + q * 16;
                let t =
                    unsafe { load4_be_t(p0.add(off), p1.add(off), p2.add(off), p3.add(off)) };
                w[4 * q] = shift_feed(t[0], &mut carry);
                w[4 * q + 1] = shift_feed(t[1], &mut carry);
                w[4 * q + 2] = shift_feed(t[2], &mut carry);
                w[4 * q + 3] = shift_feed(t[3], &mut carry);
            }
            for i in 0..8 {
                w[8 + i] = shift_feed(salts_t[i], &mut carry);
            }
            compress_x4(&mut st, &mut w);

            // Block 3: 2-byte tail + 0x80 + length
            let mut w = [zero; 16];
            w[0] = v128_or(carry, pad80);
            w[15] = len_bits;
            compress_x4(&mut st, &mut w);

            let out4: &mut [[u8; 32]; 4] = (&mut out[k..k + 4]).try_into().unwrap();
            store_state_x4(&st, out4);
        }
    }

    /// Hash `n` (multiple of 4) active folded leaves (each 80 B) with fused on-the-fly salts.
    pub fn hash_folded_active_batch(
        salt_seed: &[u8; 32],
        start_u: usize,
        leaf_bufs: &[u8],
        out: &mut [[u8; 32]],
    ) {
        let n = out.len();
        debug_assert_eq!(n & 3, 0);
        debug_assert_eq!(leaf_bufs.len(), n * FOLDED_LEAF_BYTES_K);
        let seed_v = seed_to_words(salt_seed);
        let prefix = u32x4_splat((0x10u32 << 24) | (0x72u32 << 16));
        let pad80 = u32x4_splat(0x0000_8000);
        let len_bits = u32x4_splat((114 * 8) as u32);
        let zero = u32x4_splat(0);

        for k in (0..n).step_by(4) {
            let salts_t = salts_x4_transposed(&seed_v, (start_u + k) as u32);
            let mut st = init_state();
            let mut carry = prefix;
            let p0 = unsafe { leaf_bufs.as_ptr().add(k * FOLDED_LEAF_BYTES_K) };
            let p1 = unsafe { p0.add(FOLDED_LEAF_BYTES_K) };
            let p2 = unsafe { p1.add(FOLDED_LEAF_BYTES_K) };
            let p3 = unsafe { p2.add(FOLDED_LEAF_BYTES_K) };

            // Block 0: 64 bytes of payload
            let mut w = [zero; 16];
            for q in 0..4usize {
                let off = q * 16;
                let t =
                    unsafe { load4_be_t(p0.add(off), p1.add(off), p2.add(off), p3.add(off)) };
                w[4 * q] = shift_feed(t[0], &mut carry);
                w[4 * q + 1] = shift_feed(t[1], &mut carry);
                w[4 * q + 2] = shift_feed(t[2], &mut carry);
                w[4 * q + 3] = shift_feed(t[3], &mut carry);
            }
            compress_x4(&mut st, &mut w);

            // Block 1: remaining 16 bytes of payload + 32 bytes of salt + pad + len
            let mut w = [zero; 16];
            let t = unsafe { load4_be_t(p0.add(64), p1.add(64), p2.add(64), p3.add(64)) };
            w[0] = shift_feed(t[0], &mut carry);
            w[1] = shift_feed(t[1], &mut carry);
            w[2] = shift_feed(t[2], &mut carry);
            w[3] = shift_feed(t[3], &mut carry);
            for i in 0..8 {
                w[4 + i] = shift_feed(salts_t[i], &mut carry);
            }
            w[12] = v128_or(carry, pad80);
            w[15] = len_bits;
            compress_x4(&mut st, &mut w);

            let out4: &mut [[u8; 32]; 4] = (&mut out[k..k + 4]).try_into().unwrap();
            store_state_x4(&st, out4);
        }
    }

    /// Hash `n` (multiple of 4) inactive (zero-payload) folded leaves using precomputed
    /// Block-0 midstate (1 SHA-256 compression per leaf instead of 2) + fused 4-way salts.
    pub fn hash_folded_inactive_batch(
        salt_seed: &[u8; 32],
        start_u: usize,
        out: &mut [[u8; 32]],
    ) {
        let n = out.len();
        debug_assert_eq!(n & 3, 0);
        let seed_v = seed_to_words(salt_seed);
        let mid = inactive_folded_midstate();
        let mid_v: [v128; 8] = core::array::from_fn(|i| u32x4_splat(mid[i]));
        let pad80 = u32x4_splat(0x0000_8000);
        let len_bits = u32x4_splat((114 * 8) as u32);
        let zero = u32x4_splat(0);

        for k in (0..n).step_by(4) {
            let salts_t = salts_x4_transposed(&seed_v, (start_u + k) as u32);
            let mut st = mid_v;
            let mut carry = zero;
            let mut w = [zero; 16];
            for i in 0..8 {
                w[4 + i] = shift_feed(salts_t[i], &mut carry);
            }
            w[12] = v128_or(carry, pad80);
            w[15] = len_bits;
            compress_x4(&mut st, &mut w);

            let out4: &mut [[u8; 32]; 4] = (&mut out[k..k + 4]).try_into().unwrap();
            store_state_x4(&st, out4);
        }
    }

    /// Hash `n` (multiple of 4) active G-valued folded leaves (each 160 B) with fused salts.
    #[inline]
    pub fn hash_folded_active_g_batch(
        salt_seed: &[u8; 32],
        start_u: usize,
        leaf_bufs: &[u8],
        out: &mut [[u8; 32]],
    ) {
        debug_assert_eq!(FOLDED_G_LEAF_BYTES_K, C2_LEAF_BYTES_K);
        hash_c2_leaves_batch(0x72, salt_seed, start_u, leaf_bufs, out);
    }

    /// Hash `n` (multiple of 4) inactive (zero-payload) 160-B G-valued folded leaves using
    /// the precomputed 2-block midstate (2 SHA-256 compressions per leaf instead of 4).
    pub fn hash_folded_inactive_g_batch(
        salt_seed: &[u8; 32],
        start_u: usize,
        out: &mut [[u8; 32]],
    ) {
        let n = out.len();
        debug_assert_eq!(n & 3, 0);
        let seed_v = seed_to_words(salt_seed);
        let mid = inactive_folded_g_midstate();
        let mid_v: [v128; 8] = core::array::from_fn(|i| u32x4_splat(mid[i]));
        let pad80 = u32x4_splat(0x0000_8000);
        let len_bits = u32x4_splat((194 * 8) as u32);
        let zero = u32x4_splat(0);

        for k in (0..n).step_by(4) {
            let salts_t = salts_x4_transposed(&seed_v, (start_u + k) as u32);
            let mut st = mid_v;
            let mut carry = zero;
            // Block 2: 34 zero bytes + first 30 bytes of salt
            let mut w = [zero; 16];
            for i in 0..8 {
                w[8 + i] = shift_feed(salts_t[i], &mut carry);
            }
            compress_x4(&mut st, &mut w);
            // Block 3: last 2 bytes of salt + 0x80 + bit length (194 * 8)
            let mut w = [zero; 16];
            w[0] = v128_or(carry, pad80);
            w[15] = len_bits;
            compress_x4(&mut st, &mut w);

            let out4: &mut [[u8; 32]; 4] = (&mut out[k..k + 4]).try_into().unwrap();
            store_state_x4(&st, out4);
        }
    }

    /// Reduce `2 * next_len` binary Merkle children in-place into `buf[0..next_len]`.
    pub fn reduce_binary_level_inplace(buf: &mut [[u8; 32]], next_len: usize) {
        let prefix = u32x4_splat((0x52u32 << 24) | (2u32 << 16));
        let pad80 = u32x4_splat(0x0000_8000);
        let len_bits = u32x4_splat((66 * 8) as u32);
        let zero = u32x4_splat(0);

        let vec_len = next_len & !3usize;
        for p in (0..vec_len).step_by(4) {
            let mut st = init_state();
            let mut carry = prefix;
            let mut w = [zero; 16];
            // Children pairs: (2p, 2p+1), (2p+2, 2p+3), (2p+4, 2p+5), (2p+6, 2p+7)
            let b = 2 * p;
            let c0 = buf[b].as_ptr();
            let c1 = buf[b + 2].as_ptr();
            let c2 = buf[b + 4].as_ptr();
            let c3 = buf[b + 6].as_ptr();
            // Left child (32 B) + right child (32 B) = 64 contiguous bytes per pair!
            for q in 0..4usize {
                let off = q * 16;
                let t =
                    unsafe { load4_be_t(c0.add(off), c1.add(off), c2.add(off), c3.add(off)) };
                w[4 * q] = shift_feed(t[0], &mut carry);
                w[4 * q + 1] = shift_feed(t[1], &mut carry);
                w[4 * q + 2] = shift_feed(t[2], &mut carry);
                w[4 * q + 3] = shift_feed(t[3], &mut carry);
            }
            compress_x4(&mut st, &mut w);

            let mut w = [zero; 16];
            w[0] = v128_or(carry, pad80);
            w[15] = len_bits;
            compress_x4(&mut st, &mut w);

            let mut out4 = [[0u8; 32]; 4];
            store_state_x4(&st, &mut out4);
            buf[p..p + 4].copy_from_slice(&out4);
        }
        // Tail (next_len = 1 or 2)
        for p in vec_len..next_len {
            let mut inp = [0u8; 66];
            inp[0] = 0x52;
            inp[1] = 2;
            inp[2..34].copy_from_slice(&buf[2 * p]);
            inp[34..66].copy_from_slice(&buf[2 * p + 1]);
            buf[p] = sha2::Sha256::digest(&inp).into();
        }
    }

    /// Reduce `4 * next_len` 4-ary Merkle children in-place into `buf[0..next_len]`.
    pub fn reduce_4ary_level_inplace(buf: &mut [[u8; 32]], next_len: usize) {
        let prefix = u32x4_splat((0x52u32 << 24) | (4u32 << 16));
        let pad80 = u32x4_splat(0x0000_8000);
        let len_bits = u32x4_splat((130 * 8) as u32);
        let zero = u32x4_splat(0);

        let vec_len = next_len & !3usize;
        for p in (0..vec_len).step_by(4) {
            let mut st = init_state();
            let mut carry = prefix;
            let b = 4 * p;
            let c0 = buf[b].as_ptr();
            let c1 = buf[b + 4].as_ptr();
            let c2 = buf[b + 8].as_ptr();
            let c3 = buf[b + 12].as_ptr();
            // 4 children = 128 contiguous bytes = 2 full blocks!
            for blk in 0..2usize {
                let mut w = [zero; 16];
                let boff = blk * 64;
                for q in 0..4usize {
                    let off = boff + q * 16;
                    let t = unsafe {
                        load4_be_t(c0.add(off), c1.add(off), c2.add(off), c3.add(off))
                    };
                    w[4 * q] = shift_feed(t[0], &mut carry);
                    w[4 * q + 1] = shift_feed(t[1], &mut carry);
                    w[4 * q + 2] = shift_feed(t[2], &mut carry);
                    w[4 * q + 3] = shift_feed(t[3], &mut carry);
                }
                compress_x4(&mut st, &mut w);
            }
            let mut w = [zero; 16];
            w[0] = v128_or(carry, pad80);
            w[15] = len_bits;
            compress_x4(&mut st, &mut w);

            let mut out4 = [[0u8; 32]; 4];
            store_state_x4(&st, &mut out4);
            buf[p..p + 4].copy_from_slice(&out4);
        }
        for p in vec_len..next_len {
            let mut inp = [0u8; 130];
            inp[0] = 0x52;
            inp[1] = 4;
            let b = 4 * p;
            inp[2..34].copy_from_slice(&buf[b]);
            inp[34..66].copy_from_slice(&buf[b + 1]);
            inp[66..98].copy_from_slice(&buf[b + 2]);
            inp[98..130].copy_from_slice(&buf[b + 3]);
            buf[p] = sha2::Sha256::digest(&inp).into();
        }
    }
}

#[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
mod sha256_fast {
    use super::{C1_LEAF_BYTES_K, C2_LEAF_BYTES_K, FOLDED_G_LEAF_BYTES_K, FOLDED_LEAF_BYTES_K};
    use sha2::{Digest as _, Sha256};
    #[inline(always)]
    pub fn sha256(bytes: &[u8]) -> [u8; 32] {
        use sha2::{Digest as _, Sha256};
        Sha256::digest(bytes).into()
    }

    #[inline(always)]
    fn salt_into(salt_buf: &mut [u8; 36], u: u32) -> [u8; 32] {
        salt_buf[32..36].copy_from_slice(&u.to_le_bytes());
        sha256(salt_buf)
    }

    pub fn hash_c1_leaves_batch(
        tag: u8,
        salt_seed: &[u8; 32],
        start_u: usize,
        leaf_bufs: &[u8],
        out: &mut [[u8; 32]],
    ) {
        let mut salt_buf = [0u8; 36];
        salt_buf[0..32].copy_from_slice(salt_seed);
        let mut msg = [0u8; 2 + C1_LEAF_BYTES_K + 32];
        msg[0] = 0x10;
        msg[1] = tag;
        for u in 0..out.len() {
            let salt = salt_into(&mut salt_buf, (start_u + u) as u32);
            msg[2..2 + C1_LEAF_BYTES_K]
                .copy_from_slice(&leaf_bufs[u * C1_LEAF_BYTES_K..(u + 1) * C1_LEAF_BYTES_K]);
            msg[2 + C1_LEAF_BYTES_K..].copy_from_slice(&salt);
            out[u] = sha256(&msg);
        }
    }

    pub fn hash_c2_leaves_batch(
        tag: u8,
        salt_seed: &[u8; 32],
        start_u: usize,
        leaf_bufs: &[u8],
        out: &mut [[u8; 32]],
    ) {
        let mut salt_buf = [0u8; 36];
        salt_buf[0..32].copy_from_slice(salt_seed);
        let mut msg = [0u8; 2 + C2_LEAF_BYTES_K + 32];
        msg[0] = 0x10;
        msg[1] = tag;
        for u in 0..out.len() {
            let salt = salt_into(&mut salt_buf, (start_u + u) as u32);
            msg[2..2 + C2_LEAF_BYTES_K]
                .copy_from_slice(&leaf_bufs[u * C2_LEAF_BYTES_K..(u + 1) * C2_LEAF_BYTES_K]);
            msg[2 + C2_LEAF_BYTES_K..].copy_from_slice(&salt);
            out[u] = sha256(&msg);
        }
    }

    pub fn hash_folded_active_batch(
        salt_seed: &[u8; 32],
        start_u: usize,
        leaf_bufs: &[u8],
        out: &mut [[u8; 32]],
    ) {
        let mut salt_buf = [0u8; 36];
        salt_buf[0..32].copy_from_slice(salt_seed);
        let mut msg = [0u8; 2 + FOLDED_LEAF_BYTES_K + 32];
        msg[0] = 0x10;
        msg[1] = 0x72;
        for u in 0..out.len() {
            let salt = salt_into(&mut salt_buf, (start_u + u) as u32);
            msg[2..2 + FOLDED_LEAF_BYTES_K].copy_from_slice(
                &leaf_bufs[u * FOLDED_LEAF_BYTES_K..(u + 1) * FOLDED_LEAF_BYTES_K],
            );
            msg[2 + FOLDED_LEAF_BYTES_K..].copy_from_slice(&salt);
            out[u] = sha256(&msg);
        }
    }

    pub fn hash_folded_inactive_batch(
        salt_seed: &[u8; 32],
        start_u: usize,
        out: &mut [[u8; 32]],
    ) {
        let mut salt_buf = [0u8; 36];
        salt_buf[0..32].copy_from_slice(salt_seed);
        // Precompute Block-0 midstate once using hardware-accelerated Sha256!
        let mut blk0 = [0u8; 64];
        blk0[0] = 0x10;
        blk0[1] = 0x72;
        let mut mid = Sha256::new();
        mid.update(&blk0);
        let mut tail = [0u8; 50]; // 18 zeros + 32 salt
        for u in 0..out.len() {
            let salt = salt_into(&mut salt_buf, (start_u + u) as u32);
            tail[18..50].copy_from_slice(&salt);
            let mut h = mid.clone();
            h.update(&tail);
            out[u] = h.finalize().into();
        }
    }

    #[inline]
    pub fn hash_folded_active_g_batch(
        salt_seed: &[u8; 32],
        start_u: usize,
        leaf_bufs: &[u8],
        out: &mut [[u8; 32]],
    ) {
        debug_assert_eq!(FOLDED_G_LEAF_BYTES_K, C2_LEAF_BYTES_K);
        hash_c2_leaves_batch(0x72, salt_seed, start_u, leaf_bufs, out);
    }

    pub fn hash_folded_inactive_g_batch(
        salt_seed: &[u8; 32],
        start_u: usize,
        out: &mut [[u8; 32]],
    ) {
        let mut salt_buf = [0u8; 36];
        salt_buf[0..32].copy_from_slice(salt_seed);
        let mut msg = [0u8; 2 + FOLDED_G_LEAF_BYTES_K + 32];
        msg[0] = 0x10;
        msg[1] = 0x72;
        for u in 0..out.len() {
            let salt = salt_into(&mut salt_buf, (start_u + u) as u32);
            msg[2 + FOLDED_G_LEAF_BYTES_K..].copy_from_slice(&salt);
            out[u] = sha256(&msg);
        }
    }

    pub fn reduce_binary_level_inplace(buf: &mut [[u8; 32]], next_len: usize) {
        let mut inp = [0u8; 66];
        inp[0] = 0x52;
        inp[1] = 2;
        for p in 0..next_len {
            inp[2..34].copy_from_slice(&buf[2 * p]);
            inp[34..66].copy_from_slice(&buf[2 * p + 1]);
            buf[p] = sha256(&inp);
        }
    }

    pub fn reduce_4ary_level_inplace(buf: &mut [[u8; 32]], next_len: usize) {
        let mut inp = [0u8; 130];
        inp[0] = 0x52;
        inp[1] = 4;
        for p in 0..next_len {
            let b = 4 * p;
            inp[2..34].copy_from_slice(&buf[b]);
            inp[34..66].copy_from_slice(&buf[b + 1]);
            inp[66..98].copy_from_slice(&buf[b + 2]);
            inp[98..130].copy_from_slice(&buf[b + 3]);
            buf[p] = sha256(&inp);
        }
    }
}

pub use sha256_fast::{
    hash_c1_leaves_batch, hash_c2_leaves_batch, hash_folded_active_batch,
    hash_folded_active_g_batch, hash_folded_inactive_batch, hash_folded_inactive_g_batch,
    reduce_4ary_level_inplace, reduce_binary_level_inplace,
};

/// Reduces a `buf` of `len` leaves in-place to a single subtree root using the fast SHA-256 kernel.
#[inline]
pub fn reduce_subtree_root_fast(buf: &mut [[u8; 32]], arity: usize, keep_level: usize) -> [u8; 32] {
    let mut len = buf.len();
    for _ in 0..keep_level {
        let next_len = len / arity;
        if arity == 2 {
            reduce_binary_level_inplace(buf, next_len);
        } else {
            reduce_4ary_level_inplace(buf, next_len);
        }
        len = next_len;
    }
    debug_assert_eq!(len, 1);
    buf[0]
}

/// Self-test verifying all SIMD/fast SHA-256 and M31x4 kernels against reference scalar code.
pub fn self_test_kernels() -> bool {
    // 1. M31x4 test
    let a = [0u32, 1, P_M31 - 1, 123_456_789];
    let b = [P_M31 - 1, 0, P_M31 - 1, 987_654_321];
    let va = M31x4::from_array(a);
    let vb = M31x4::from_array(b);
    let add_got = va.add(vb).to_array();
    let sub_got = va.sub(vb).to_array();
    let mul_got = va.mul_scalar(P_M31 - 2).to_array();
    for i in 0..4 {
        let ma = M31(a[i]);
        let mb = M31(b[i]);
        if add_got[i] != ma.add(mb).0
            || sub_got[i] != ma.sub(mb).0
            || mul_got[i] != ma.mul(M31(P_M31 - 2)).0
        {
            return false;
        }
    }

    // 2. SHA-256 batch tests vs scalar Sha256
    let seed = [0x3du8; 32];
    let ref_salt = |u: u32| -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(&seed);
        h.update(&u.to_le_bytes());
        h.finalize().into()
    };

    // C1
    let mut c1_in = vec![0u8; 4 * C1_LEAF_BYTES_K];
    for (i, b) in c1_in.iter_mut().enumerate() {
        *b = ((i * 37 + 13) & 0xff) as u8;
    }
    let mut c1_out = [[0u8; 32]; 4];
    hash_c1_leaves_batch(0x71, &seed, 100, &c1_in, &mut c1_out);
    for k in 0..4 {
        let s = ref_salt(100 + k as u32);
        let mut h = Sha256::new();
        h.update(&[0x10, 0x71]);
        h.update(&c1_in[k * C1_LEAF_BYTES_K..(k + 1) * C1_LEAF_BYTES_K]);
        h.update(&s);
        let exp: [u8; 32] = h.finalize().into();
        if c1_out[k] != exp {
            return false;
        }
    }

    // C2
    let mut c2_in = vec![0u8; 4 * C2_LEAF_BYTES_K];
    for (i, b) in c2_in.iter_mut().enumerate() {
        *b = ((i * 53 + 7) & 0xff) as u8;
    }
    let mut c2_out = [[0u8; 32]; 4];
    hash_c2_leaves_batch(0xf1, &seed, 200, &c2_in, &mut c2_out);
    for k in 0..4 {
        let s = ref_salt(200 + k as u32);
        let mut h = Sha256::new();
        h.update(&[0x10, 0xf1]);
        h.update(&c2_in[k * C2_LEAF_BYTES_K..(k + 1) * C2_LEAF_BYTES_K]);
        h.update(&s);
        let exp: [u8; 32] = h.finalize().into();
        if c2_out[k] != exp {
            return false;
        }
    }

    // Folded active
    let mut fa_in = vec![0u8; 4 * FOLDED_LEAF_BYTES_K];
    for (i, b) in fa_in.iter_mut().enumerate() {
        *b = ((i * 19 + 3) & 0xff) as u8;
    }
    let mut fa_out = [[0u8; 32]; 4];
    hash_folded_active_batch(&seed, 300, &fa_in, &mut fa_out);
    for k in 0..4 {
        let s = ref_salt(300 + k as u32);
        let mut h = Sha256::new();
        h.update(&[0x10, 0x72]);
        h.update(&fa_in[k * FOLDED_LEAF_BYTES_K..(k + 1) * FOLDED_LEAF_BYTES_K]);
        h.update(&s);
        let exp: [u8; 32] = h.finalize().into();
        if fa_out[k] != exp {
            return false;
        }
    }

    // Folded inactive
    let mut fi_out = [[0u8; 32]; 4];
    hash_folded_inactive_batch(&seed, 5_000_000, &mut fi_out);
    let zeros = [0u8; FOLDED_LEAF_BYTES_K];
    for k in 0..4 {
        let s = ref_salt(5_000_000 + k as u32);
        let mut h = Sha256::new();
        h.update(&[0x10, 0x72]);
        h.update(&zeros);
        h.update(&s);
        let exp: [u8; 32] = h.finalize().into();
        if fi_out[k] != exp {
            return false;
        }
    }

    // Folded G active (160 B)
    let mut fga_in = vec![0u8; 4 * FOLDED_G_LEAF_BYTES_K];
    for (i, b) in fga_in.iter_mut().enumerate() {
        *b = ((i * 23 + 17) & 0xff) as u8;
    }
    let mut fga_out = [[0u8; 32]; 4];
    hash_folded_active_g_batch(&seed, 400, &fga_in, &mut fga_out);
    for k in 0..4 {
        let s = ref_salt(400 + k as u32);
        let mut h = Sha256::new();
        h.update(&[0x10, 0x72]);
        h.update(&fga_in[k * FOLDED_G_LEAF_BYTES_K..(k + 1) * FOLDED_G_LEAF_BYTES_K]);
        h.update(&s);
        let exp: [u8; 32] = h.finalize().into();
        if fga_out[k] != exp {
            return false;
        }
    }

    // Folded G inactive (160 B zero payload, 2-block midstate)
    let mut fgi_out = [[0u8; 32]; 4];
    hash_folded_inactive_g_batch(&seed, 6_000_000, &mut fgi_out);
    let zeros_g = [0u8; FOLDED_G_LEAF_BYTES_K];
    for k in 0..4 {
        let s = ref_salt(6_000_000 + k as u32);
        let mut h = Sha256::new();
        h.update(&[0x10, 0x72]);
        h.update(&zeros_g);
        h.update(&s);
        let exp: [u8; 32] = h.finalize().into();
        if fgi_out[k] != exp {
            return false;
        }
    }

    // Binary Merkle parent
    let mut bin_buf = [[0u8; 32]; 8];
    for i in 0..8 {
        for j in 0..32 {
            bin_buf[i][j] = ((i * 29 + j * 11 + 5) & 0xff) as u8;
        }
    }
    let bin_orig = bin_buf;
    reduce_binary_level_inplace(&mut bin_buf, 4);
    for p in 0..4 {
        let mut h = Sha256::new();
        h.update(&[0x52, 2]);
        h.update(&bin_orig[2 * p]);
        h.update(&bin_orig[2 * p + 1]);
        let exp: [u8; 32] = h.finalize().into();
        if bin_buf[p] != exp {
            return false;
        }
    }

    // 4-ary Merkle parent
    let mut q_buf = [[0u8; 32]; 16];
    for i in 0..16 {
        for j in 0..32 {
            q_buf[i][j] = ((i * 41 + j * 13 + 9) & 0xff) as u8;
        }
    }
    let q_orig = q_buf;
    reduce_4ary_level_inplace(&mut q_buf, 4);
    for p in 0..4 {
        let mut h = Sha256::new();
        h.update(&[0x52, 4]);
        for s in 0..4 {
            h.update(&q_orig[4 * p + s]);
        }
        let exp: [u8; 32] = h.finalize().into();
        if q_buf[p] != exp {
            return false;
        }
    }

    true
}
