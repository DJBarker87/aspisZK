#!/usr/bin/env python3
"""Byte-identical SIMD128 + multithreaded prover speedup overlay for binary G-aff domains.

Applies cleanly on top of any binary G-aff opt7 tree (default b=24 or scaled by
domain2_scale.py to any b in 18..=24). Reads TREE_LEVELS from f5w24_format.rs
automatically, patches speed_kernels.rs with 160-byte G-valued folded leaf
hashing (reusing 194-byte C2 4-way SIMD128 SHA-256 for active leaves and a
2-block precomputed midstate for inactive leaves, cutting inactive compressions
from 4 to 2), and applies the SPEED.md prover kernels to f5w24_prover.rs:
  - 4-column SIMD128 M31/F/G LDE with half-multiplication butterflies (10 limbs
    of G-valued q1 packed into 3 M31x4 groups)
  - 4-way WASM SIMD128 SHA-256 with fused leaf salts and precomputed midstate
  - Deeper 256-leaf pruned subtrees (SUBTREE_BITS = 8, STREAM_BLOCK = 1024)
  - Zero-dependency multithreading (std::thread::scope natively, SharedArrayBuffer
    Web Workers on wasm32 +atomics)

Modifies ONLY prover-side files (`speed_kernels.rs`, `f5w24_prover.rs`, `lib.rs`).
Verifier, protocol, wire format, masking, and emitted proof bytes stay identical.

Usage:
    python3 docs/v2-128/domain2_speed.py [workspace_root]
"""

from pathlib import Path
import re
import sys


def rep_once(s: str, old: str, new: str, label: str = "") -> str:
    cnt = s.count(old)
    assert cnt == 1, f"{label}: expected 1 occurrence, got {cnt}: {old[:140]!r}"
    return s.replace(old, new, 1)


def detect_params(probe_src: Path) -> tuple[int, int]:
    fmt = (probe_src / "f5w24_format.rs").read_text()
    m_a = re.search(r"pub const TREE_ARITY: usize = (\d+);", fmt)
    m_l = re.search(r"pub const TREE_LEVELS: usize = (\d+);", fmt)
    assert m_a and m_l, "TREE_ARITY / TREE_LEVELS not found in f5w24_format.rs"
    arity = int(m_a.group(1))
    levels = int(m_l.group(1))
    assert arity == 2, f"domain2_speed.py expects binary TREE_ARITY=2, got {arity}"
    assert 16 <= levels <= 24, f"unsupported TREE_LEVELS={levels}"
    return arity, levels


def patch_speed_kernels(src_text: str) -> str:
    s = src_text
    # 1. Add FOLDED_G_LEAF_BYTES_K = 160 and inactive_folded_g_midstate()
    s = rep_once(
        s,
        "pub const FOLDED_LEAF_BYTES_K: usize = 4 * 20; // 80",
        "pub const FOLDED_LEAF_BYTES_K: usize = 4 * 20; // 80\n"
        "pub const FOLDED_G_LEAF_BYTES_K: usize = 4 * 40; // 160",
        "kernels const",
    )
    s = rep_once(
        s,
        "#[inline]\n"
        "pub fn inactive_folded_midstate() -> [u32; 8] {\n"
        "    let mut blk = [0u8; 64];\n"
        "    blk[0] = 0x10;\n"
        "    blk[1] = 0x72;\n"
        "    let mut st = SHA256_IV;\n"
        "    sha256_compress_scalar(&mut st, &blk);\n"
        "    st\n"
        "}",
        "#[inline]\n"
        "pub fn inactive_folded_midstate() -> [u32; 8] {\n"
        "    let mut blk = [0u8; 64];\n"
        "    blk[0] = 0x10;\n"
        "    blk[1] = 0x72;\n"
        "    let mut st = SHA256_IV;\n"
        "    sha256_compress_scalar(&mut st, &blk);\n"
        "    st\n"
        "}\n\n"
        "#[inline]\n"
        "pub fn inactive_folded_g_midstate() -> [u32; 8] {\n"
        "    let mut blk0 = [0u8; 64];\n"
        "    blk0[0] = 0x10;\n"
        "    blk0[1] = 0x72;\n"
        "    let blk1 = [0u8; 64];\n"
        "    let mut st = SHA256_IV;\n"
        "    sha256_compress_scalar(&mut st, &blk0);\n"
        "    sha256_compress_scalar(&mut st, &blk1);\n"
        "    st\n"
        "}",
        "kernels midstate_g",
    )
    # 2. Import inactive_folded_g_midstate in wasm32 simd128 module
    s = rep_once(
        s,
        "    use super::{\n"
        "        inactive_folded_midstate, C1_LEAF_BYTES_K, C2_LEAF_BYTES_K, FOLDED_LEAF_BYTES_K,\n"
        "        SHA256_IV, SHA256_K,\n"
        "    };",
        "    use super::{\n"
        "        inactive_folded_g_midstate, inactive_folded_midstate, C1_LEAF_BYTES_K, C2_LEAF_BYTES_K,\n"
        "        FOLDED_G_LEAF_BYTES_K, FOLDED_LEAF_BYTES_K, SHA256_IV, SHA256_K,\n"
        "    };",
        "kernels wasm imports",
    )
    # 3. Add hash_folded_active_g_batch and hash_folded_inactive_g_batch in wasm32 simd128 module
    s = rep_once(
        s,
        "    /// Reduce `2 * next_len` binary Merkle children in-place into `buf[0..next_len]`.",
        "    /// Hash `n` (multiple of 4) active G-valued folded leaves (each 160 B) with fused salts.\n"
        "    #[inline]\n"
        "    pub fn hash_folded_active_g_batch(\n"
        "        salt_seed: &[u8; 32],\n"
        "        start_u: usize,\n"
        "        leaf_bufs: &[u8],\n"
        "        out: &mut [[u8; 32]],\n"
        "    ) {\n"
        "        debug_assert_eq!(FOLDED_G_LEAF_BYTES_K, C2_LEAF_BYTES_K);\n"
        "        hash_c2_leaves_batch(0x72, salt_seed, start_u, leaf_bufs, out);\n"
        "    }\n\n"
        "    /// Hash `n` (multiple of 4) inactive (zero-payload) 160-B G-valued folded leaves using\n"
        "    /// the precomputed 2-block midstate (2 SHA-256 compressions per leaf instead of 4).\n"
        "    pub fn hash_folded_inactive_g_batch(\n"
        "        salt_seed: &[u8; 32],\n"
        "        start_u: usize,\n"
        "        out: &mut [[u8; 32]],\n"
        "    ) {\n"
        "        let n = out.len();\n"
        "        debug_assert_eq!(n & 3, 0);\n"
        "        let seed_v = seed_to_words(salt_seed);\n"
        "        let mid = inactive_folded_g_midstate();\n"
        "        let mid_v: [v128; 8] = core::array::from_fn(|i| u32x4_splat(mid[i]));\n"
        "        let pad80 = u32x4_splat(0x0000_8000);\n"
        "        let len_bits = u32x4_splat((194 * 8) as u32);\n"
        "        let zero = u32x4_splat(0);\n\n"
        "        for k in (0..n).step_by(4) {\n"
        "            let salts_t = salts_x4_transposed(&seed_v, (start_u + k) as u32);\n"
        "            let mut st = mid_v;\n"
        "            let mut carry = zero;\n"
        "            // Block 2: 34 zero bytes + first 30 bytes of salt\n"
        "            let mut w = [zero; 16];\n"
        "            for i in 0..8 {\n"
        "                w[8 + i] = shift_feed(salts_t[i], &mut carry);\n"
        "            }\n"
        "            compress_x4(&mut st, &mut w);\n"
        "            // Block 3: last 2 bytes of salt + 0x80 + bit length (194 * 8)\n"
        "            let mut w = [zero; 16];\n"
        "            w[0] = v128_or(carry, pad80);\n"
        "            w[15] = len_bits;\n"
        "            compress_x4(&mut st, &mut w);\n\n"
        "            let out4: &mut [[u8; 32]; 4] = (&mut out[k..k + 4]).try_into().unwrap();\n"
        "            store_state_x4(&st, out4);\n"
        "        }\n"
        "    }\n\n"
        "    /// Reduce `2 * next_len` binary Merkle children in-place into `buf[0..next_len]`.",
        "kernels wasm folded_g",
    )
    # 4. Add native hash_folded_active_g_batch and hash_folded_inactive_g_batch
    s = rep_once(
        s,
        "    use super::{C1_LEAF_BYTES_K, C2_LEAF_BYTES_K, FOLDED_LEAF_BYTES_K};",
        "    use super::{C1_LEAF_BYTES_K, C2_LEAF_BYTES_K, FOLDED_G_LEAF_BYTES_K, FOLDED_LEAF_BYTES_K};",
        "kernels native imports",
    )
    s = rep_once(
        s,
        "    pub fn reduce_binary_level_inplace(buf: &mut [[u8; 32]], next_len: usize) {\n"
        "        let mut inp = [0u8; 66];",
        "    #[inline]\n"
        "    pub fn hash_folded_active_g_batch(\n"
        "        salt_seed: &[u8; 32],\n"
        "        start_u: usize,\n"
        "        leaf_bufs: &[u8],\n"
        "        out: &mut [[u8; 32]],\n"
        "    ) {\n"
        "        debug_assert_eq!(FOLDED_G_LEAF_BYTES_K, C2_LEAF_BYTES_K);\n"
        "        hash_c2_leaves_batch(0x72, salt_seed, start_u, leaf_bufs, out);\n"
        "    }\n\n"
        "    pub fn hash_folded_inactive_g_batch(\n"
        "        salt_seed: &[u8; 32],\n"
        "        start_u: usize,\n"
        "        out: &mut [[u8; 32]],\n"
        "    ) {\n"
        "        let mut salt_buf = [0u8; 36];\n"
        "        salt_buf[0..32].copy_from_slice(salt_seed);\n"
        "        let mut blk0 = [0u8; 64];\n"
        "        blk0[0] = 0x10;\n"
        "        blk0[1] = 0x72;\n"
        "        let blk1 = [0u8; 64];\n"
        "        let mut mid = Sha256::new();\n"
        "        mid.update(&blk0);\n"
        "        mid.update(&blk1);\n"
        "        let mut tail = [0u8; 66]; // 34 zeros + 32 salt\n"
        "        for (u, dst) in out.iter_mut().enumerate() {\n"
        "            let salt = salt_into(&mut salt_buf, (start_u + u) as u32);\n"
        "            tail[34..66].copy_from_slice(&salt);\n"
        "            let mut h = mid.clone();\n"
        "            h.update(&tail);\n"
        "            *dst = h.finalize().into();\n"
        "        }\n"
        "    }\n\n"
        "    pub fn reduce_binary_level_inplace(buf: &mut [[u8; 32]], next_len: usize) {\n"
        "        let mut inp = [0u8; 66];",
        "kernels native folded_g",
    )
    # 5. Re-export the two new functions
    s = rep_once(
        s,
        "pub use sha256_fast::{\n"
        "    hash_c1_leaves_batch, hash_c2_leaves_batch, hash_folded_active_batch,\n"
        "    hash_folded_inactive_batch, reduce_4ary_level_inplace, reduce_binary_level_inplace,\n"
        "};",
        "pub use sha256_fast::{\n"
        "    hash_c1_leaves_batch, hash_c2_leaves_batch, hash_folded_active_batch,\n"
        "    hash_folded_active_g_batch, hash_folded_inactive_batch, hash_folded_inactive_g_batch,\n"
        "    reduce_4ary_level_inplace, reduce_binary_level_inplace,\n"
        "};",
        "kernels pub use",
    )
    # 6. Extend self_test_kernels() to verify 160-B active and inactive G-folded leaves
    s = rep_once(
        s,
        "    // Binary Merkle parent",
        "    // Folded G active (160 B)\n"
        "    let mut fga_in = vec![0u8; 4 * FOLDED_G_LEAF_BYTES_K];\n"
        "    for (i, b) in fga_in.iter_mut().enumerate() {\n"
        "        *b = ((i * 23 + 17) & 0xff) as u8;\n"
        "    }\n"
        "    let mut fga_out = [[0u8; 32]; 4];\n"
        "    hash_folded_active_g_batch(&seed, 400, &fga_in, &mut fga_out);\n"
        "    for k in 0..4 {\n"
        "        let s = ref_salt(400 + k as u32);\n"
        "        let mut h = Sha256::new();\n"
        "        h.update(&[0x10, 0x72]);\n"
        "        h.update(&fga_in[k * FOLDED_G_LEAF_BYTES_K..(k + 1) * FOLDED_G_LEAF_BYTES_K]);\n"
        "        h.update(&s);\n"
        "        let exp: [u8; 32] = h.finalize().into();\n"
        "        if fga_out[k] != exp {\n"
        "            return false;\n"
        "        }\n"
        "    }\n\n"
        "    // Folded G inactive (160 B zero payload, 2-block midstate)\n"
        "    let mut fgi_out = [[0u8; 32]; 4];\n"
        "    hash_folded_inactive_g_batch(&seed, 6_000_000, &mut fgi_out);\n"
        "    let zeros_g = [0u8; FOLDED_G_LEAF_BYTES_K];\n"
        "    for k in 0..4 {\n"
        "        let s = ref_salt(6_000_000 + k as u32);\n"
        "        let mut h = Sha256::new();\n"
        "        h.update(&[0x10, 0x72]);\n"
        "        h.update(&zeros_g);\n"
        "        h.update(&s);\n"
        "        let exp: [u8; 32] = h.finalize().into();\n"
        "        if fgi_out[k] != exp {\n"
        "            return false;\n"
        "        }\n"
        "    }\n\n"
        "    // Binary Merkle parent",
        "kernels self_test",
    )
    return s


def build_fast_pruned_tree_rs(levels: int) -> str:
    keep_level = 8
    top_levels = levels - keep_level
    return f'''const SUBTREE_BITS: usize = 8;
const SUBTREE_LEAVES: usize = 1 << SUBTREE_BITS; // 256 leaves per subtree
const TOP_LEAVES: usize = FIBRE_COUNT >> SUBTREE_BITS;
const KEEP_LEVEL: usize = {keep_level};
const SHIFT_PER_LEVEL: usize = 1;
const TOTAL_TREE_LEVELS: usize = {levels};
const TOP_TREE_LEVELS: usize = {top_levels};
const TREE_ARITY_LOCAL: usize = 2;

#[inline]
fn reduce_subtree_root<H: Digest32>(hash: H, buf: &mut [[u8; 32]], fast_sha: bool) -> [u8; 32] {{
    debug_assert_eq!(buf.len(), SUBTREE_LEAVES);
    if fast_sha {{
        return crate::speed_kernels::reduce_subtree_root_fast(buf, TREE_ARITY_LOCAL, KEEP_LEVEL);
    }}
    let prefix: [u8; 2] = [0x52, TREE_ARITY_LOCAL as u8];
    let mut len = SUBTREE_LEAVES;
    for _ in 0..KEEP_LEVEL {{
        let next_len = len / TREE_ARITY_LOCAL;
        for p in 0..next_len {{
            let base = p * TREE_ARITY_LOCAL;
            let g = &buf[base..base + TREE_ARITY_LOCAL];
            buf[p] = hash.digest(&[&prefix, &g[0], &g[1]]);
        }}
        len = next_len;
    }}
    debug_assert_eq!(len, 1);
    buf[0]
}}

struct LocalSubtree {{
    subtree_id: u32,
    levels: Vec<Vec<[u8; 32]>>,
    root: [u8; 32],
}}

impl LocalSubtree {{
    fn new<H: Digest32>(hash: H, subtree_id: u32, leaves: Vec<[u8; 32]>, fast_sha: bool) -> Self {{
        debug_assert_eq!(leaves.len(), SUBTREE_LEAVES);
        let prefix: [u8; 2] = [0x52, TREE_ARITY_LOCAL as u8];
        let mut levels = Vec::with_capacity(KEEP_LEVEL);
        levels.push(leaves);
        for d in 0..(KEEP_LEVEL - 1) {{
            let prev = &levels[d];
            let next_len = prev.len() / TREE_ARITY_LOCAL;
            let next = if fast_sha {{
                let mut tmp = prev.clone();
                crate::speed_kernels::reduce_binary_level_inplace(&mut tmp, next_len);
                tmp.truncate(next_len);
                tmp
            }} else {{
                let mut v = Vec::with_capacity(next_len);
                for g in prev.chunks_exact(TREE_ARITY_LOCAL) {{
                    v.push(hash.digest(&[&prefix, &g[0], &g[1]]));
                }}
                v
            }};
            levels.push(next);
        }}
        let top = &levels[KEEP_LEVEL - 1];
        debug_assert_eq!(top.len(), TREE_ARITY_LOCAL);
        let root = if fast_sha {{
            let mut tmp = top.clone();
            crate::speed_kernels::reduce_binary_level_inplace(&mut tmp, 1);
            tmp[0]
        }} else {{
            let g = &top[..TREE_ARITY_LOCAL];
            hash.digest(&[&prefix, &g[0], &g[1]])
        }};
        Self {{
            subtree_id,
            levels,
            root,
        }}
    }}
}}

struct PrunedArityTree {{
    levels: Vec<Vec<[u8; 32]>>,
}}

impl PrunedArityTree {{
    fn from_top_leaves<H: Digest32>(hash: H, top_leaves: Vec<[u8; 32]>, fast_sha: bool) -> Option<Self> {{
        if top_leaves.len() != TOP_LEAVES {{
            return None;
        }}
        let prefix: [u8; 2] = [0x52, TREE_ARITY_LOCAL as u8];
        let mut levels = Vec::with_capacity(TOP_TREE_LEVELS + 1);
        levels.push(top_leaves);
        for d in 0..TOP_TREE_LEVELS {{
            let prev = &levels[d];
            let next_len = prev.len() / TREE_ARITY_LOCAL;
            let next = if fast_sha {{
                let mut tmp = prev.clone();
                crate::speed_kernels::reduce_binary_level_inplace(&mut tmp, next_len);
                tmp.truncate(next_len);
                tmp
            }} else {{
                let mut v = Vec::with_capacity(next_len);
                for g in prev.chunks_exact(TREE_ARITY_LOCAL) {{
                    v.push(hash.digest(&[&prefix, &g[0], &g[1]]));
                }}
                v
            }};
            levels.push(next);
        }}
        Some(Self {{ levels }})
    }}

    fn root(&self) -> [u8; 32] {{
        self.levels[TOP_TREE_LEVELS][0]
    }}

    fn multiproof_recomputed<H, FLeaves>(
        &self,
        hash: H,
        indices: &[u32],
        fast_sha: bool,
        build_subtree_leaves: FLeaves,
    ) -> Option<Vec<u8>>
    where
        H: Digest32 + Sync,
        FLeaves: Fn(u32) -> Result<Vec<[u8; 32]>, Error> + Sync,
    {{
        if indices.is_empty()
            || indices.windows(2).any(|w| w[0] >= w[1])
            || (*indices.last().unwrap() as usize) >= FIBRE_COUNT
        {{
            return None;
        }}
        let mut sub_ids: Vec<u32> = indices.iter().map(|&idx| idx >> SUBTREE_BITS).collect();
        sub_ids.dedup();
        let count = sub_ids.len();
        let mut slots: Vec<Option<LocalSubtree>> = (0..count).map(|_| None).collect();
        let slots_ptr = crate::speed_kernels::DisjointMutPtr(slots.as_mut_ptr());
        let sub_ids_ref = &sub_ids;
        let top_ref = &self.levels[0];
        crate::speed_kernels::parallel_work(count, |next, total| {{
            loop {{
                let idx = next.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
                if idx >= total {{
                    break;
                }}
                let sid = sub_ids_ref[idx];
                if let Ok(leaves) = build_subtree_leaves(sid) {{
                    let local = LocalSubtree::new(hash, sid, leaves, fast_sha);
                    if local.root == top_ref[sid as usize] {{
                        unsafe {{ slots_ptr.write_at(idx, Some(local)); }}
                    }}
                }}
            }}
        }});
        let mut locals: Vec<LocalSubtree> = Vec::with_capacity(count);
        for slot in slots {{
            locals.push(slot?);
        }}

        let mut out = Vec::new();
        let mut row = indices.to_vec();
        for depth in 0..TOTAL_TREE_LEVELS {{
            let mut next = Vec::new();
            let mut i = 0;
            while i < row.len() {{
                let parent = row[i] >> SHIFT_PER_LEVEL;
                let base = parent << SHIFT_PER_LEVEL;
                for slot in 0..(TREE_ARITY_LOCAL as u32) {{
                    let child = base | slot;
                    if row.get(i) == Some(&child) {{
                        i += 1;
                    }} else if depth < KEEP_LEVEL {{
                        let shift = SHIFT_PER_LEVEL * (KEEP_LEVEL - depth);
                        let sid = child >> shift;
                        let local_idx = (child & ((1u32 << shift) - 1)) as usize;
                        let pos = locals.binary_search_by_key(&sid, |l| l.subtree_id).ok()?;
                        out.extend_from_slice(&locals[pos].levels[depth][local_idx]);
                    }} else {{
                        out.extend_from_slice(&self.levels[depth - KEEP_LEVEL][child as usize]);
                    }}
                }}
                next.push(parent);
            }}
            row = next;
        }}
        Some(out)
    }}
}}
'''


def build_fast_block_domain_rs(levels: int) -> str:
    rev_shift = 32 - levels
    coset = 1 << (28 - levels)
    step = 4 * coset
    return f'''const STREAM_BLOCK: usize = 1024; // 4 subtrees of 256 leaves; 512 KiB C1 buffer fits in L2 cache

/// Shared read-only low circle points (`len` entries, 8 KiB for 1024, 2 KiB for 256).
struct SharedLoPoints {{
    len: usize,
    lo_pts: Vec<aspis_core::field::CM31>,
}}

impl SharedLoPoints {{
    fn new(len: usize) -> Result<Self, Error> {{
        debug_assert!(len.is_power_of_two() && len >= 256);
        let g = aspis_core::field::CM31::new(M31(2), M31(1268011823));
        let mut lo_pts = Vec::with_capacity(len);
        for lo in 0..len {{
            let r = (lo as u32).reverse_bits() as u64 >> {rev_shift};
            lo_pts.push(g.pow({coset} + {step} * r));
        }}
        Ok(Self {{ len, lo_pts }})
    }}
}}

/// Per-worker factored block domain using half-twiddle tables (`lvl[2*j+1] == -lvl[2*j]`).
struct BlockDomainF5 {{
    len: usize,
    xy: Vec<Point<M31>>,
    lvl_even: [Vec<u32>; 8],
    lvl_tmp: Vec<M31>,
}}

impl BlockDomainF5 {{
    fn new(len: usize) -> Result<Self, Error> {{
        debug_assert!(len.is_power_of_two() && len >= 256);
        let xy = filled(len, Point {{ x: M31::ZERO, y: M31::ZERO }}).map_err(|_| Error::Allocation)?;
        let mut ev_vec = Vec::with_capacity(8);
        for d in 0..8usize {{
            ev_vec.push(filled((len >> d) >> 1, 0u32).map_err(|_| Error::Allocation)?);
        }}
        let lvl_even: [Vec<u32>; 8] = ev_vec.try_into().map_err(|_| Error::Allocation)?;
        let lvl_tmp = filled(len, M31::ZERO).map_err(|_| Error::Allocation)?;
        Ok(Self {{
            len,
            xy,
            lvl_even,
            lvl_tmp,
        }})
    }}

    fn fill_block(&mut self, shared: &SharedLoPoints, start: usize) {{
        debug_assert_eq!(self.len, shared.len);
        debug_assert_eq!(start & (self.len - 1), 0);
        let g = aspis_core::field::CM31::new(M31(2), M31(1268011823));
        let r_start = (start as u32).reverse_bits() as u64 >> {rev_shift};
        let hi_pt = g.pow({step} * r_start);
        for lo in 0..self.len {{
            let pt = shared.lo_pts[lo].mul(hi_pt);
            self.xy[lo] = Point {{ x: pt.a, y: pt.b }};
            let v0 = pt.a.mul(pt.a).double().sub(M31::ONE);
            self.lvl_tmp[lo] = v0;
            if (lo & 1) == 0 {{
                self.lvl_even[0][lo >> 1] = v0.0;
            }} else {{
                debug_assert_eq!(v0, M31::ZERO.sub(self.lvl_tmp[lo - 1]));
            }}
        }}
        let mut cur_len = self.len;
        for d in 0..7usize {{
            let next_len = cur_len >> 1;
            let dst_even = &mut self.lvl_even[d + 1];
            for j in 0..next_len {{
                let v = self.lvl_tmp[2 * j];
                let nv = v.mul(v).double().sub(M31::ONE);
                self.lvl_tmp[j] = nv;
                if (j & 1) == 0 {{
                    dst_even[j >> 1] = nv.0;
                }} else {{
                    debug_assert_eq!(nv, M31::ZERO.sub(self.lvl_tmp[j - 1]));
                }}
            }}
            cur_len = next_len;
        }}
    }}

    fn eval_256_m31x4(
        &self,
        coeffs: &[crate::speed_kernels::M31x4; 256],
        buf_a: &mut [crate::speed_kernels::M31x4],
        buf_b: &mut [crate::speed_kernels::M31x4],
    ) {{
        let n = self.len;
        let m = n >> 8;
        {{
            let tw7 = &self.lvl_even[7];
            for g in 0..128usize {{
                let aj = coeffs[((2 * g) as u8).reverse_bits() as usize];
                let bj = coeffs[((2 * g + 1) as u8).reverse_bits() as usize];
                let out = &mut buf_b[g * (2 * m)..(g + 1) * (2 * m)];
                for j in 0..m {{
                    let t = bj.mul_scalar(tw7[j]);
                    out[2 * j] = aj.add(t);
                    out[2 * j + 1] = aj.sub(t);
                }}
            }}
        }}
        let mut src: &mut [crate::speed_kernels::M31x4] = buf_b;
        let mut dst: &mut [crate::speed_kernels::M31x4] = buf_a;
        for depth in (0..7usize).rev() {{
            let num_groups = 1usize << depth;
            let chunk_len = n >> depth;
            let half_len = chunk_len >> 1;
            let tw = &self.lvl_even[depth];
            for g in 0..num_groups {{
                let a = &src[(2 * g) * half_len..(2 * g + 1) * half_len];
                let b = &src[(2 * g + 1) * half_len..(2 * g + 2) * half_len];
                let out = &mut dst[g * chunk_len..(g + 1) * chunk_len];
                for j in 0..half_len {{
                    let aj = a[j];
                    let t = b[j].mul_scalar(tw[j]);
                    out[2 * j] = aj.add(t);
                    out[2 * j + 1] = aj.sub(t);
                }}
            }}
            core::mem::swap(&mut src, &mut dst);
        }}
    }}
}}
'''


FAST_COMMITS_G_RS = r'''#[inline]
fn pack_c1_channel_coeffs(
    base_coeffs: &[[M31; 1024]; 27],
    d_coeffs: &[F; 1024],
    group: usize,
    s: usize,
) -> [crate::speed_kernels::M31x4; 256] {
    use crate::speed_kernels::M31x4;
    let c0 = group * 4;
    if group < 6 {
        let b0 = &base_coeffs[c0];
        let b1 = &base_coeffs[c0 + 1];
        let b2 = &base_coeffs[c0 + 2];
        let b3 = &base_coeffs[c0 + 3];
        core::array::from_fn(|j| {
            let idx = 4 * j + s;
            M31x4::from_array([b0[idx].0, b1[idx].0, b2[idx].0, b3[idx].0])
        })
    } else if group == 6 {
        let b0 = &base_coeffs[24];
        let b1 = &base_coeffs[25];
        let b2 = &base_coeffs[26];
        core::array::from_fn(|j| {
            let idx = 4 * j + s;
            M31x4::from_array([b0[idx].0, b1[idx].0, b2[idx].0, d_coeffs[idx].0[0]])
        })
    } else {
        core::array::from_fn(|j| {
            let idx = 4 * j + s;
            let dl = d_coeffs[idx].0;
            M31x4::from_array([dl[1], dl[2], dl[3], dl[4]])
        })
    }
}

#[inline]
fn pack_c2_channel_coeffs(
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    group: usize,
    s: usize,
) -> [crate::speed_kernels::M31x4; 256] {
    use crate::speed_kernels::M31x4;
    if group == 0 {
        core::array::from_fn(|j| {
            let l = h1_coeffs[4 * j + s].0;
            M31x4::from_array([l[0], l[1], l[2], l[3]])
        })
    } else if group == 1 {
        core::array::from_fn(|j| {
            let idx = 4 * j + s;
            let l1 = h1_coeffs[idx].0;
            let l2 = h2_coeffs[idx].0;
            M31x4::from_array([l1[4], l2[0], l2[1], l2[2]])
        })
    } else {
        core::array::from_fn(|j| {
            let l2 = h2_coeffs[4 * j + s].0;
            M31x4::from_array([l2[3], l2[4], 0, 0])
        })
    }
}

fn encode_c1_block_into<H: Digest32>(
    hash: H,
    fast_sha: bool,
    shared: &SharedLoPoints,
    dom: &mut BlockDomainF5,
    start: usize,
    c1_packed: &[[[crate::speed_kernels::M31x4; 256]; 4]; 8],
    salt_seed: &[u8; 32],
    leaf_bufs: &mut [u8],
    ch: &mut [Vec<crate::speed_kernels::M31x4>; 4],
    scratch: &mut [crate::speed_kernels::M31x4],
    out_leaves: &mut [[u8; 32]],
) {
    let n = dom.len;
    dom.fill_block(shared, start);
    for group in 0..8usize {
        for s in 0..4usize {
            dom.eval_256_m31x4(&c1_packed[group][s], &mut ch[s], scratch);
        }
        let col_off = group * 16;
        for u in 0..n {
            let vals = crate::speed_kernels::phi_inverse_m31x4(
                dom.xy[u].x,
                dom.xy[u].y,
                [ch[0][u], ch[1][u], ch[2][u], ch[3][u]],
            );
            let base = u * C1_LEAF_BYTES + col_off;
            vals[0].store_le_16(&mut leaf_bufs[base..base + 16]);
            vals[1].store_le_16(&mut leaf_bufs[base + C1_POINT_BYTES..base + C1_POINT_BYTES + 16]);
            vals[2].store_le_16(&mut leaf_bufs[base + 2 * C1_POINT_BYTES..base + 2 * C1_POINT_BYTES + 16]);
            vals[3].store_le_16(&mut leaf_bufs[base + 3 * C1_POINT_BYTES..base + 3 * C1_POINT_BYTES + 16]);
        }
    }
    if fast_sha {
        crate::speed_kernels::hash_c1_leaves_batch(
            merkle::C1_TAG,
            salt_seed,
            start,
            leaf_bufs,
            out_leaves,
        );
    } else {
        for u in 0..n {
            let salt = salt_at(hash, salt_seed, start + u);
            let leaf = &leaf_bufs[u * C1_LEAF_BYTES..(u + 1) * C1_LEAF_BYTES];
            out_leaves[u] = private_leaf_hash_with_digest(hash, merkle::C1_TAG, leaf, &salt);
        }
    }
}

fn commit_c1_f5<H: Digest32 + Sync>(
    hash: H,
    fast_sha: bool,
    shared: &SharedLoPoints,
    base_coeffs: &[[M31; 1024]; 27],
    d_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {
    use crate::speed_kernels::{parallel_work, DisjointMutPtr, M31x4};
    let c1_packed: Box<[[[M31x4; 256]; 4]; 8]> = Box::new(core::array::from_fn(|g| {
        core::array::from_fn(|s| pack_c1_channel_coeffs(base_coeffs, d_coeffs, g, s))
    }));
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let n = shared.len;
    let subtrees_per_block = n / SUBTREE_LEAVES;
    let num_blocks = FIBRE_COUNT / n;
    let top_ptr = DisjointMutPtr(top_leaves.as_mut_ptr());
    let c1_ref = &*c1_packed;
    let alloc_err = core::sync::atomic::AtomicBool::new(false);
    let err_ref = &alloc_err;

    parallel_work(num_blocks, |next, total| {
        let mut dom = match BlockDomainF5::new(n) {
            Ok(d) => d,
            Err(_) => { err_ref.store(true, core::sync::atomic::Ordering::Relaxed); return; }
        };
        let mut leaf_bufs = vec![0u8; n * C1_LEAF_BYTES];
        let mut ch: [Vec<M31x4>; 4] = [
            vec![M31x4::zero(); n],
            vec![M31x4::zero(); n],
            vec![M31x4::zero(); n],
            vec![M31x4::zero(); n],
        ];
        let mut scratch = vec![M31x4::zero(); n];
        let mut block_leaves = vec![[0u8; 32]; n];
        let mut sub_buf = vec![[0u8; 32]; SUBTREE_LEAVES];
        const CHUNK: usize = 4;
        loop {
            let b0 = next.fetch_add(CHUNK, core::sync::atomic::Ordering::Relaxed);
            if b0 >= total {
                break;
            }
            let b1 = (b0 + CHUNK).min(total);
            for blk in b0..b1 {
                let start = blk * n;
                encode_c1_block_into(
                    hash,
                    fast_sha,
                    shared,
                    &mut dom,
                    start,
                    c1_ref,
                    salt_seed,
                    &mut leaf_bufs,
                    &mut ch,
                    &mut scratch,
                    &mut block_leaves,
                );
                for sub in 0..subtrees_per_block {
                    let off = sub * SUBTREE_LEAVES;
                    sub_buf.copy_from_slice(&block_leaves[off..off + SUBTREE_LEAVES]);
                    let root = reduce_subtree_root(hash, &mut sub_buf, fast_sha);
                    let sid = (start + off) >> SUBTREE_BITS;
                    unsafe { top_ptr.write_at(sid, root); }
                }
            }
        }
    });
    if alloc_err.load(core::sync::atomic::Ordering::Relaxed) {
        return Err(Error::Allocation);
    }
    PrunedArityTree::from_top_leaves(hash, top_leaves, fast_sha).ok_or(Error::Allocation)
}

fn encode_c2_block_into<H: Digest32>(
    hash: H,
    fast_sha: bool,
    shared: &SharedLoPoints,
    dom: &mut BlockDomainF5,
    start: usize,
    c2_packed: &[[[crate::speed_kernels::M31x4; 256]; 4]; 3],
    salt_seed: &[u8; 32],
    leaf_bufs: &mut [u8],
    ch: &mut [Vec<crate::speed_kernels::M31x4>; 4],
    scratch: &mut [crate::speed_kernels::M31x4],
    out_leaves: &mut [[u8; 32]],
) {
    let n = dom.len;
    dom.fill_block(shared, start);
    for group in 0..3usize {
        for s in 0..4usize {
            dom.eval_256_m31x4(&c2_packed[group][s], &mut ch[s], scratch);
        }
        let col_off = group * 16;
        if group < 2 {
            for u in 0..n {
                let vals = crate::speed_kernels::phi_inverse_m31x4(
                    dom.xy[u].x,
                    dom.xy[u].y,
                    [ch[0][u], ch[1][u], ch[2][u], ch[3][u]],
                );
                let base = u * C2_LEAF_BYTES + col_off;
                vals[0].store_le_16(&mut leaf_bufs[base..base + 16]);
                vals[1].store_le_16(&mut leaf_bufs[base + C2_POINT_BYTES..base + C2_POINT_BYTES + 16]);
                vals[2].store_le_16(&mut leaf_bufs[base + 2 * C2_POINT_BYTES..base + 2 * C2_POINT_BYTES + 16]);
                vals[3].store_le_16(&mut leaf_bufs[base + 3 * C2_POINT_BYTES..base + 3 * C2_POINT_BYTES + 16]);
            }
        } else {
            for u in 0..n {
                let vals = crate::speed_kernels::phi_inverse_m31x4(
                    dom.xy[u].x,
                    dom.xy[u].y,
                    [ch[0][u], ch[1][u], ch[2][u], ch[3][u]],
                );
                let base = u * C2_LEAF_BYTES + col_off;
                vals[0].store_le_8(&mut leaf_bufs[base..base + 8]);
                vals[1].store_le_8(&mut leaf_bufs[base + C2_POINT_BYTES..base + C2_POINT_BYTES + 8]);
                vals[2].store_le_8(&mut leaf_bufs[base + 2 * C2_POINT_BYTES..base + 2 * C2_POINT_BYTES + 8]);
                vals[3].store_le_8(&mut leaf_bufs[base + 3 * C2_POINT_BYTES..base + 3 * C2_POINT_BYTES + 8]);
            }
        }
    }
    if fast_sha {
        crate::speed_kernels::hash_c2_leaves_batch(
            merkle::C2_TAG,
            salt_seed,
            start,
            leaf_bufs,
            out_leaves,
        );
    } else {
        for u in 0..n {
            let salt = salt_at(hash, salt_seed, start + u);
            let leaf = &leaf_bufs[u * C2_LEAF_BYTES..(u + 1) * C2_LEAF_BYTES];
            out_leaves[u] = private_leaf_hash_with_digest(hash, merkle::C2_TAG, leaf, &salt);
        }
    }
}

fn commit_c2_f5<H: Digest32 + Sync>(
    hash: H,
    fast_sha: bool,
    shared: &SharedLoPoints,
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {
    use crate::speed_kernels::{parallel_work, DisjointMutPtr, M31x4};
    let c2_packed: Box<[[[M31x4; 256]; 4]; 3]> = Box::new(core::array::from_fn(|g| {
        core::array::from_fn(|s| pack_c2_channel_coeffs(h1_coeffs, h2_coeffs, g, s))
    }));
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let n = shared.len;
    let subtrees_per_block = n / SUBTREE_LEAVES;
    let num_blocks = FIBRE_COUNT / n;
    let top_ptr = DisjointMutPtr(top_leaves.as_mut_ptr());
    let c2_ref = &*c2_packed;
    let alloc_err = core::sync::atomic::AtomicBool::new(false);
    let err_ref = &alloc_err;

    parallel_work(num_blocks, |next, total| {
        let mut dom = match BlockDomainF5::new(n) {
            Ok(d) => d,
            Err(_) => { err_ref.store(true, core::sync::atomic::Ordering::Relaxed); return; }
        };
        let mut leaf_bufs = vec![0u8; n * C2_LEAF_BYTES];
        let mut ch: [Vec<M31x4>; 4] = [
            vec![M31x4::zero(); n],
            vec![M31x4::zero(); n],
            vec![M31x4::zero(); n],
            vec![M31x4::zero(); n],
        ];
        let mut scratch = vec![M31x4::zero(); n];
        let mut block_leaves = vec![[0u8; 32]; n];
        let mut sub_buf = vec![[0u8; 32]; SUBTREE_LEAVES];
        const CHUNK: usize = 4;
        loop {
            let b0 = next.fetch_add(CHUNK, core::sync::atomic::Ordering::Relaxed);
            if b0 >= total {
                break;
            }
            let b1 = (b0 + CHUNK).min(total);
            for blk in b0..b1 {
                let start = blk * n;
                encode_c2_block_into(
                    hash,
                    fast_sha,
                    shared,
                    &mut dom,
                    start,
                    c2_ref,
                    salt_seed,
                    &mut leaf_bufs,
                    &mut ch,
                    &mut scratch,
                    &mut block_leaves,
                );
                for sub in 0..subtrees_per_block {
                    let off = sub * SUBTREE_LEAVES;
                    sub_buf.copy_from_slice(&block_leaves[off..off + SUBTREE_LEAVES]);
                    let root = reduce_subtree_root(hash, &mut sub_buf, fast_sha);
                    let sid = (start + off) >> SUBTREE_BITS;
                    unsafe { top_ptr.write_at(sid, root); }
                }
            }
        }
    });
    if alloc_err.load(core::sync::atomic::Ordering::Relaxed) {
        return Err(Error::Allocation);
    }
    PrunedArityTree::from_top_leaves(hash, top_leaves, fast_sha).ok_or(Error::Allocation)
}

#[inline]
fn pack_q1_g_coeffs(q1: &[G]) -> [[crate::speed_kernels::M31x4; 256]; 3] {
    use crate::speed_kernels::M31x4;
    let c0: [M31x4; 256] = core::array::from_fn(|j| {
        let l = q1[j].lo.0;
        M31x4::from_array([l[0], l[1], l[2], l[3]])
    });
    let c1: [M31x4; 256] = core::array::from_fn(|j| {
        let l = q1[j].lo.0;
        let h = q1[j].hi.0;
        M31x4::from_array([l[4], h[0], h[1], h[2]])
    });
    let c2: [M31x4; 256] = core::array::from_fn(|j| {
        let h = q1[j].hi.0;
        M31x4::from_array([h[3], h[4], 0, 0])
    });
    [c0, c1, c2]
}

fn commit_folded_g<H: Digest32 + Sync>(
    hash: H,
    fast_sha: bool,
    shared: &SharedLoPoints,
    q1: &[G],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {
    use crate::speed_kernels::{parallel_work, DisjointMutPtr, M31x4};
    let q1_packed = pack_q1_g_coeffs(q1);
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let n = shared.len; // 1024 fibres -> 256 folded leaves = 1 subtree
    debug_assert_eq!(n, 4 * SUBTREE_LEAVES);
    let active_subtrees = (FIBRE_COUNT >> 2) >> SUBTREE_BITS;
    let top_ptr = DisjointMutPtr(top_leaves.as_mut_ptr());
    let q1_ref = &q1_packed;
    let alloc_err = core::sync::atomic::AtomicBool::new(false);
    let err_ref = &alloc_err;

    parallel_work(TOP_LEAVES, |next, total| {
        let mut dom = match BlockDomainF5::new(n) {
            Ok(d) => d,
            Err(_) => { err_ref.store(true, core::sync::atomic::Ordering::Relaxed); return; }
        };
        let mut w0 = vec![M31x4::zero(); n];
        let mut w1 = vec![M31x4::zero(); n];
        let mut w2 = vec![M31x4::zero(); n];
        let mut scratch = vec![M31x4::zero(); n];
        let mut leaf_bufs = vec![0u8; SUBTREE_LEAVES * FOLDED_LEAF_BYTES];
        let mut sub_buf = vec![[0u8; 32]; SUBTREE_LEAVES];
        let zero_buf = [0u8; FOLDED_LEAF_BYTES];
        const CHUNK: usize = 16;
        loop {
            let s0 = next.fetch_add(CHUNK, core::sync::atomic::Ordering::Relaxed);
            if s0 >= total {
                break;
            }
            let s1 = (s0 + CHUNK).min(total);
            for sid in s0..s1 {
                let leaf_base = sid << SUBTREE_BITS;
                if sid < active_subtrees {
                    let start = leaf_base * 4;
                    dom.fill_block(shared, start);
                    dom.eval_256_m31x4(&q1_ref[0], &mut w0, &mut scratch);
                    dom.eval_256_m31x4(&q1_ref[1], &mut w1, &mut scratch);
                    dom.eval_256_m31x4(&q1_ref[2], &mut w2, &mut scratch);
                    for k in 0..SUBTREE_LEAVES {
                        let base = k * FOLDED_LEAF_BYTES;
                        for s in 0..4usize {
                            let idx = 4 * k + s;
                            let off = base + 40 * s;
                            w0[idx].store_le_16(&mut leaf_bufs[off..off + 16]);
                            w1[idx].store_le_16(&mut leaf_bufs[off + 16..off + 32]);
                            w2[idx].store_le_8(&mut leaf_bufs[off + 32..off + 40]);
                        }
                    }
                    if fast_sha {
                        crate::speed_kernels::hash_folded_active_g_batch(
                            salt_seed,
                            leaf_base,
                            &leaf_bufs,
                            &mut sub_buf,
                        );
                    } else {
                        for k in 0..SUBTREE_LEAVES {
                            let salt = salt_at(hash, salt_seed, leaf_base + k);
                            let leaf = &leaf_bufs[k * FOLDED_LEAF_BYTES..(k + 1) * FOLDED_LEAF_BYTES];
                            sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, leaf, &salt);
                        }
                    }
                } else if fast_sha {
                    crate::speed_kernels::hash_folded_inactive_g_batch(
                        salt_seed,
                        leaf_base,
                        &mut sub_buf,
                    );
                } else {
                    for k in 0..SUBTREE_LEAVES {
                        let salt = salt_at(hash, salt_seed, leaf_base + k);
                        sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salt);
                    }
                }
                let root = reduce_subtree_root(hash, &mut sub_buf, fast_sha);
                unsafe { top_ptr.write_at(sid, root); }
            }
        }
    });
    if alloc_err.load(core::sync::atomic::Ordering::Relaxed) {
        return Err(Error::Allocation);
    }
    PrunedArityTree::from_top_leaves(hash, top_leaves, fast_sha).ok_or(Error::Allocation)
}

fn subtree_c1_leaves<H: Digest32>(
    hash: H,
    fast_sha: bool,
    shared256: &SharedLoPoints,
    base_coeffs: &[[M31; 1024]; 27],
    d_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {
    use crate::speed_kernels::M31x4;
    let n = SUBTREE_LEAVES;
    let start = (sid as usize) << SUBTREE_BITS;
    let c1_packed: [[[M31x4; 256]; 4]; 8] = core::array::from_fn(|g| {
        core::array::from_fn(|s| pack_c1_channel_coeffs(base_coeffs, d_coeffs, g, s))
    });
    let mut dom = BlockDomainF5::new(n)?;
    let mut leaf_bufs = vec![0u8; n * C1_LEAF_BYTES];
    let mut ch: [Vec<M31x4>; 4] = [
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
    ];
    let mut scratch = vec![M31x4::zero(); n];
    let mut leaves = vec![[0u8; 32]; n];
    encode_c1_block_into(
        hash,
        fast_sha,
        shared256,
        &mut dom,
        start,
        &c1_packed,
        salt_seed,
        &mut leaf_bufs,
        &mut ch,
        &mut scratch,
        &mut leaves,
    );
    Ok(leaves)
}

fn subtree_c2_leaves<H: Digest32>(
    hash: H,
    fast_sha: bool,
    shared256: &SharedLoPoints,
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {
    use crate::speed_kernels::M31x4;
    let n = SUBTREE_LEAVES;
    let start = (sid as usize) << SUBTREE_BITS;
    let c2_packed: [[[M31x4; 256]; 4]; 3] = core::array::from_fn(|g| {
        core::array::from_fn(|s| pack_c2_channel_coeffs(h1_coeffs, h2_coeffs, g, s))
    });
    let mut dom = BlockDomainF5::new(n)?;
    let mut leaf_bufs = vec![0u8; n * C2_LEAF_BYTES];
    let mut ch: [Vec<M31x4>; 4] = [
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
    ];
    let mut scratch = vec![M31x4::zero(); n];
    let mut leaves = vec![[0u8; 32]; n];
    encode_c2_block_into(
        hash,
        fast_sha,
        shared256,
        &mut dom,
        start,
        &c2_packed,
        salt_seed,
        &mut leaf_bufs,
        &mut ch,
        &mut scratch,
        &mut leaves,
    );
    Ok(leaves)
}

fn subtree_folded_leaves_g<H: Digest32>(
    hash: H,
    fast_sha: bool,
    shared1024: &SharedLoPoints,
    q1: &[G],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {
    use crate::speed_kernels::M31x4;
    let leaf_base = (sid as usize) << SUBTREE_BITS;
    let mut leaves = vec![[0u8; 32]; SUBTREE_LEAVES];
    if leaf_base >= (FIBRE_COUNT >> 2) {
        if fast_sha {
            crate::speed_kernels::hash_folded_inactive_g_batch(salt_seed, leaf_base, &mut leaves);
        } else {
            let zero_buf = [0u8; FOLDED_LEAF_BYTES];
            for k in 0..SUBTREE_LEAVES {
                let salt = salt_at(hash, salt_seed, leaf_base + k);
                leaves[k] = private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salt);
            }
        }
        return Ok(leaves);
    }
    let start = leaf_base * 4;
    let n = shared1024.len; // 1024 = 4 * SUBTREE_LEAVES
    let q1_packed = pack_q1_g_coeffs(q1);
    let mut dom = BlockDomainF5::new(n)?;
    dom.fill_block(shared1024, start);
    let mut w0 = vec![M31x4::zero(); n];
    let mut w1 = vec![M31x4::zero(); n];
    let mut w2 = vec![M31x4::zero(); n];
    let mut scratch = vec![M31x4::zero(); n];
    dom.eval_256_m31x4(&q1_packed[0], &mut w0, &mut scratch);
    dom.eval_256_m31x4(&q1_packed[1], &mut w1, &mut scratch);
    dom.eval_256_m31x4(&q1_packed[2], &mut w2, &mut scratch);
    let mut leaf_bufs = vec![0u8; SUBTREE_LEAVES * FOLDED_LEAF_BYTES];
    for k in 0..SUBTREE_LEAVES {
        let base = k * FOLDED_LEAF_BYTES;
        for s in 0..4usize {
            let idx = 4 * k + s;
            let off = base + 40 * s;
            w0[idx].store_le_16(&mut leaf_bufs[off..off + 16]);
            w1[idx].store_le_16(&mut leaf_bufs[off + 16..off + 32]);
            w2[idx].store_le_8(&mut leaf_bufs[off + 32..off + 40]);
        }
    }
    if fast_sha {
        crate::speed_kernels::hash_folded_active_g_batch(salt_seed, leaf_base, &leaf_bufs, &mut leaves);
    } else {
        for k in 0..SUBTREE_LEAVES {
            let salt = salt_at(hash, salt_seed, leaf_base + k);
            let leaf = &leaf_bufs[k * FOLDED_LEAF_BYTES..(k + 1) * FOLDED_LEAF_BYTES];
            leaves[k] = private_leaf_hash_with_digest(hash, 0x72, leaf, &salt);
        }
    }
    Ok(leaves)
}

'''


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    probe_src = root / "crates/aspis-r1-cost-probe/src"
    _, levels = detect_params(probe_src)

    # Locate speed_kernels.rs in workspace root or alongside this script
    kernels_src = root / "speed_kernels.rs"
    if not kernels_src.exists():
        kernels_src = Path(__file__).resolve().parent / "speed_kernels.rs"
    assert kernels_src.exists(), "speed_kernels.rs not found"
    (probe_src / "speed_kernels.rs").write_text(patch_speed_kernels(kernels_src.read_text()))

    lib_path = probe_src / "lib.rs"
    lib = lib_path.read_text()
    feat_line = '#![cfg_attr(all(target_arch = "wasm32", target_feature = "atomics"), feature(stdarch_wasm_atomic_wait))]\n'
    if "stdarch_wasm_atomic_wait" not in lib:
        lib = feat_line + lib
    export_line = '#[cfg(feature = "prover")]\npub mod speed_kernels;\n'
    if "pub mod speed_kernels;" not in lib:
        lib = lib + "\n" + export_line
    lib_path.write_text(lib)

    prover_path = probe_src / "f5w24_prover.rs"
    pr = prover_path.read_text()

    # 1. Replace PrunedArityTree block
    pt_start = pr.index("const SUBTREE_BITS: usize = 10;")
    pt_end = pr.index("const MAX_ATTEMPTS: u8 = 8;", pt_start)
    pr = pr[:pt_start] + build_fast_pruned_tree_rs(levels) + "\n" + pr[pt_end:]

    # 2. Replace BlockDomainF5 + phi_inverse_f_m31 block
    bd_start = pr.index("const STREAM_BLOCK: usize = 4096;")
    bd_end = pr.index("fn eval_q1_at_g(", bd_start)
    pr = pr[:bd_start] + build_fast_block_domain_rs(levels) + "\n" + pr[bd_end:]

    # 3. Replace commit_c1..subtree_folded_leaves_g block
    cm_start = pr.index("fn encode_c1_block_into<H: Digest32>(")
    cm_end = pr.index("fn open_fibre_f5(", cm_start)
    pr = pr[:cm_start] + FAST_COMMITS_G_RS + pr[cm_end:]

    # 4. Update prove_f5w24_attempt signature and calls
    pr = rep_once(
        pr,
        "fn prove_f5w24_attempt<H: Digest32>(\n"
        "    public: &PairForestTerminalStatement24,\n"
        "    trace: &Trace24,\n"
        "    dom4: &mut BlockDomainF5,\n"
        "    dom1: &mut BlockDomainF5,\n"
        "    hash: H,\n"
        "    raw_hash: HashFn,\n"
        "    seed: &[u8; 32],\n"
        ") -> Result<(Vec<u8>, [usize; 3]), Error> {",
        "fn prove_f5w24_attempt<H: Digest32 + Sync>(\n"
        "    public: &PairForestTerminalStatement24,\n"
        "    trace: &Trace24,\n"
        "    shared1024: &SharedLoPoints,\n"
        "    shared256: &SharedLoPoints,\n"
        "    hash: H,\n"
        "    raw_hash: HashFn,\n"
        "    seed: &[u8; 32],\n"
        ") -> Result<(Vec<u8>, [usize; 3]), Error> {\n"
        "    let fast_sha = (raw_hash as usize) == (aspis_prover::HOST_HASH as usize);",
        "prover attempt sig",
    )
    pr = rep_once(
        pr,
        "    let c1_tree = commit_c1_f5(hash, dom4, &base_coeffs, &d_coeffs, &c1_salt_seed)?;",
        "    let c1_tree = commit_c1_f5(hash, fast_sha, shared1024, &base_coeffs, &d_coeffs, &c1_salt_seed)?;",
        "prover commit_c1",
    )
    pr = rep_once(
        pr,
        "    let c2_tree = commit_c2_f5(hash, dom4, &h1_coeffs, &h2_coeffs, &c2_salt_seed)?;",
        "    let c2_tree = commit_c2_f5(hash, fast_sha, shared1024, &h1_coeffs, &h2_coeffs, &c2_salt_seed)?;",
        "prover commit_c2",
    )
    pr = rep_once(
        pr,
        "    let folded_tree = commit_folded_g(hash, dom4, &q1, &folded_salt_seed)?;",
        "    let folded_tree = commit_folded_g(hash, fast_sha, shared1024, &q1, &folded_salt_seed)?;",
        "prover commit_folded_g",
    )
    pr = rep_once(
        pr,
        r'''    let mp_c1 = c1_tree
        .multiproof_recomputed(hash, &c_indices, |sid| {
            subtree_c1_leaves(hash, dom1, &base_coeffs, &d_coeffs, &c1_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;
    drop(c1_tree);
    let mp_c2 = c2_tree
        .multiproof_recomputed(hash, &c_indices, |sid| {
            subtree_c2_leaves(hash, dom1, &h1_coeffs, &h2_coeffs, &c2_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;
    drop(c2_tree);
    let mp_f = folded_tree
        .multiproof_recomputed(hash, &f_indices, |sid| {
            subtree_folded_leaves_g(hash, dom4, &q1, &folded_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;''',
        r'''    let mp_c1 = c1_tree
        .multiproof_recomputed(hash, &c_indices, fast_sha, |sid| {
            subtree_c1_leaves(hash, fast_sha, shared256, &base_coeffs, &d_coeffs, &c1_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;
    drop(c1_tree);
    let mp_c2 = c2_tree
        .multiproof_recomputed(hash, &c_indices, fast_sha, |sid| {
            subtree_c2_leaves(hash, fast_sha, shared256, &h1_coeffs, &h2_coeffs, &c2_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;
    drop(c2_tree);
    let mp_f = folded_tree
        .multiproof_recomputed(hash, &f_indices, fast_sha, |sid| {
            subtree_folded_leaves_g(hash, fast_sha, shared1024, &q1, &folded_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;''',
        "prover multiproofs",
    )
    pr = rep_once(
        pr,
        "    let mut dom4 = BlockDomainF5::new(STREAM_BLOCK)?;\n"
        "    let mut dom1 = BlockDomainF5::new(SUBTREE_LEAVES)?;",
        "    let shared1024 = SharedLoPoints::new(STREAM_BLOCK)?;\n"
        "    let shared256 = SharedLoPoints::new(SUBTREE_LEAVES)?;",
        "prover shared doms",
    )
    pr = rep_once(
        pr,
        "        match prove_f5w24_attempt(public, trace, &mut dom4, &mut dom1, hash, raw_hash, &seed) {",
        "        match prove_f5w24_attempt(public, trace, &shared1024, &shared256, hash, raw_hash, &seed) {",
        "prover attempt call",
    )

    prover_path.write_text(pr)
    print(f"domain2_speed.py applied cleanly (levels={levels}, binary G-aff, SUBTREE_LEAVES=256, STREAM_BLOCK=1024).")


if __name__ == "__main__":
    main()
