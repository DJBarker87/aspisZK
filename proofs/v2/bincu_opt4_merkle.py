#!/usr/bin/env python3
r"""Opt 4: Protocol-preserving binary Merkle optimization in `f5w24_one_tx.rs`.

Because Solana's `sol_sha256` syscall bills `85 + sum_s max(10, s.len() / 2)` CU per call,
passing 3 slices `[&[0x52, 2], left32, right32]` pays `85 + 10 + 16 + 16 = 127` CU (9 CU
wasted on the 2-byte prefix slice) plus a 32-byte `val[w] = tmp` copy on every parent.

This overlay keeps the exact wire format and exact SHA-256 preimage `[0x52, 2] || left32 || right32`:
  - Stores nodes in 8-byte-aligned 40-byte ping-pong buffers `PrefixedNode([u8; 40])` with
    `[6..8] = [0x52, 2]` initialized once and the 32-byte digest at `[8..40]`.
  - Passes 2 slices `[&src[i][6..40] (34 B), right32 (32 B)]` -> `85 + 17 + 16 = 118` CU (-9 CU/call)
    for every internal pair and every left-child parent, writing straight into `dst[w][8..40]`
    with zero `tmp` copy.
  - For right-child parents (`cur & 1 == 1`), copies the 32-byte sibling into an aligned
    pre-prefixed `sib_buf[8..40]` and passes 2 slices `[&sib_buf[6..40], &src[i][8..40]]`.
  - Drops the redundant `(ix[i] & 1) != 0 || (ix[i+1] & 1) != 1` check (strictly increasing `ix`
    with equal `>> 1` implies `2p` and `2p + 1`).
  - Hashes leaves directly into `buf_a[d][8..40]` via `digest_into` and uses 2 slices for the
    contiguous `folded_value || folded_salt` (192 B) leaf.

Protocol-preserving: zero change to proof bytes, transcript, or verification equations.
Usage: python3 bincu_opt4_merkle.py [workspace_root]
"""
from pathlib import Path
import sys


OLD_MERKLE = r'''#[inline(always)]
fn batch_leaf_f5<H: Digest32>(hash: H, tree: usize, q: &[u8]) -> [u8; 32] {
    match tree {
        0 => private_leaf_hash_with_digest(
            hash,
            merkle::C1_TAG,
            &q[..C1_LEAF_BYTES],
            q[C1_LEAF_BYTES + C2_LEAF_BYTES..C1_LEAF_BYTES + C2_LEAF_BYTES + 32]
                .try_into()
                .unwrap(),
        ),
        1 => private_leaf_hash_with_digest(
            hash,
            merkle::C2_TAG,
            &q[C1_LEAF_BYTES..C1_LEAF_BYTES + C2_LEAF_BYTES],
            q[C1_LEAF_BYTES + C2_LEAF_BYTES + 32..C1_LEAF_BYTES + C2_LEAF_BYTES + 64]
                .try_into()
                .unwrap(),
        ),
        _ => {
            const FOLD_OFF: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 64;
            private_leaf_hash_with_digest(
                hash,
                0x72,
                &q[FOLD_OFF..FOLD_OFF + FOLDED_LEAF_BYTES],
                q[FOLD_OFF + FOLDED_LEAF_BYTES..FOLD_OFF + FOLDED_LEAF_BYTES + 32]
                    .try_into()
                    .unwrap(),
            )
        }
    }
}

#[inline(never)]
pub fn verify_parents_f5<H: Digest32>(
    hash: H,
    root: &[u8; 32],
    ix: &mut [u32; QUERIES],
    val: &mut [[u8; 32]; QUERIES],
    mut n: usize,
    nodes: &[u8],
) -> Result<(), Error> {
    if n == 0 || n > QUERIES || ix[n - 1] >= (1u32 << 24) {
        return Err(Error::Parse);
    }
    let mut chk = 1usize;
    while chk < n {
        if ix[chk - 1] >= ix[chk] {
            return Err(Error::Parse);
        }
        chk += 1;
    }
    let mut at = 0usize;
    let prefix2: [u8; 2] = [0x52, 2];
    let mut tmp = [0u8; 32];
    for _level in 0..24 {
        let mut i = 0usize;
        let mut w = 0usize;
        while i < n {
            let parent = ix[i] >> 1;
            if i + 1 < n && (ix[i + 1] >> 1) == parent {
                if (ix[i] & 1) != 0 || (ix[i + 1] & 1) != 1 {
                    return Err(Error::Parse);
                }
                hash.digest_into(&[&prefix2, &val[i], &val[i + 1]], &mut tmp);
                val[w] = tmp;
                ix[w] = parent;
                w += 1;
                i += 2;
            } else {
                let sib = nodes.get(at..at + 32).ok_or(Error::Parse)?;
                if (ix[i] & 1) == 0 {
                    hash.digest_into(&[&prefix2, &val[i], sib], &mut tmp);
                } else {
                    hash.digest_into(&[&prefix2, sib, &val[i]], &mut tmp);
                }
                val[w] = tmp;
                at += 32;
                ix[w] = parent;
                w += 1;
                i += 1;
            }
        }
        n = w;
    }
    if n != 1 || ix[0] != 0 || val[0] != *root {
        return Err(Error::Merkle);
    }
    if nodes[at..]
        .chunks_exact(8)
        .any(|b| u64::from_le_bytes(b.try_into().unwrap()) != 0)
    {
        return Err(Error::Parse);
    }
    Ok(())
}

fn merged_keys_f5(queries: &[u32; QUERIES]) -> [u64; QUERIES] {
    let mut keys = [0u64; QUERIES];
    for i in 0..QUERIES {
        keys[i] = (u64::from(queries[i]) << 8) | i as u64;
    }
    for i in 1..QUERIES {
        let mut j = i;
        while j > 0 && keys[j - 1] > keys[j] {
            keys.swap(j - 1, j);
            j -= 1;
        }
    }
    keys
}

#[inline(always)]
fn merged_tree_f5<H: Digest32>(
    proof: &[u8],
    keys: &[u64; QUERIES],
    root: &[u8; 32],
    tree: usize,
    hash: H,
) -> Result<(), Error> {
    let mut idx = [0u32; multiproof::MAX_MERGED];
    let mut val = [[0u8; 32]; multiproof::MAX_MERGED];
    let mut d = 0usize;
    for &key in keys {
        let index = (key >> 8) as u32;
        let qi = (key & 0xff) as usize;
        let q = &proof[OFF_OPENINGS + qi * OPENING_BYTES..OFF_OPENINGS + (qi + 1) * OPENING_BYTES];
        let leaf = batch_leaf_f5(hash, tree, q);
        if d > 0 && idx[d - 1] == index {
            if val[d - 1] != leaf {
                return Err(Error::Merkle);
            }
            continue;
        }
        idx[d] = index;
        val[d] = leaf;
        d += 1;
    }
    let nodes = &proof[slot_offset(tree)..slot_offset(tree + 1)];
    verify_parents_f5(hash, root, &mut idx, &mut val, d, nodes)
}'''

NEW_MERKLE = r'''#[repr(C, align(8))]
#[derive(Clone, Copy)]
struct PrefixedNode([u8; 40]);

impl PrefixedNode {
    #[inline(always)]
    const fn new_parent_prefixed() -> Self {
        let mut b = [0u8; 40];
        b[6] = 0x52;
        b[7] = 2;
        Self(b)
    }

    #[inline(always)]
    fn digest_mut(&mut self) -> &mut [u8; 32] {
        (&mut self.0[8..40]).try_into().unwrap()
    }
}

#[inline(always)]
fn batch_leaf_into_f5<H: Digest32>(hash: H, tree: usize, q: &[u8], out: &mut [u8; 32]) {
    match tree {
        0 => {
            let tag: [u8; 2] = [0x10, merkle::C1_TAG];
            hash.digest_into(
                &[
                    &tag,
                    &q[..C1_LEAF_BYTES],
                    &q[C1_LEAF_BYTES + C2_LEAF_BYTES..C1_LEAF_BYTES + C2_LEAF_BYTES + 32],
                ],
                out,
            );
        }
        1 => {
            let tag: [u8; 2] = [0x10, merkle::C2_TAG];
            hash.digest_into(
                &[
                    &tag,
                    &q[C1_LEAF_BYTES..C1_LEAF_BYTES + C2_LEAF_BYTES],
                    &q[C1_LEAF_BYTES + C2_LEAF_BYTES + 32..C1_LEAF_BYTES + C2_LEAF_BYTES + 64],
                ],
                out,
            );
        }
        _ => {
            // Folded leaf value (160 B) and salt (32 B) are contiguous on the wire -> 2 slices.
            const FOLD_OFF: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 64;
            let tag: [u8; 2] = [0x10, 0x72];
            hash.digest_into(&[&tag, &q[FOLD_OFF..FOLD_OFF + FOLDED_LEAF_BYTES + 32]], out);
        }
    }
}

#[inline(never)]
fn verify_parents_prefixed_f5<H: Digest32>(
    hash: H,
    root: &[u8; 32],
    ix: &mut [u32; QUERIES],
    buf_a: &mut [PrefixedNode; QUERIES],
    mut n: usize,
    nodes: &[u8],
) -> Result<(), Error> {
    if n == 0 || n > QUERIES || ix[n - 1] >= (1u32 << 24) {
        return Err(Error::Parse);
    }
    let mut chk = 1usize;
    while chk < n {
        if ix[chk - 1] >= ix[chk] {
            return Err(Error::Parse);
        }
        chk += 1;
    }
    let mut buf_b = [PrefixedNode::new_parent_prefixed(); QUERIES];
    let mut sib_buf = PrefixedNode::new_parent_prefixed();
    let mut at = 0usize;
    let nodes_len = nodes.len();

    let mut level = 0usize;
    while level < 24 {
        let (src, dst): (&[PrefixedNode; QUERIES], &mut [PrefixedNode; QUERIES]) =
            if (level & 1) == 0 {
                (buf_a, &mut buf_b)
            } else {
                (&buf_b, buf_a)
            };
        let mut i = 0usize;
        let mut w = 0usize;
        while i < n {
            let cur = ix[i];
            let parent = cur >> 1;
            let out = dst[w].digest_mut();
            if i + 1 < n && (ix[i + 1] >> 1) == parent {
                // Strictly increasing `ix` guarantees cur == 2*parent and ix[i+1] == 2*parent + 1.
                hash.digest_into(&[&src[i].0[6..40], &src[i + 1].0[8..40]], out);
                ix[w] = parent;
                w += 1;
                i += 2;
            } else {
                let next_at = at + 32;
                if next_at > nodes_len {
                    return Err(Error::Parse);
                }
                let sib = &nodes[at..next_at];
                if (cur & 1) == 0 {
                    hash.digest_into(&[&src[i].0[6..40], sib], out);
                } else {
                    sib_buf.0[8..40].copy_from_slice(sib);
                    hash.digest_into(&[&sib_buf.0[6..40], &src[i].0[8..40]], out);
                }
                at = next_at;
                ix[w] = parent;
                w += 1;
                i += 1;
            }
        }
        n = w;
        level += 1;
    }
    if n != 1 || ix[0] != 0 || &buf_a[0].0[8..40] != root {
        return Err(Error::Merkle);
    }
    let mut rem = &nodes[at..];
    while rem.len() >= 8 {
        if u64::from_le_bytes([rem[0], rem[1], rem[2], rem[3], rem[4], rem[5], rem[6], rem[7]]) != 0 {
            return Err(Error::Parse);
        }
        rem = &rem[8..];
    }
    Ok(())
}

#[inline(never)]
pub fn verify_parents_f5<H: Digest32>(
    hash: H,
    root: &[u8; 32],
    ix: &mut [u32; QUERIES],
    val: &mut [[u8; 32]; QUERIES],
    n: usize,
    nodes: &[u8],
) -> Result<(), Error> {
    if n == 0 || n > QUERIES {
        return Err(Error::Parse);
    }
    let mut buf_a = [PrefixedNode::new_parent_prefixed(); QUERIES];
    let mut i = 0usize;
    while i < n {
        buf_a[i].0[8..40].copy_from_slice(&val[i]);
        i += 1;
    }
    verify_parents_prefixed_f5(hash, root, ix, &mut buf_a, n, nodes)?;
    val[0].copy_from_slice(&buf_a[0].0[8..40]);
    Ok(())
}

fn merged_keys_f5(queries: &[u32; QUERIES]) -> [u64; QUERIES] {
    let mut keys = [0u64; QUERIES];
    for i in 0..QUERIES {
        keys[i] = (u64::from(queries[i]) << 8) | i as u64;
    }
    for i in 1..QUERIES {
        let mut j = i;
        while j > 0 && keys[j - 1] > keys[j] {
            keys.swap(j - 1, j);
            j -= 1;
        }
    }
    keys
}

#[inline(never)]
fn merged_tree_f5<H: Digest32>(
    proof: &[u8],
    keys: &[u64; QUERIES],
    root: &[u8; 32],
    tree: usize,
    hash: H,
) -> Result<(), Error> {
    let mut idx = [0u32; multiproof::MAX_MERGED];
    let mut buf_a = [PrefixedNode::new_parent_prefixed(); multiproof::MAX_MERGED];
    let mut dup = [0u8; 32];
    let mut d = 0usize;
    for &key in keys {
        let index = (key >> 8) as u32;
        let qi = (key & 0xff) as usize;
        let q = &proof[OFF_OPENINGS + qi * OPENING_BYTES..OFF_OPENINGS + (qi + 1) * OPENING_BYTES];
        if d > 0 && idx[d - 1] == index {
            batch_leaf_into_f5(hash, tree, q, &mut dup);
            if &buf_a[d - 1].0[8..40] != &dup {
                return Err(Error::Merkle);
            }
            continue;
        }
        batch_leaf_into_f5(hash, tree, q, buf_a[d].digest_mut());
        idx[d] = index;
        d += 1;
    }
    let nodes = &proof[slot_offset(tree)..slot_offset(tree + 1)];
    verify_parents_prefixed_f5(hash, root, &mut idx, &mut buf_a, d, nodes)
}'''


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs"
    src = p.read_text()
    assert OLD_MERKLE in src, "OLD_MERKLE not found in f5w24_one_tx.rs"
    p.write_text(src.replace(OLD_MERKLE, NEW_MERKLE, 1))
    print("Applied bincu_opt4_merkle.py cleanly.")


if __name__ == "__main__":
    main()
