#!/usr/bin/env python3
"""Protocol-level Merkle tree arity overlay on top of hardened F5H (prepare_f5h.sh).

Switches all three 2^24-leaf SHA-256 commitments (C1, C2, folded) from 8-ary
(8 levels, prefix [0x52, 8], 258-byte parent input, SLOT_NODES = [761, 761, 712])
to either:
  - arity 4: 12 levels, prefix [0x52, 4], 130-byte parent input,
    SLOT_NODES = [506, 506, 458] (47,040 B nodes, 73,698 B proof, -24,448 B)
  - arity 2: 24 levels, prefix [0x52, 2], 66-byte parent input (2-byte prefix +
    64-byte children), SLOT_NODES = [338, 338, 306] (31,424 B nodes,
    58,082 B proof, -40,064 B)

Uses zero-copy multi-slice sol_sha256 (digest_into) in the verifier, canonical
ascending deduplicated sibling order, strict root/index/trailing-zero checks,
and keeps all security parameters, 32-byte digests, 32-byte leaf salts, 17
queries, and release-parity settlement checks unchanged.

Usage: python3 arity_merkle.py <4|2>
"""
from pathlib import Path
import sys


def rep_once(s: str, old: str, new: str) -> str:
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:140]!r}"
    return s.replace(old, new, 1)


QUAD_PARENTS_RS = r'''#[inline(never)]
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
    let prefix4: [u8; 2] = [0x52, 4];
    let mut tmp = [0u8; 32];
    for _level in 0..12 {
        let mut i = 0usize;
        let mut w = 0usize;
        while i < n {
            let parent = ix[i] >> 2;
            if i + 1 == n || ix[i + 1] >> 2 != parent {
                let sib = nodes.get(at..at + 96).ok_or(Error::Parse)?;
                let slot = (ix[i] as usize) & 3;
                match slot {
                    0 => hash.digest_into(&[&prefix4, &val[i], sib], &mut tmp),
                    3 => hash.digest_into(&[&prefix4, sib, &val[i]], &mut tmp),
                    1 => hash.digest_into(&[&prefix4, &sib[..32], &val[i], &sib[32..]], &mut tmp),
                    _ => hash.digest_into(&[&prefix4, &sib[..64], &val[i], &sib[64..]], &mut tmp),
                }
                val[w] = tmp;
                at += 96;
                ix[w] = parent;
                w += 1;
                i += 1;
                continue;
            }
            let mut slices: [&[u8]; 6] = [&[]; 6];
            slices[0] = &prefix4;
            let mut k = 1usize;
            let mut next = 0usize;
            while i < n && ix[i] >> 2 == parent {
                let slot = (ix[i] as usize) & 3;
                if slot < next {
                    return Err(Error::Parse);
                }
                if slot > next {
                    let end = at + 32 * (slot - next);
                    slices[k] = nodes.get(at..end).ok_or(Error::Parse)?;
                    k += 1;
                    at = end;
                }
                slices[k] = &val[i];
                k += 1;
                next = slot + 1;
                i += 1;
            }
            if next < 4 {
                let end = at + 32 * (4 - next);
                slices[k] = nodes.get(at..end).ok_or(Error::Parse)?;
                k += 1;
                at = end;
            }
            hash.digest_into(&slices[..k], &mut tmp);
            val[w] = tmp;
            ix[w] = parent;
            w += 1;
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
}'''


BIN_PARENTS_RS = r'''#[inline(never)]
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
}'''


ARITY_TREE_QUAD_RS = r'''struct ArityTree {
    levels: Vec<Vec<[u8; 32]>>,
}

impl ArityTree {
    fn new<H: Digest32>(hash: H, leaves: Vec<[u8; 32]>) -> Option<Self> {
        if leaves.len() != FIBRE_COUNT {
            return None;
        }
        let mut levels = Vec::with_capacity(13);
        levels.push(leaves);
        let prefix: [u8; 2] = [0x52, 4];
        for depth in 0..12 {
            let prev = &levels[depth];
            let mut next = Vec::with_capacity(prev.len() / 4);
            for g in prev.chunks_exact(4) {
                next.push(hash.digest(&[&prefix, &g[0], &g[1], &g[2], &g[3]]));
            }
            levels.push(next);
        }
        Some(Self { levels })
    }

    fn root(&self) -> [u8; 32] {
        self.levels[12][0]
    }

    fn node(&self, level: usize, index: u32) -> [u8; 32] {
        self.levels[level][index as usize]
    }

    fn multiproof(&self, indices: &[u32]) -> Option<Vec<u8>> {
        if indices.is_empty()
            || indices.windows(2).any(|w| w[0] >= w[1])
            || (*indices.last().unwrap() as usize) >= FIBRE_COUNT
        {
            return None;
        }
        let mut out = Vec::new();
        let mut row = indices.to_vec();
        for depth in 0..12 {
            let mut next = Vec::new();
            let mut i = 0;
            while i < row.len() {
                let parent = row[i] >> 2;
                let base = parent << 2;
                for slot in 0..4u32 {
                    let child = base | slot;
                    if row.get(i) == Some(&child) {
                        i += 1;
                    } else {
                        out.extend_from_slice(&self.node(depth, child));
                    }
                }
                next.push(parent);
            }
            row = next;
        }
        Some(out)
    }
}
'''


ARITY_TREE_BIN_RS = r'''struct ArityTree {
    levels: Vec<Vec<[u8; 32]>>,
}

impl ArityTree {
    fn new<H: Digest32>(hash: H, leaves: Vec<[u8; 32]>) -> Option<Self> {
        if leaves.len() != FIBRE_COUNT {
            return None;
        }
        let mut levels = Vec::with_capacity(25);
        levels.push(leaves);
        let prefix: [u8; 2] = [0x52, 2];
        for depth in 0..24 {
            let prev = &levels[depth];
            let mut next = Vec::with_capacity(prev.len() / 2);
            for g in prev.chunks_exact(2) {
                next.push(hash.digest(&[&prefix, &g[0], &g[1]]));
            }
            levels.push(next);
        }
        Some(Self { levels })
    }

    fn root(&self) -> [u8; 32] {
        self.levels[24][0]
    }

    fn node(&self, level: usize, index: u32) -> [u8; 32] {
        self.levels[level][index as usize]
    }

    fn multiproof(&self, indices: &[u32]) -> Option<Vec<u8>> {
        if indices.is_empty()
            || indices.windows(2).any(|w| w[0] >= w[1])
            || (*indices.last().unwrap() as usize) >= FIBRE_COUNT
        {
            return None;
        }
        let mut out = Vec::new();
        let mut row = indices.to_vec();
        for depth in 0..24 {
            let mut next = Vec::new();
            let mut i = 0;
            while i < row.len() {
                let parent = row[i] >> 1;
                let base = parent << 1;
                for slot in 0..2u32 {
                    let child = base | slot;
                    if row.get(i) == Some(&child) {
                        i += 1;
                    } else {
                        out.extend_from_slice(&self.node(depth, child));
                    }
                }
                next.push(parent);
            }
            row = next;
        }
        Some(out)
    }
}
'''


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in ("4", "2"):
        raise SystemExit("Usage: python3 arity_merkle.py <4|2>")
    arity = int(sys.argv[1])

    if arity == 4:
        magic = 'b"ASPIS5Q1"'
        domain_tag = 'b"v2-quintic-f5h-a4"'
        slot_nodes = "[506, 506, 458]"
        nodes_bytes_comment = "47,040"
        proof_bytes_assert = "73_698"
        levels = 12
        parents_rs = QUAD_PARENTS_RS
        tree_rs = ARITY_TREE_QUAD_RS
    else:
        magic = 'b"ASPIS5B1"'
        domain_tag = 'b"v2-quintic-f5h-a2"'
        slot_nodes = "[338, 338, 306]"
        nodes_bytes_comment = "31,424"
        proof_bytes_assert = "58_082"
        levels = 24
        parents_rs = BIN_PARENTS_RS
        tree_rs = ARITY_TREE_BIN_RS

    probe_src = Path("crates/aspis-r1-cost-probe/src")

    # 1. Patch f5w24_format.rs
    fmt_path = probe_src / "f5w24_format.rs"
    fmt = fmt_path.read_text()
    fmt = rep_once(
        fmt,
        'pub const MAGIC: &[u8; 8] = b"ASPIS5H1";\n'
        'pub const DOMAIN_TAG: &[u8] = b"v2-quintic-f5h";',
        f"pub const TREE_ARITY: usize = {arity};\n"
        f"pub const TREE_LEVELS: usize = {levels};\n"
        f"pub const MAGIC: &[u8; 8] = {magic};\n"
        f"pub const DOMAIN_TAG: &[u8] = {domain_tag};",
    )
    fmt = rep_once(
        fmt,
        "pub const SLOT_NODES: [usize; 3] = [761, 761, 712];\n"
        "pub const NODES_BYTES: usize = (SLOT_NODES[0] + SLOT_NODES[1] + SLOT_NODES[2]) * 32; // 71,488",
        f"pub const SLOT_NODES: [usize; 3] = {slot_nodes};\n"
        f"pub const NODES_BYTES: usize = (SLOT_NODES[0] + SLOT_NODES[1] + SLOT_NODES[2]) * 32; // {nodes_bytes_comment}",
    )
    fmt = rep_once(
        fmt,
        "const _: () = assert!(PROOF_BYTES == 98_146);",
        f"const _: () = assert!(PROOF_BYTES == {proof_bytes_assert});",
    )
    fmt_path.write_text(fmt)

    # 2. Patch f5w24_one_tx.rs
    otx_path = probe_src / "f5w24_one_tx.rs"
    otx = otx_path.read_text()
    old_start = otx.index("#[inline(never)]\nfn oct_parents_f5<H: Digest32>(")
    old_end = otx.index("\n\nfn merged_keys_f5(", old_start)
    otx = otx[:old_start] + parents_rs + otx[old_end:]
    otx = rep_once(
        otx,
        "    oct_parents_f5(hash, root, &mut idx, &mut val, d, nodes)",
        "    verify_parents_f5(hash, root, &mut idx, &mut val, d, nodes)",
    )
    otx_path.write_text(otx)

    # 3. Patch f5w24_prover.rs
    pr_path = probe_src / "f5w24_prover.rs"
    pr = pr_path.read_text()
    pr = rep_once(
        pr,
        "use crate::multiproof::BinaryTree;\n",
        "",
    )
    pr = rep_once(
        pr,
        "const BLOCK: usize = 1 << 18;",
        "const BLOCK: usize = 1 << 18;\n\n" + tree_rs,
    )
    pr = pr.replace(") -> Result<BinaryTree, Error> {", ") -> Result<ArityTree, Error> {")
    pr = pr.replace("BinaryTree::new(hash, leaves)", "ArityTree::new(hash, leaves)")
    pr_path.write_text(pr)

    print(
        f"Applied arity_merkle.py (arity={arity}, levels={levels}, "
        f"SLOT_NODES={slot_nodes}, PROOF_BYTES={proof_bytes_assert})."
    )


if __name__ == "__main__":
    main()
