//! ADOPTED R1 PROOF FORMAT (PREREG-PROOF-SIZE-2, 2026-10-19); UNPROVED.
//!
//! Indexed Merkle multiproofs over the fixed 2^18-leaf commitment domain.
//! `Arity::Eight` is the shipped tree shape (six levels of eight, node grammar
//! `0x18 || c0..c7`); `Arity::Two` is the candidate binary tree (eighteen
//! levels, node grammar `BINARY_NODE_TAG || left || BINARY_NODE_SEP || right`). Leaf hashing is
//! unchanged and supplied by the caller.
//!
//! Multiproof order: level by level from the leaves; inside a level, occupied
//! nodes in ascending index order; inside one parent's group, the children
//! that are not occupied, in ascending slot order. The number of supplied
//! nodes is a function of the index set only (`node_count`), so a parser
//! knows the exact length before reading a node.
use alloc::vec::Vec;
use aspis_core::{r0::merkle, Digest32};

/// Leaves in every committed tree (C1, C2 and the padded folded tree).
pub const LEAF_BITS: u32 = 24;
/// New domain separator for binary parent nodes (leaves use 0x10, eight-way
/// parents 0x18). UNPROVED: its disjointness is one of the obligations.
pub const BINARY_NODE_TAG: u8 = 0x12;
/// Separator byte between the two children of a binary node: the node input is exactly
/// `BINARY_NODE_TAG || left || BINARY_NODE_SEP || right` (66 bytes).
pub const BINARY_NODE_SEP: u8 = 0xFF;
/// Largest index set one multiproof call accepts (one transaction batch).
pub const MAX_BATCH: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arity {
    Two,
    Eight,
}
impl Arity {
    #[inline(always)]
    pub const fn bits(self) -> u32 {
        match self {
            Self::Two => 1,
            Self::Eight => 3,
        }
    }
    #[inline(always)]
    pub const fn width(self) -> usize {
        1 << self.bits()
    }
    #[inline(always)]
    pub const fn levels(self) -> u32 {
        LEAF_BITS / self.bits()
    }
}

#[inline(always)]
pub fn binary_parent<H: Digest32>(hash: H, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    hash.digest(&[&[BINARY_NODE_TAG], left, &[BINARY_NODE_SEP], right])
}

/// Strictly increasing and inside the leaf domain.
fn well_formed(indices: &[u32]) -> bool {
    // pv-aspis-r2s: the two `all` scans are the counted loops of `strictly_increasing` and `inside_leaf_domain` (end of this file).
    !indices.is_empty()
        && indices.len() <= MAX_BATCH
        && strictly_increasing(indices) && inside_leaf_domain(indices)
}

#[inline(always)]
fn index_at(indices: &[u32; MAX_BATCH], index: usize) -> u32 {
    indices[index]
}

#[inline(always)]
fn value_at(values: &[[u8; 32]; MAX_BATCH], index: usize) -> [u8; 32] { values[index] }

#[inline(always)]
fn root_matches(values: &[[u8; 32]; MAX_BATCH], root: &[u8; 32]) -> bool { values[0] == *root }

#[inline(always)]
fn occupied_binary_parent<H: Digest32>(hash: H, values: &[[u8; 32]; MAX_BATCH], index: usize) -> [u8; 32] {
    hash.digest(&[&[BINARY_NODE_TAG], &values[index], &[BINARY_NODE_SEP], &values[index + 1]])
}

#[inline(always)]
fn sibling_binary_parent<H: Digest32>(hash: H, values: &[[u8; 32]; MAX_BATCH], index: usize, sibling: &[u8], left: bool) -> [u8; 32] {
    if left { hash.digest(&[&[BINARY_NODE_TAG], &values[index], &[BINARY_NODE_SEP], sibling]) }
    else { hash.digest(&[&[BINARY_NODE_TAG], sibling, &[BINARY_NODE_SEP], &values[index]]) }
}

/// Number of supplied sibling nodes for a strictly increasing index set:
/// at each level, (width x distinct parents) - occupied nodes.
pub fn node_count(arity: Arity, indices: &[u32]) -> Option<usize> {
    if !well_formed(indices) {
        return None;
    }
    let mut level = [0u32; MAX_BATCH];
    level[..indices.len()].copy_from_slice(indices);
    let mut n = indices.len();
    let mut count = 0;
    for _ in 0..arity.levels() {
        let mut w = 0;
        let mut i = 0;
        while i < n {
            let parent = index_at(&level, i) >> arity.bits();
            let mut j = i;
            while j < n && index_at(&level, j) >> arity.bits() == parent {
                j += 1;
            }
            count += arity.width() - (j - i);
            level[w] = parent;
            w += 1;
            i = j;
        }
        n = w;
    }
    Some(count)
}

/// Verify one multiproof. `indices` strictly increasing, `leaves[i]` the leaf
/// hash at `indices[i]`, `nodes` exactly `32 * node_count` bytes, consumed in
/// the canonical order. Rejects on any malformed input; never panics.
pub fn verify<H: Digest32>(
    hash: H,
    arity: Arity,
    root: &[u8; 32],
    indices: &[u32],
    leaves: &[[u8; 32]],
    nodes: &[u8],
) -> bool {
    if !well_formed(indices) || leaves.len() != indices.len() || nodes.len() % 32 != 0 {
        return false;
    }
    let mut idx = [0u32; MAX_BATCH];
    let mut val = [[0u8; 32]; MAX_BATCH];
    let n = indices.len();
    idx[..n].copy_from_slice(indices);
    val[..n].copy_from_slice(leaves);
    verify_in_place(hash, arity, root, &mut idx, &mut val, n, nodes)
}

/// `verify` over caller-owned scratch arrays (no copies): the first `n`
/// entries of `idx`/`val` are the strictly increasing indices and their
/// leaves; both arrays are overwritten.
#[inline(always)]
pub fn verify_in_place<H: Digest32>(
    hash: H,
    arity: Arity,
    root: &[u8; 32],
    idx: &mut [u32; MAX_BATCH],
    val: &mut [[u8; 32]; MAX_BATCH],
    mut n: usize,
    nodes: &[u8],
) -> bool {
    if n == 0 || n > MAX_BATCH || !well_formed(&idx[..n]) || nodes.len() % 32 != 0 {
        return false;
    }
    let mut at = 0usize;
    for _ in 0..arity.levels() {
        let mut w = 0;
        let mut i = 0;
        while i < n {
            let parent = index_at(idx, i) >> arity.bits();
            let digest = match arity {
                Arity::Two => {
                    // Hash straight from the stored slices: no sibling or
                    // pair copies (SBF cost; same grammar and order).
                    if i + 1 < n && index_at(idx, i + 1) == index_at(idx, i) ^ 1 {
                        let d = occupied_binary_parent(hash, val, i);
                        i += 2;
                        d
                    } else {
                        let Some(sibling) = nodes.get(at..at + 32) else { return false };
                        at += 32;
                        let d = sibling_binary_parent(hash, val, i, sibling, index_at(idx, i) & 1 == 0);
                        i += 1;
                        d
                    }
                }
                Arity::Eight => {
                    let mut children = [[0u8; 32]; 8];
                    for (slot, child) in children.iter_mut().enumerate() {
                        if i < n && index_at(idx, i) >> 3 == parent && (index_at(idx, i) & 7) as usize == slot {
                            *child = value_at(val, i);
                            i += 1;
                        } else {
                            let Some(sibling) = nodes.get(at..at + 32) else { return false };
                            child.copy_from_slice(sibling);
                            at += 32;
                        }
                    }
                    merkle::parent_with_digest(hash, &children)
                }
            };
            idx[w] = parent;
            val[w] = digest;
            w += 1;
        }
        n = w;
    }
    n == 1 && index_at(idx, 0) == 0 && root_matches(val, root) && at == nodes.len()
}

/// Outcome of a counting traversal; the deployed verifier's `verify_counting_merged` returns it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Counted {
    /// The index set is not well formed (what `node_count` reports as `None`).
    Malformed,
    /// The traversal needs more sibling nodes than the slot holds (what the
    /// two-pass form sees as `node_count > slot nodes`).
    Short,
    /// Traversal complete: whether the recomputed root matches, and the bytes
    /// of the slot consumed (`32 * node_count`).
    Done { root_ok: bool, used: usize },
}

/// FUTURE-VERSION EXPERIMENT E4a (binary trees only): `verify_in_place` over a
/// whole fixed slot, counting the sibling nodes it consumes instead of taking
/// a pre-counted prefix. Same hash inputs in the same order as
/// `verify_in_place` on the first `node_count` nodes; the number consumed
/// equals `node_count` because both are functions of the index set alone.
#[inline(always)]
pub fn verify_counting<H: Digest32>(
    hash: H,
    root: &[u8; 32],
    idx: &mut [u32; MAX_BATCH],
    val: &mut [[u8; 32]; MAX_BATCH],
    mut n: usize,
    slot: &[u8],
) -> Counted {
    if n == 0 || n > MAX_BATCH || !well_formed(&idx[..n]) {
        return Counted::Malformed;
    }
    let mut at = 0usize;
    for _ in 0..Arity::Two.levels() {
        let mut w = 0;
        let mut i = 0;
        while i < n {
            let parent = index_at(idx, i) >> 1;
            let digest = if i + 1 < n && index_at(idx, i + 1) == index_at(idx, i) ^ 1 {
                let d = occupied_binary_parent(hash, val, i);
                i += 2;
                d
            } else {
                let Some(sibling) = slot.get(at..at + 32) else { return Counted::Short };
                at += 32;
                let d = sibling_binary_parent(hash, val, i, sibling, index_at(idx, i) & 1 == 0);
                i += 1;
                d
            };
            idx[w] = parent;
            val[w] = digest;
            w += 1;
        }
        n = w;
    }
    Counted::Done { root_ok: n == 1 && index_at(idx, 0) == 0 && root_matches(val, root), used: at }
}

/// FUTURE-VERSION EXPERIMENT E4b: `verify_counting` with each parent digest
/// written straight into the next level's buffer. Two buffers alternate, so an
/// output never overlaps its inputs. Same hash inputs in the same order.
#[inline(always)]
pub fn verify_counting_direct<H: Digest32>(
    hash: H,
    root: &[u8; 32],
    idx: &mut [u32; MAX_BATCH],
    val: &mut [[u8; 32]; MAX_BATCH],
    mut n: usize,
    slot: &[u8],
) -> Counted {
    if n == 0 || n > MAX_BATCH || !well_formed(&idx[..n]) {
        return Counted::Malformed;
    }
    let mut other = [[0u8; 32]; MAX_BATCH];
    let (mut cur, mut nxt): (&mut [[u8; 32]; MAX_BATCH], &mut [[u8; 32]; MAX_BATCH]) = (val, &mut other);
    let tag = [BINARY_NODE_TAG];
    let sep = [BINARY_NODE_SEP];
    let mut at = 0usize;
    for _ in 0..Arity::Two.levels() {
        let mut w = 0;
        let mut i = 0;
        while i < n {
            let index = idx[i];
            if i + 1 < n && idx[i + 1] == index ^ 1 {
                hash.digest_into(&[&tag, &cur[i], &sep, &cur[i + 1]], &mut nxt[w]);
                i += 2;
            } else {
                let Some(sibling) = slot.get(at..at + 32) else { return Counted::Short };
                at += 32;
                if index & 1 == 0 {
                    hash.digest_into(&[&tag, &cur[i], &sep, sibling], &mut nxt[w]);
                } else {
                    hash.digest_into(&[&tag, sibling, &sep, &cur[i]], &mut nxt[w]);
                }
                i += 1;
            }
            idx[w] = index >> 1;
            w += 1;
        }
        n = w;
        core::mem::swap(&mut cur, &mut nxt);
    }
    Counted::Done { root_ok: n == 1 && idx[0] == 0 && cur[0] == *root, used: at }
}

/// Aspis proof format: largest index set of one merged
/// multiproof, all 22 queries of a tree.
pub const MAX_MERGED: usize = 17;

/// Strictly increasing, inside the leaf domain, at most `MAX_MERGED` entries.
fn well_formed_merged(indices: &[u32]) -> bool {
    if indices.is_empty() || indices.len() > MAX_MERGED {
        return false;
    }
    let mut ok = indices[0] < 1 << LEAF_BITS;
    let mut i = 1;
    while i < indices.len() {
        ok = ok && indices[i - 1] < indices[i] && indices[i] < 1 << LEAF_BITS;
        i += 1;
    }
    ok
}

/// `node_count` for a binary tree and an index set of up to `MAX_MERGED`
/// entries: the number of supplied sibling nodes, a function of the index set
/// alone.
pub fn node_count_merged(indices: &[u32]) -> Option<usize> {
    if !well_formed_merged(indices) {
        return None;
    }
    let mut level = [0u32; MAX_MERGED];
    level[..indices.len()].copy_from_slice(indices);
    let mut n = indices.len();
    let mut count = 0;
    for _ in 0..Arity::Two.levels() {
        let mut w = 0;
        let mut i = 0;
        while i < n {
            if i + 1 < n && level[i + 1] == level[i] ^ 1 {
                level[w] = level[i] >> 1;
                i += 2;
            } else {
                count += 1;
                level[w] = level[i] >> 1;
                i += 1;
            }
            w += 1;
        }
        n = w;
    }
    Some(count)
}

/// `verify_counting_direct` for an index set of up to `MAX_MERGED` entries.
/// Same node grammar, same canonical order, same verdict type.
#[inline(always)]
pub fn verify_counting_merged<H: Digest32>(
    hash: H,
    root: &[u8; 32],
    idx: &mut [u32; MAX_MERGED],
    val: &mut [[u8; 32]; MAX_MERGED],
    mut n: usize,
    slot: &[u8],
) -> Counted {
    if n == 0 || n > MAX_MERGED || !well_formed_merged(&idx[..n]) {
        return Counted::Malformed;
    }
    // Eighteen levels as nine pairs: `val` to `other`, then `other` back to `val`. The same digests in the
    // same order as exchanging two buffer references each level; the result is in `val`.
    let mut other = [[0u8; 32]; MAX_MERGED];
    let mut at = 0usize;
    let mut short = false;
    let mut pair = 0;
    while pair < 9 && !short {
        match merged_level(hash, idx, val, &mut other, n, slot, at) {
            None => short = true,
            Some((w, a)) => match merged_level(hash, idx, &other, val, w, slot, a) {
                None => short = true,
                Some((w2, a2)) => {
                    n = w2;
                    at = a2;
                }
            },
        }
        pair += 1;
    }
    if short {
        return Counted::Short;
    }
    match merged_level(hash, idx, val, &mut other, n, slot, at) {
        None => Counted::Short,
        Some((nr, used)) => Counted::Done { root_ok: nr==1 && idx[0]==0 && other[0]==*root, used }
    }
}

/// One level of the merged traversal, from `cur` into `nxt`: the new entry count and slot offset, or `None`
/// when the slot holds too few sibling nodes.
#[inline(always)]
fn merged_level<H: Digest32>(
    hash: H,
    idx: &mut [u32; MAX_MERGED],
    cur: &[[u8; 32]; MAX_MERGED],
    nxt: &mut [[u8; 32]; MAX_MERGED],
    n: usize,
    slot: &[u8],
    mut at: usize,
) -> Option<(usize, usize)> {
    // The entry's index is carried from the previous step (read once per entry); same tests, same
    // digests in the same order, same slot reads.
    let tag = [BINARY_NODE_TAG];
    let sep = [BINARY_NODE_SEP];
    let mut w = 0;
    let mut i = 0;
    let mut index = if n > 0 { idx[0] } else { 0 };
    while i < n {
        let has_next = i + 1 < n;
        let next = if has_next { idx[i + 1] } else { 0 };
        let parent = index >> 1u32;
        if has_next && next == index ^ 1 {
            hash.digest_into(&[&tag, &cur[i], &sep, &cur[i + 1]], &mut nxt[w]);
            i += 2;
            index = if i < n { idx[i] } else { 0 };
        } else {
            let Some(sibling) = slot.get(at..at + 32) else { return None };
            at += 32;
            if index & 1 == 0 {
                hash.digest_into(&[&tag, &cur[i], &sep, sibling], &mut nxt[w]);
            } else {
                hash.digest_into(&[&tag, sibling, &sep, &cur[i]], &mut nxt[w]);
            }
            i += 1;
            index = next;
        }
        idx[w] = parent;
        w += 1;
    }
    Some((w, at))
}

/// Prover side: emit the canonical node sequence. `node(level, index)` returns
/// the stored digest of node `index` at `level` (0 = leaves).
pub fn generate(
    arity: Arity,
    indices: &[u32],
    mut node: impl FnMut(u32, u32) -> [u8; 32],
) -> Option<Vec<u8>> {
    let count = match node_count(arity, indices) { Some(count) => count, None => return None }; // pv-r3a: was `?`
    let mut out = Vec::with_capacity(32 * count);
    let mut level: Vec<u32> = indices.to_vec();
    for depth in 0..arity.levels() {
        let mut next = Vec::new();
        let mut i = 0;
        while i < level.len() {
            let parent = level[i] >> arity.bits();
            for slot in 0..arity.width() as u32 {
                let child = (parent << arity.bits()) | slot;
                if i < level.len() && level[i] == child {
                    i += 1;
                } else {
                    out.extend_from_slice(&node(depth, child));
                }
            }
            next.push(parent);
        }
        level = next;
    }
    if out.len() == 32 * count { Some(out) } else { None } // pv-r3a: was `then_some`
}

/// Host-side complete binary tree over 2^18 leaves.
#[cfg(feature = "prover")]
pub struct BinaryTree {
    levels: Vec<Vec<[u8; 32]>>,
}
#[cfg(feature = "prover")]
impl BinaryTree {
    pub fn new<H: Digest32>(hash: H, leaves: Vec<[u8; 32]>) -> Option<Self> {
        if leaves.len() != 1 << LEAF_BITS {
            return None;
        }
        let mut levels = Vec::with_capacity(LEAF_BITS as usize + 1);
        levels.push(leaves);

        for depth in 0..8 {
            let arity=[8, 8, 8, 8, 8, 8, 8, 8][depth];
            let mut next=Vec::with_capacity(levels[depth].len()/arity);
            let mut buf=[0u8;258];
            buf[0]=0x52;
            buf[1]=arity as u8;
            for group in levels[depth].chunks_exact(arity) {
                for (j,child) in group.iter().enumerate() {
                    buf[2+j*32..34+j*32].copy_from_slice(child);
                }
                next.push(hash.digest(&[&buf[..2+arity*32]]));
            }
            levels.push(next);
        }
        Some(Self { levels })
    }
    pub fn root(&self)->[u8;32] {self.levels[8][0]}
    pub fn node(&self,level:u32,index:u32)->[u8;32] {self.levels[level as usize][index as usize]}
    pub fn multiproof(&self,indices:&[u32])->Option<Vec<u8>> {
        let mut out=Vec::new();
        let mut row=indices.to_vec();
        for depth in 0..8 {
            let arity=[8, 8, 8, 8, 8, 8, 8, 8][depth];
            let mut next=Vec::new();
            let mut i=0;
            while i<row.len() {
                let parent=row[i]/arity;
                for child in parent*arity..parent*arity+arity {
                    if row.get(i)==Some(&child) {i+=1;}
                    else {out.extend_from_slice(&self.node(depth as u32,child));}
                }
                next.push(parent);
            }
            row=next;
        }
        Some(out)
    }

}

/// Sort a batch of (index, leaf) pairs, merge equal indices whose leaves are
/// identical (the folded tree's shared openings), reject equal indices with
/// different leaves. Returns the number of distinct entries.
pub fn sort_dedup(idx: &mut [u32], val: &mut [[u8; 32]]) -> Option<usize> {
    let n = idx.len();
    if n != val.len() || n == 0 || n > MAX_BATCH {
        return None;
    }
    // Insertion sort: n <= 16.
    for i in 1..n {
        let mut j = i;
        while j > 0 && idx[j - 1] > idx[j] {
            idx.swap(j - 1, j);
            val.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut w = 1;
    for i in 1..n {
        if idx[i] == idx[w - 1] {
            if val[i] != val[w - 1] {
                return None;
            }
        } else {
            idx[w] = idx[i];
            val[w] = val[i];
            w += 1;
        }
    }
    Some(w)
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use aspis_core::digest::LegacyHashFn;
    fn h(parts: &[&[u8]]) -> [u8; 32] {
        use sha2::{Digest, Sha256};
        let mut s = Sha256::new();
        for p in parts {
            s.update(p);
        }
        s.finalize().into()
    }
    fn tree() -> BinaryTree {
        let leaves = (0..1u32 << LEAF_BITS).map(|i| h(&[b"leaf", &i.to_le_bytes()])).collect();
        BinaryTree::new(LegacyHashFn(h), leaves).unwrap()
    }
    fn leaves(ix: &[u32]) -> Vec<[u8; 32]> {
        ix.iter().map(|i| h(&[b"leaf", &i.to_le_bytes()])).collect()
    }
    #[test]
    fn binary_roundtrip_and_teeth() {
        let t = tree();
        let hash = LegacyHashFn(h);
        let mut ix: Vec<u32> = (0..12u32).map(|j| j.reverse_bits() >> (32 - LEAF_BITS)).collect();
        ix.sort();
        let lv = leaves(&ix);
        let nodes = t.multiproof(&ix).unwrap();
        assert_eq!(nodes.len(), 32 * 172);
        assert!(verify(hash, Arity::Two, &t.root(), &ix, &lv, &nodes));
        // wrong sibling
        let mut bad = nodes.clone();
        bad[100] ^= 1;
        assert!(!verify(hash, Arity::Two, &t.root(), &ix, &lv, &bad));
        // missing / extra node
        assert!(!verify(hash, Arity::Two, &t.root(), &ix, &lv, &nodes[..nodes.len() - 32]));
        let mut extra = nodes.clone();
        extra.extend_from_slice(&[0; 32]);
        assert!(!verify(hash, Arity::Two, &t.root(), &ix, &lv, &extra));
        // duplicated / misordered index
        let mut dup = ix.clone();
        dup[1] = dup[0];
        assert!(!verify(hash, Arity::Two, &t.root(), &dup, &lv, &nodes));
        let mut mis = ix.clone();
        mis.swap(0, 1);
        assert!(!verify(hash, Arity::Two, &t.root(), &mis, &lv, &nodes));
        // adjacent pair and single leaf
        for set in [&[6u32, 7][..], &[0], &[(1 << LEAF_BITS) - 1], &[1, 2, 3, 4, 5]] {
            let n = t.multiproof(set).unwrap();
            assert_eq!(n.len(), 32 * node_count(Arity::Two, set).unwrap());
            assert!(verify(hash, Arity::Two, &t.root(), set, &leaves(set), &n));
        }
    }
    /// The merged traversal before the carried-index form (as in the X1 source), for comparison.
    fn reference_counting_merged(root: &[u8; 32], idx: &mut [u32; MAX_MERGED], val: &mut [[u8; 32]; MAX_MERGED], mut n: usize, slot: &[u8]) -> Counted {
        let hash = LegacyHashFn(h);
        if n == 0 || n > MAX_MERGED || !well_formed_merged(&idx[..n]) {
            return Counted::Malformed;
        }
        let mut at = 0usize;
        for _ in 0..LEAF_BITS {
            let mut next = [[0u8; 32]; MAX_MERGED];
            let mut w = 0;
            let mut i = 0;
            while i < n {
                let index = idx[i];
                if i + 1 < n && idx[i + 1] == index ^ 1 {
                    next[w] = hash.digest(&[&[BINARY_NODE_TAG], &val[i], &[BINARY_NODE_SEP], &val[i + 1]]);
                    i += 2;
                } else {
                    let Some(sibling) = slot.get(at..at + 32) else { return Counted::Short };
                    at += 32;
                    next[w] = if index & 1 == 0 { hash.digest(&[&[BINARY_NODE_TAG], &val[i], &[BINARY_NODE_SEP], sibling]) } else { hash.digest(&[&[BINARY_NODE_TAG], sibling, &[BINARY_NODE_SEP], &val[i]]) };
                    i += 1;
                }
                idx[w] = index >> 1;
                w += 1;
            }
            val[..w].copy_from_slice(&next[..w]);
            n = w;
        }
        Counted::Done { root_ok: n == 1 && idx[0] == 0 && val[0] == *root, used: at }
    }

    /// The canonical node stream of a binary multiproof over up to `MAX_MERGED` indices.
    fn merged_nodes(t: &BinaryTree, indices: &[u32]) -> Vec<u8> {
        let mut out = Vec::new();
        let mut level: Vec<u32> = indices.to_vec();
        for depth in 0..LEAF_BITS {
            let mut next = Vec::new();
            let mut i = 0;
            while i < level.len() {
                let parent = level[i] >> 1;
                for slot in 0..2u32 {
                    let child = (parent << 1) | slot;
                    if i < level.len() && level[i] == child {
                        i += 1;
                    } else {
                        out.extend_from_slice(&t.node(depth, child));
                    }
                }
                next.push(parent);
            }
            level = next;
        }
        out
    }

    /// `verify_counting_merged` gives the reference verdict on random index sets of 1 to 22
    /// leaves (adjacent pairs included), with the honest nodes, a changed node, a slot one node
    /// short, a padded slot, and a malformed set.
    #[test]
    fn merged_traversal_equals_the_reference_on_random_sets() {
        let t = tree();
        let hash = LegacyHashFn(h);
        let mut state = 0x1234_5678_9abc_def0u64;
        let mut next = || {
            state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        for case in 0..200 {
            let k = 1 + (next() % MAX_MERGED as u64) as usize;
            let mut set: Vec<u32> = Vec::new();
            while set.len() < k {
                let base = (next() % (1 << LEAF_BITS)) as u32;
                for x in [base, base ^ 1] {
                    if set.len() < k && !set.contains(&x) && (x == base || next() % 3 == 0) {
                        set.push(x);
                    }
                }
            }
            set.sort();
            let nodes = merged_nodes(&t, &set);
            assert_eq!(nodes.len(), 32 * node_count_merged(&set).unwrap());
            let mut variants: Vec<Vec<u8>> = Vec::new();
            variants.push(nodes.clone());
            let mut changed = nodes.clone();
            if !changed.is_empty() {
                let at = (next() as usize) % changed.len();
                changed[at] ^= 1;
            }
            variants.push(changed);
            if nodes.len() >= 32 {
                variants.push(nodes[..nodes.len() - 32].to_vec());
            }
            let mut padded = nodes.clone();
            padded.extend_from_slice(&[0u8; 64]);
            variants.push(padded);
            for (v, slot) in variants.iter().enumerate() {
                let mut idx = [0u32; MAX_MERGED];
                let mut val = [[0u8; 32]; MAX_MERGED];
                idx[..k].copy_from_slice(&set);
                val[..k].copy_from_slice(&leaves(&set));
                let (mut idx2, mut val2) = (idx, val);
                let got = verify_counting_merged(hash, &t.root(), &mut idx, &mut val, k, slot);
                let want = reference_counting_merged(&t.root(), &mut idx2, &mut val2, k, slot);
                assert_eq!(got, want, "case {case} variant {v}");
                if v == 0 {
                    assert_eq!(got, Counted::Done { root_ok: true, used: nodes.len() }, "case {case}");
                }
            }
            if k >= 2 {
                let mut idx = [0u32; MAX_MERGED];
                let mut val = [[0u8; 32]; MAX_MERGED];
                idx[..k].copy_from_slice(&set);
                idx.swap(0, 1);
                assert_eq!(verify_counting_merged(hash, &t.root(), &mut idx, &mut val, k, &nodes), Counted::Malformed);
            }
        }
    }

    #[test]
    fn worst_case_counts() {
        let spread = |k: u32, bits: u32| -> Vec<u32> {
            let mut v: Vec<u32> = (0..k).map(|j| j.reverse_bits() >> (32 - bits)).collect();
            v.sort();
            v
        };
        assert_eq!(node_count(Arity::Two, &spread(10, 18)), Some(146));
        assert_eq!(node_count(Arity::Two, &spread(12, 18)), Some(172));
        assert_eq!(node_count(Arity::Two, &spread(10, 16)), Some(128));
        assert_eq!(node_count(Arity::Two, &spread(12, 16)), Some(150));
        assert_eq!(node_count(Arity::Eight, &spread(10, 18)), Some(334));
        assert_eq!(node_count(Arity::Eight, &spread(12, 18)), Some(388));
        assert_eq!(node_count(Arity::Eight, &spread(10, 16)), Some(292));
        assert_eq!(node_count(Arity::Eight, &spread(12, 16)), Some(346));
    }
}

/// Differential test of `merged_level` (round 2a: `index >> 1u32`) against its frozen body.
/// Frozen source: commit bbda463e20c, crates/aspis-r1-cost-probe/src/multiproof.rs, lines 388-426, kept verbatim; kept verbatim; adapted only by `#[inline(never)]` (so the two bodies cannot be merged), by its name, and by dropping `pub`/`#[inline(always)]`.
#[cfg(test)]
mod differential_merged_level {
    extern crate std;
    use super::*;

    use sha2::{Digest, Sha256};

    #[derive(Clone, Copy)]
    struct Sha;
    impl Digest32 for Sha {
        fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
            let mut d = Sha256::new();
            for part in parts {
                d.update(part);
            }
            d.finalize().into()
        }
    }

    /// splitmix64 with a fixed seed.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    fn payload(e: std::boxed::Box<dyn core::any::Any + Send>) -> std::string::String {
        e.downcast_ref::<&str>().map(|s| std::string::ToString::to_string(s))
            .or_else(|| e.downcast_ref::<std::string::String>().cloned()).unwrap_or_default()
    }
    /// Run `f` with panic output suppressed (the hook is restored afterwards; run with --test-threads 1).
    fn quiet<T>(f: impl FnOnce() -> T) -> T {
        let _hook_guard = crate::differential_hook::LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let previous = std::panic::take_hook();
        std::panic::set_hook(std::boxed::Box::new(|_| {}));
        let result = f();
        std::panic::set_hook(previous);
        result
    }
    /// Run both, return the common value or the common panic message (None for a value: Ok). A one-sided panic fails.
    fn both<T: PartialEq + core::fmt::Debug>(new: impl FnOnce() -> T, old: impl FnOnce() -> T, what: &dyn core::fmt::Debug) -> Option<std::string::String> {
        match (std::panic::catch_unwind(std::panic::AssertUnwindSafe(new)), std::panic::catch_unwind(std::panic::AssertUnwindSafe(old))) {
            (Ok(a), Ok(b)) => {
                assert_eq!(a, b, "{what:?}");
                None
            }
            (Err(a), Err(b)) => {
                let (a, b) = (payload(a), payload(b));
                assert_eq!(a, b, "{what:?}");
                Some(a)
            }
            (a, b) => panic!("panic behaviour differs at {what:?}: new ok {} old ok {}", a.is_ok(), b.is_ok()),
        }
    }

    #[inline(never)]
    fn frozen_merged_level<H: Digest32>(
        hash: H,
        idx: &mut [u32; MAX_MERGED],
        cur: &[[u8; 32]; MAX_MERGED],
        nxt: &mut [[u8; 32]; MAX_MERGED],
        n: usize,
        slot: &[u8],
        mut at: usize,
    ) -> Option<(usize, usize)> {
        // The entry's index is carried from the previous step (read once per entry); same tests, same
        // digests in the same order, same slot reads.
        let tag = [BINARY_NODE_TAG];
        let sep = [BINARY_NODE_SEP];
        let mut w = 0;
        let mut i = 0;
        let mut index = if n > 0 { idx[0] } else { 0 };
        while i < n {
            let has_next = i + 1 < n;
            let next = if has_next { idx[i + 1] } else { 0 };
            let parent = index >> 1;
            if has_next && next == index ^ 1 {
                hash.digest_into(&[&tag, &cur[i], &sep, &cur[i + 1]], &mut nxt[w]);
                i += 2;
                index = if i < n { idx[i] } else { 0 };
            } else {
                let Some(sibling) = slot.get(at..at + 32) else { return None };
                at += 32;
                if index & 1 == 0 {
                    hash.digest_into(&[&tag, &cur[i], &sep, sibling], &mut nxt[w]);
                } else {
                    hash.digest_into(&[&tag, sibling, &sep, &cur[i]], &mut nxt[w]);
                }
                i += 1;
                index = next;
            }
            idx[w] = parent;
            w += 1;
        }
        Some((w, at))
    }

    type Out = (Option<(usize, usize)>, [u32; MAX_MERGED], [[u8; 32]; MAX_MERGED]);

    const EDGE_INDEX: [u32; 12] = [0, 1, 2, 3, 4, 5, (1 << 18) - 1, (1 << 18) - 2, 1 << 31, u32::MAX - 1, u32::MAX, u32::MAX - 2];

    /// The index list of one case: `kind` picks the shape.
    fn indices(rng: &mut Rng, n: usize, kind: usize) -> [u32; MAX_MERGED] {
        let mut idx = [0u32; MAX_MERGED];
        match kind {
            // strictly increasing, small domain with many sibling pairs (2k, 2k+1)
            0 => {
                let mut v = rng.below(3) as u32;
                for slot in idx.iter_mut().take(n) {
                    *slot = v;
                    v += 1 + rng.below(2) as u32;
                }
            }
            // strictly increasing, leaf domain
            1 => {
                let mut v = rng.below(1 << 10) as u32;
                for slot in idx.iter_mut().take(n) {
                    *slot = v;
                    v += 1 + rng.below(1 << 12) as u32;
                }
            }
            // arbitrary edge values, unsorted, with repeats (the function does not check order)
            2 => {
                for slot in idx.iter_mut().take(n) {
                    *slot = EDGE_INDEX[rng.below(12) as usize];
                }
            }
            // siblings at the top of the u32 range
            3 => {
                let mut v = u32::MAX - 2 * n as u32 - rng.below(3) as u32;
                for slot in idx.iter_mut().take(n) {
                    *slot = v;
                    v += 1 + rng.below(2) as u32;
                }
            }
            // fully random
            _ => {
                for slot in idx.iter_mut().take(n) {
                    *slot = rng.next() as u32;
                }
            }
        }
        idx
    }

    #[test]
    fn same_result_as_frozen_body() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0x2a03_0000_0000_0001);
        // [Some, None, panic in both]
        let mut seen = [0usize; 3];
        let mut cases = 0usize;
        let mut check = |idx: [u32; MAX_MERGED], cur: &[[u8; 32]; MAX_MERGED], n: usize, slot: &[u8], at: usize, seen: &mut [usize; 3]| {
            let sentinel = [[0xaau8; 32]; MAX_MERGED];
            let run = |frozen: bool| -> Out {
                let mut i = idx;
                let mut nxt = sentinel;
                let r = if frozen {
                    frozen_merged_level(Sha, &mut i, std::hint::black_box(cur), &mut nxt, n, std::hint::black_box(slot), at)
                } else {
                    merged_level(Sha, &mut i, std::hint::black_box(cur), &mut nxt, n, std::hint::black_box(slot), at)
                };
                (r, i, nxt)
            };
            match both(|| run(false), || run(true), &(idx, n, slot.len(), at)) {
                None => seen[usize::from(run(false).0.is_none())] += 1,
                Some(_) => seen[2] += 1,
            }
            cases += 1;
        };
        let mut cur = [[0u8; 32]; MAX_MERGED];
        quiet(|| {
            for round in 0..40_000usize {
                for (k, row) in cur.iter_mut().enumerate() {
                    *row = [(rng.next() as u8) ^ k as u8; 32];
                    row[0] = k as u8;
                }
                let n = if round % 23 == 22 { 0 } else { (round % 23).min(MAX_MERGED) };
                let kind = (round / 23) % 5;
                let idx = indices(&mut rng, n, kind);
                let mut slot = std::vec![0u8; 32 * (MAX_MERGED + 2)];
                for byte in &mut slot {
                    *byte = rng.next() as u8;
                }
                // slot lengths at the boundaries: 0, and for each k: 32k-1, 32k, 32k+1; each from several start offsets
                let k = rng.below(n as u64 + 2) as usize;
                for len in [0, (32 * k).saturating_sub(1), 32 * k, 32 * k + 1, rng.below(32 * (MAX_MERGED as u64 + 2)) as usize] {
                    for at in [0usize, 1, 31, 32, 33, 32 * k, len.saturating_sub(32), len.saturating_sub(31), len, len + 1, usize::MAX - 31, usize::MAX - 32, usize::MAX] {
                        check(idx, &cur, n, &slot[..len], at, &mut seen);
                    }
                }
            }
        });
        assert_eq!(cases, 40_000 * 5 * 13);
        assert!(seen[0] > 10_000 && seen[1] > 10_000, "{seen:?}");
        std::println!(
            "differential_merged_level: {cases} cases (Some {}, None {}, panic in both {}), {} ms",
            seen[0], seen[1], seen[2], start.elapsed().as_millis()
        );
    }
}

/// pv-aspis-r2s: `indices.windows(2).all(|w| w[0] < w[1])` as a counted loop
/// that stops at the first pair out of order (true for fewer than two indices).
fn strictly_increasing(indices: &[u32]) -> bool {
    let mut ordered = true;
    let mut i = 1usize;
    while i < indices.len() && ordered {
        if indices[i - 1] >= indices[i] {
            ordered = false;
        }
        i += 1;
    }
    ordered
}

/// pv-aspis-r2s: `indices.iter().all(|&i| i < 1 << LEAF_BITS)` as a counted
/// loop that stops at the first index outside the leaf domain.
fn inside_leaf_domain(indices: &[u32]) -> bool {
    let mut inside = true;
    let mut i = 0usize;
    while i < indices.len() && inside {
        if indices[i] >= 1 << LEAF_BITS {
            inside = false;
        }
        i += 1;
    }
    inside
}

/// pv-aspis-r2s: the parents of one level of `BinaryTree::new`, pair by pair
/// in order: `level.chunks_exact(2).map(|c| binary_parent(hash, &c[0],
/// &c[1])).collect()` as a counted loop (an unpaired last node is left out, as
/// `chunks_exact` leaves it out).
#[cfg(feature = "prover")]
fn binary_parent_level<H: Digest32>(hash: H, level: &[[u8; 32]]) -> Vec<[u8; 32]> {
    let mut next = Vec::with_capacity(level.len() / 2);
    let mut i = 0usize;
    while i + 1 < level.len() {
        next.push(binary_parent(hash, &level[i], &level[i + 1]));
        i += 2;
    }
    next
}

/// Body of `well_formed` at 6eccfb5dfa2, kept only for the differential test
/// of the pv-aspis-r2s rewrite.
#[cfg(test)]
mod pv_aspis_r2s_tests {
    use super::*;

    fn well_formed_old(indices: &[u32]) -> bool {
        !indices.is_empty()
            && indices.len() <= MAX_BATCH
            && indices.windows(2).all(|w| w[0] < w[1])
            && indices.iter().all(|&i| i < 1 << LEAF_BITS)
    }

    #[test]
    fn pv_aspis_r2s_well_formed_matches_old_body() {
        let mut state = 0x243f_6a88_85a3_08d3u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let (mut yes, mut no) = (0usize, 0usize);
        for case in 0..40_000usize {
            let len = (next() % (MAX_BATCH as u64 + 3)) as usize;
            let span = [4u64, 64, 1 << LEAF_BITS, (1 << LEAF_BITS) + 2, u64::from(u32::MAX) + 1][case % 5];
            let mut indices: Vec<u32> = (0..len).map(|_| (next() % span) as u32).collect();
            if case % 3 != 0 {
                indices.sort_unstable();
                if case % 3 == 1 {
                    indices.dedup();
                }
            }
            let new = well_formed(&indices);
            assert_eq!(new, well_formed_old(&indices), "{indices:?}");
            if new { yes += 1 } else { no += 1 }
        }
        assert!(yes > 2_000 && no > 2_000, "{yes} {no}");
    }

    /// `binary_parent_level` against the expression it replaces in
    /// `BinaryTree::new`, on levels of every length 0..=33.
    #[cfg(feature = "prover")]
    #[test]
    fn pv_aspis_r2s_binary_parent_level_matches_old_expression() {
        fn mix(parts: &[&[u8]]) -> [u8; 32] {
            let mut out = [0u8; 32];
            let mut k = 0usize;
            for part in parts {
                for byte in *part {
                    out[k % 32] = out[k % 32].wrapping_mul(31).wrapping_add(*byte).rotate_left(3) ^ (k as u8);
                    k += 1;
                }
            }
            out
        }
        let hash = aspis_core::digest::LegacyHashFn(mix);
        for len in 0..=33usize {
            let level: Vec<[u8; 32]> = (0..len).map(|i| [(7 * i + len) as u8; 32]).collect();
            let old: Vec<[u8; 32]> =
                level.chunks_exact(2).map(|c| binary_parent(hash, &c[0], &c[1])).collect();
            assert_eq!(binary_parent_level(hash, &level), old, "length {len}");
        }
    }
}

/// pv-r3a: `BinaryTree::new` against its body at 4e8dec876c7, kept verbatim: every level of the tree on the
/// full leaf count, `None` on the other lengths, and the level helper on odd and short levels.
#[cfg(all(test, feature = "prover"))]
mod pv_r3a_binary_tree_pinned {
    use super::*;
    use aspis_core::digest::LegacyHashFn;
    fn h(parts: &[&[u8]]) -> [u8; 32] {
        use sha2::{Digest, Sha256};
        let mut s = Sha256::new();
        for p in parts {
            s.update(p);
        }
        s.finalize().into()
    }
    fn new_pinned<H: Digest32>(hash: H, leaves: Vec<[u8; 32]>) -> Option<BinaryTree> {
        if leaves.len() != 1 << LEAF_BITS {
            return None;
        }
        let mut levels = Vec::with_capacity(LEAF_BITS as usize + 1);
        levels.push(leaves);
        for depth in 0..LEAF_BITS as usize {
            let next = levels[depth].chunks_exact(2).map(|c| binary_parent(hash, &c[0], &c[1])).collect();
            levels.push(next);
        }
        Some(BinaryTree { levels })
    }
    fn leaves(n: usize, salt: u8) -> Vec<[u8; 32]> {
        (0..n as u32).map(|i| h(&[b"pv-r3a-leaf", &[salt], &i.to_le_bytes()])).collect()
    }
    #[test]
    fn new_matches_pinned() {
        let hash = LegacyHashFn(h);
        for salt in 0..2u8 {
            let l = leaves(1 << LEAF_BITS, salt);
            let a = BinaryTree::new(hash, l.clone()).unwrap();
            let b = new_pinned(hash, l).unwrap();
            assert_eq!(a.levels.len(), LEAF_BITS as usize + 1);
            assert!(a.levels == b.levels);
            assert_eq!(a.root(), b.root());
        }
        for n in [0usize, 1, 2, 3, (1 << LEAF_BITS) - 1, (1 << LEAF_BITS) + 1, 1 << (LEAF_BITS - 1)] {
            let l = leaves(n, 7);
            assert!(BinaryTree::new(hash, l.clone()).is_none());
            assert!(new_pinned(hash, l).is_none());
        }
        for n in [0usize, 1, 2, 3, 4, 5, 8, 9, 1023] {
            let l = leaves(n, 9);
            let want: Vec<[u8; 32]> = l.chunks_exact(2).map(|c| binary_parent(hash, &c[0], &c[1])).collect();
            assert_eq!(binary_parent_level(hash, &l), want);
        }
    }
}

/// pv-r3a: `well_formed` against its body at 4e8dec876c7, kept verbatim (notes/13-iterators.md).
#[cfg(test)]
mod pv_r3a_well_formed_pinned {
    use super::*;
    fn well_formed_pinned(indices: &[u32]) -> bool {
        !indices.is_empty()
            && indices.len() <= MAX_BATCH
            && indices.windows(2).all(|w| w[0] < w[1])
            && indices.iter().all(|&i| i < 1 << LEAF_BITS)
    }
    #[test]
    fn well_formed_matches_pinned() {
        let top = (1u32 << LEAF_BITS) - 1;
        let mut cases: Vec<Vec<u32>> = alloc::vec![
            alloc::vec![], alloc::vec![0], alloc::vec![top], alloc::vec![top + 1], alloc::vec![u32::MAX],
            alloc::vec![0, 0], alloc::vec![1, 0], alloc::vec![0, 1], alloc::vec![0, top], alloc::vec![0, top + 1],
            alloc::vec![5, 6, 7, 7], alloc::vec![5, 6, 8, 7], alloc::vec![top - 1, top, top + 1],
            (0..MAX_BATCH as u32).collect(), (0..MAX_BATCH as u32 + 1).collect(), (0..MAX_BATCH as u32).rev().collect(),
        ];
        let mut state = 0x1234_5678_9abc_def0u64;
        for n in 0..4000usize {
            let len = n % (MAX_BATCH + 3);
            let mut v: Vec<u32> = (0..len).map(|_| { state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); ((state >> 33) as u32) % (if n % 7 == 0 { 1 << 19 } else { 1 << 18 }) }).collect();
            if n % 3 != 0 { v.sort(); }
            if n % 5 == 0 { v.dedup(); }
            cases.push(v);
        }
        let mut seen = [0usize; 2];
        for case in &cases {
            let got = well_formed(case);
            seen[got as usize] += 1;
            assert_eq!(got, well_formed_pinned(case), "{case:?}");
        }
        assert!(seen[0] > 100 && seen[1] > 100);
    }
}

/// pv-r3a: `generate` against its body at 4e8dec876c7, kept verbatim (the `?` on an `Option` and `then_some`
/// written as plain code; notes/13-iterators.md): the node sequence on valid and invalid index sets.
#[cfg(test)]
mod pv_r3a_generate_pinned {
    use super::*;
    fn generate_pinned(
        arity: Arity,
        indices: &[u32],
        mut node: impl FnMut(u32, u32) -> [u8; 32],
    ) -> Option<Vec<u8>> {
        let count = node_count(arity, indices)?;
        let mut out = Vec::with_capacity(32 * count);
        let mut level: Vec<u32> = indices.to_vec();
        for depth in 0..arity.levels() {
            let mut next = Vec::new();
            let mut i = 0;
            while i < level.len() {
                let parent = level[i] >> arity.bits();
                for slot in 0..arity.width() as u32 {
                    let child = (parent << arity.bits()) | slot;
                    if i < level.len() && level[i] == child {
                        i += 1;
                    } else {
                        out.extend_from_slice(&node(depth, child));
                    }
                }
                next.push(parent);
            }
            level = next;
        }
        (out.len() == 32 * count).then_some(out)
    }
    fn node(level: u32, index: u32) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[..4].copy_from_slice(&level.to_le_bytes());
        out[4..8].copy_from_slice(&index.to_le_bytes());
        out[8] = (level as u8).wrapping_mul(31) ^ (index as u8);
        out
    }
    #[test]
    fn generate_matches_pinned() {
        let top = (1u32 << LEAF_BITS) - 1;
        let mut cases: Vec<Vec<u32>> = alloc::vec![
            alloc::vec![], alloc::vec![0], alloc::vec![top], alloc::vec![top + 1], alloc::vec![3, 3], alloc::vec![4, 3],
            alloc::vec![0, 1, 2, 3, 4, 5, 6, 7], alloc::vec![0, 8, 64, 512, 4096, 32768, top],
            (0..MAX_BATCH as u32).collect(), (0..MAX_BATCH as u32 + 1).collect(),
        ];
        let mut state = 0x0f1e_2d3c_4b5a_6978u64;
        for n in 0..300usize {
            let len = 1 + n % MAX_BATCH;
            let mut v: Vec<u32> = (0..len).map(|_| { state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); ((state >> 33) as u32) % (1 << 18) }).collect();
            if n % 9 != 0 { v.sort(); v.dedup(); }
            cases.push(v);
        }
        let mut seen = [0usize; 2];
        for arity in [Arity::Two, Arity::Eight] {
            for case in &cases {
                let got = generate(arity, case, node);
                seen[got.is_some() as usize] += 1;
                assert_eq!(got, generate_pinned(arity, case, node), "{case:?}");
            }
        }
        assert!(seen[0] > 10 && seen[1] > 100);
    }
}
