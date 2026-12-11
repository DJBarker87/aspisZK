//! The shipped honest builder of the pair-forest semantic C1 trace (LOG D68.2).
//!
//! Every C1 cell of the forest compilation is written by the extracted copies
//! that the Lean theorem `builder_witness_merged` (R0Z/BuilderWitnessMerged.lean)
//! is about:
//!   * `aspis-r0-poseidon-copy`   (refine/poseidon)     — the permutation rounds;
//!   * `aspis-r0-block-writer-copies` (refine/blockwriters) — block, node, sponge;
//!   * `aspis-r0-writer-copies`   (refine/writers)      — value/occupancy aux,
//!     path aux, the bank-merge check and copy.
//! Their `src/lib.rs` files are the pinned extraction inputs and are used
//! unchanged.  The glue that composes them is the Lean glue `copyCellMerged`:
//!   * the table-driven part is `include!`d from the generated
//!     `refine/diffharness/tests/glue_gen.rs` (gen-glue.py.txt renders the same
//!     table as the Lean text it checks verbatim);
//!   * the structural part originated in `refine/diffharness/tests/glue.rs`;
//!     this candidate replaces iterator adapters and retypes append shifts.
//!     Old bodies remain under test configuration for differential tests;
//!     the historical verbatim migration check does not cover these rewrites;
//!   * `merged_banks` is the loop of glue.rs `merged_trace`, returning both
//!     banks and the merge instead of the 29 comparison columns;
//!   * `records` also retypes the bounded direction shift; the public asset
//!     replaces the original test asset 77.
//! This module only computes cells and digests.  Witness and public
//! validation, and the error order, stay in `pair_forest_trace`.
#![allow(clippy::all)]

use alloc::{boxed::Box, vec::Vec};

use aspis_core::field::{M31, P};
use aspis_r0_block_writer_copies as bw;
use aspis_r0_writer_copies as cp;

use crate::poseidon2::Digest;

use super::{
    pair_forest_trace::PoolV1PairForestInputNoteWitnessV1, pair_trace::pair_empty_roots,
    pair_tree_profile::PoolV1PairLiveSnapshotV1, payment_relation::PoolV1OutputNoteWitnessV1,
};

fn raw(d: &Digest) -> [u32; 8] {
    core::array::from_fn(|i| d[i].0)
}

// ---------- the records (Lean RustWitness / RustPublic) ----------

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
#[derive(Clone)]
struct RW {
    input_value: u32,
    output_value: u32,
    change_value: u32,
    sk: [u32; 8],
    salt: [u32; 8],
    bits: [u32; 24],
    sibs: [[u32; 8]; 24],
    #[allow(dead_code)] pair_first: [u32; 8],
    pair_occupied: u32,
    pair_second: [u32; 8],
    pair_inverse: u32,
    recipient_owner: [u32; 8],
    recipient_salt: [u32; 8],
    change_owner: [u32; 8],
    change_salt: [u32; 8],
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
#[derive(Clone)]
struct RP {
    transfer: bool,
    asset: u32,
    next_pair_index: u64,
    frontier: [[u32; 8]; 20],
    empty: [[u32; 8]; 20],
}

const ZERO8: [u32; 8] = [0; 8];

// ---------- structural glue: one function per Lean definition ----------

fn perm(pre: &[u32; 16], ab: &[u32; 16]) -> [[u32; 16]; 11] { aspis_r0_poseidon_copy::perm_rounds(pre, ab) }
/// spongeStep
fn sponge_step(pre: [u32; 16], chunk: [u32; 8], clen: usize) -> [u32; 16] {
    let ab = bw::sponge_absorb(&chunk, clen);
    perm(&pre, &ab)[10]
}
/// digest8
fn digest8(s: [u32; 16]) -> [u32; 8] { core::array::from_fn(|i| s[i]) }
/// blockDigestR
fn block_digest_r(pre: [u32; 16], ab: [u32; 16]) -> [u32; 8] { digest8(perm(&pre, &ab)[10]) }
/// spongeDigestR
fn sponge_digest_r(pre: [u32; 16], chunk: [u32; 8], clen: usize) -> [u32; 8] {
    block_digest_r(pre, bw::sponge_absorb(&chunk, clen))
}
/// nodeDigestR
fn node_digest_r(left: [u32; 8], right: [u32; 8]) -> [u32; 8] {
    block_digest_r(bw::node_pre(&right), bw::node_absorb(&left))
}
/// ownerD
fn owner_d(w: &RW) -> [u32; 8] { sponge_digest_r(init_owner(), w.sk, 8) }
/// noteC2R
fn note_c2r(value: u32, asset: u32, salt: &[u32; 8]) -> [u32; 8] {
    core::array::from_fn(|j| if j == 0 { value } else if j == 1 { asset } else { salt[j - 2] })
}
/// noteC3R
fn note_c3r(salt: &[u32; 8]) -> [u32; 8] {
    core::array::from_fn(|j| if j == 0 { salt[6] } else if j == 1 { salt[7] } else { 0 })
}
/// noteDigestR (chunksOf)
fn note_digest_r(w: &RW, p: &RP, h3: usize) -> [u32; 8] { sponge_digest_r(sponge_pre(w, p, h3), schunk(w, p, h3), sclen(h3)) }
fn input_leaf_r(w: &RW, p: &RP) -> [u32; 8] { note_digest_r(w, p, 3) }
fn recip_dr(w: &RW, p: &RP) -> [u32; 8] { note_digest_r(w, p, 29) }
fn change_dr(w: &RW, p: &RP) -> [u32; 8] { note_digest_r(w, p, 32) }
/// orderedR
fn ordered_r(cur: [u32; 8], sib: [u32; 8], b: bool) -> ([u32; 8], [u32; 8]) { if b { (sib, cur) } else { (cur, sib) } }
/// bitB
fn bit_b(w: &RW, l: usize) -> bool { w.bits[l] != 0 }
/// treeCurR
fn tree_cur_r(w: &RW, p: &RP, n: usize) -> [u32; 8] {
    if n == 0 { input_leaf_r(w, p) } else {
        let c = tree_cur_r(w, p, n - 1);
        let o = ordered_r(c, w.sibs[n - 1], bit_b(w, n - 1));
        node_digest_r(o.0, o.1)
    }
}
/// outPairR
fn out_pair_r(w: &RW, p: &RP) -> [u32; 8] {
    if p.transfer { node_digest_r(recip_dr(w, p), change_dr(w, p)) } else { node_digest_r(change_dr(w, p), ZERO8) }
}
/// appBitR
fn app_bit_r(p: &RP, n: u32) -> bool { ((p.next_pair_index >> n) & 1) != 0 }
/// appSibR
fn app_sib_r(p: &RP, n: u32) -> [u32; 8] { if app_bit_r(p, n) { p.frontier[n as usize] } else { p.empty[n as usize] } }
/// appCurR
fn app_cur_r(w: &RW, p: &RP, n: u32) -> [u32; 8] {
    if n == 0 { out_pair_r(w, p) } else {
        let c = app_cur_r(w, p, n - 1);
        let o = ordered_r(c, app_sib_r(p, n - 1), app_bit_r(p, n - 1));
        node_digest_r(o.0, o.1)
    }
}
/// NodeKind / ZeroKind
fn node_kind(h: usize) -> bool { (4 <= h && h <= 24) || (33 <= h && h <= 56) }
fn zero_kind(p: &RP, h: usize) -> bool { !p.transfer && 27 <= h && h <= 29 }
/// RustWriterChain over rustChunks
fn rust_writer_chain(w: &RW, p: &RP, h: usize) -> [u32; 256] {
    if node_kind(h) {
        let (l, r) = children(w, p, h);
        let pre = bw::node_pre(&r);
        let ab = bw::node_absorb(&l);
        bw::write_block(&pre, &ab, &perm(&pre, &ab))
    } else if zero_kind(p, h) {
        let z = [0u32; 16];
        bw::write_block(&z, &z, &perm(&z, &z))
    } else {
        let pre = sponge_pre(w, p, h);
        let ab = bw::sponge_absorb(&schunk(w, p, h), sclen(h));
        bw::write_block(&pre, &ab, &perm(&pre, &ab))
    }
}
/// invR: x^(p-2) mod p
fn inv_r(x: u32) -> u32 {
    let (mut b, mut e, mut acc) = (x as u64 % P as u64, (P - 2) as u64, 1u64);
    while e > 0 {
        if e & 1 == 1 { acc = acc * b % P as u64; }
        b = b * b % P as u64;
        e >>= 1u32;
    }
    acc as u32
}
/// curArr / leftArr / rightArr (levelPair)
fn path_arrays(w: &RW, p: &RP) -> ([[u32; 8]; 24], [[u32; 8]; 24], [[u32; 8]; 24]) {
    let cur: [[u32; 8]; 24] = core::array::from_fn(|l| tree_cur_r(w, p, l));
    let lr: [([u32; 8], [u32; 8]); 24] = core::array::from_fn(|l| ordered_r(cur[l], w.sibs[l], bit_b(w, l)));
    (cur, core::array::from_fn(|l| lr[l].0), core::array::from_fn(|l| lr[l].1))
}
/// inRec / outRec
fn in_rec(w: &RW) -> cp::OccRecord {
    cp::OccRecord { occupied: w.pair_occupied, inverse: w.pair_inverse, commitment: w.pair_second,
        selected: w.bits[0], has_selected: true }
}
fn out_rec(w: &RW, p: &RP) -> cp::OccRecord {
    if p.transfer {
        let c = change_dr(w, p);
        cp::OccRecord { occupied: 1, inverse: inv_r(c[7]), commitment: c, selected: 0, has_selected: false }
    } else {
        cp::OccRecord { occupied: 0, inverse: 0, commitment: ZERO8, selected: 0, has_selected: false }
    }
}

/// The components of copyCell (blockR, pathR, auxR), computed once.
struct Parts { blocks: Vec<[u32; 256]>, path: Box<[u32; cp::PATH_BLOCK_CELLS]>, aux: [u32; 256] }

fn parts(w: &RW, p: &RP) -> Parts {
    let mut blocks = Vec::with_capacity(57);
    let mut h = 0;
    while h < 57 { blocks.push(rust_writer_chain(w, p, h)); h += 1; }
    let (cur, l, r) = path_arrays(w, p);
    let path = Box::new(cp::write_path_block(w.bits, cur, l, r));
    let aux = cp::write_aux_block([w.input_value, w.output_value, w.change_value], in_rec(w), out_rec(w, p));
    Parts { blocks, path, aux }
}
/// copyCell
fn copy_cell(pt: &Parts, c: usize, r: usize) -> u32 {
    if c < C1_COLS {
        if r < PATH_ROW0 { pt.blocks[r / 16][(r % 16) * 16 + c] }
        else if r < AUX_ROW0 { pt.path[(r - PATH_ROW0) * 16 + c] }
        else { pt.aux[(r - AUX_ROW0) * 16 + c] }
    } else { 0 }
}
fn late_row(k: usize) -> bool { let r = k % 1024; 544 <= r && r < 864 }

/// stableBank / lateBank / mergedR: the loop of glue.rs `merged_trace`, returning
/// the merge-check verdict, both banks and the merged trace (column-major flat).
fn merged_banks(w: &RW, p: &RP) -> (bool, Box<[u32; cp::TRACE_CELLS]>, Box<[u32; cp::TRACE_CELLS]>, Box<[u32; cp::TRACE_CELLS]>) {
    let pt = parts(w, p);
    let mut stable = Box::new([0u32; cp::TRACE_CELLS]);
    let mut late = Box::new([0u32; cp::TRACE_CELLS]);
    for k in 0..cp::TRACE_CELLS {
        stable[k] = if late_row(k) { 0 } else { copy_cell(&pt, k / 1024, k % 1024) };
        late[k] = if late_row(k) { pt.blocks[k % 1024 / 16][(k % 1024 % 16) * 16 + k / 1024] } else { 0 };
    }
    let ok = cp::merge_check(&stable, &late);
    let merged = Box::new(cp::merge_copy(&stable, &late));
    (ok, stable, late, merged)
}

include!("../../../aspis-trace-writers/diffharness/tests/glue_gen.rs");

// ---------- the Wspend⁺ → record map on the Rust side ----------

fn records(input: &PoolV1PairForestInputNoteWitnessV1, out: u32, rec: Option<&PoolV1OutputNoteWitnessV1>,
           chg: &PoolV1OutputNoteWitnessV1, snapshot: &PoolV1PairLiveSnapshotV1, asset: M31) -> (RW, RP) {
    let pair = &input.pair;
    let other = if pair.selected_second { pair.pair_leaf.first_commitment } else { pair.pair_leaf.second_commitment };
    let mut bits = [0u32; 24];
    let mut sibs = [[0u32; 8]; 24];
    for shift_level in 0u32..24 {
        let level = shift_level as usize;
        let (bit, sib) = if level == 0 {
            (u32::from(pair.selected_second), other)
        } else if level <= 20 {
            (((pair.membership.index >> (shift_level - 1u32)) & 1) as u32, pair.membership.siblings[level - 1])
        } else {
            (u32::from(input.super_root_directions[level - 21]), input.super_root_siblings[level - 21])
        };
        bits[level] = bit;
        sibs[level] = raw(&sib);
    }
    let empty = pair_empty_roots();
    let w = RW {
        input_value: pair.value,
        output_value: out,
        change_value: chg.value,
        sk: raw(&pair.nullifier_key),
        salt: raw(&pair.salt),
        bits,
        sibs,
        pair_first: raw(&pair.pair_leaf.first_commitment),
        pair_occupied: pair.pair_leaf.second_occupied.0,
        pair_second: raw(&pair.pair_leaf.second_commitment),
        pair_inverse: pair.pair_leaf.second_occupancy_inverse.0,
        recipient_owner: rec.map(|r| raw(&r.owner_key)).unwrap_or(ZERO8),
        recipient_salt: rec.map(|r| raw(&r.salt)).unwrap_or(ZERO8),
        change_owner: raw(&chg.owner_key),
        change_salt: raw(&chg.salt),
    };
    let p = RP {
        transfer: rec.is_some(),
        asset: asset.0,
        next_pair_index: snapshot.next_pair_index,
        frontier: core::array::from_fn(|l| raw(&snapshot.frontier[l])),
        empty: core::array::from_fn(|l| raw(&empty[l])),
    };
    (w, p)
}

// ---------- interface for the forest compiler ----------

fn digest(d: [u32; 8]) -> Digest {
    [
        M31(d[0]),
        M31(d[1]),
        M31(d[2]),
        M31(d[3]),
        M31(d[4]),
        M31(d[5]),
        M31(d[6]),
        M31(d[7]),
    ]
}

fn columns(flat: &[u32; cp::TRACE_CELLS]) -> [Vec<M31>; 16] {
    core::array::from_fn(|c| {
        let slice = &flat[c * 1024..(c + 1) * 1024];
        let mut column = Vec::with_capacity(slice.len());
        let mut r = 0;
        while r < slice.len() { column.push(M31(slice[r])); r += 1; }
        column
    })
}

/// The Lean `RustWitness` / `RustPublic` records of one compilation.
pub(super) struct CopyRecords {
    w: RW,
    p: RP,
}

/// The copy-built banks: `stable`, `late` and the merged semantic C1 trace.
pub(super) struct CopyBanks {
    pub(super) stable: [Vec<M31>; 16],
    pub(super) late: [Vec<M31>; 16],
    pub(super) merged: [Vec<M31>; 16],
}

impl CopyRecords {
    /// `recipient` is `Some` exactly for a private transfer; `out_value` is the
    /// recipient value or the withdrawal amount.
    pub(super) fn new(
        input: &PoolV1PairForestInputNoteWitnessV1,
        out_value: u32,
        recipient: Option<&PoolV1OutputNoteWitnessV1>,
        change: &PoolV1OutputNoteWitnessV1,
        snapshot: &PoolV1PairLiveSnapshotV1,
        asset: M31,
    ) -> Self {
        let (w, p) = records(input, out_value, recipient, change, snapshot, asset);
        Self { w, p }
    }

    /// Block 3: the input note commitment.
    pub(super) fn input_leaf(&self) -> Digest {
        digest(input_leaf_r(&self.w, &self.p))
    }

    /// The path digest after `levels` node blocks (`treeCurR`): 1 is the input
    /// pair leaf, 21 the lane root, 24 the global forest anchor.  Levels above
    /// 21 read the super-root siblings, which the caller must have checked
    /// canonical first.
    pub(super) fn path_digest(&self, levels: usize) -> Digest {
        digest(tree_cur_r(&self.w, &self.p, levels))
    }

    /// Block 26: the nullifier.
    pub(super) fn nullifier(&self) -> Digest {
        digest(note_digest_r(&self.w, &self.p, 26))
    }

    /// Block 29: the recipient commitment (transfer only).
    pub(super) fn recipient(&self) -> Digest {
        digest(recip_dr(&self.w, &self.p))
    }

    /// Block 32: the change commitment.
    pub(super) fn change(&self) -> Digest {
        digest(change_dr(&self.w, &self.p))
    }

    /// Block 33: the output pair.
    pub(super) fn output_pair(&self) -> Digest {
        digest(out_pair_r(&self.w, &self.p))
    }

    /// Block 53: the append root after the twenty live levels.
    pub(super) fn append_root(&self) -> Digest {
        digest(app_cur_r(&self.w, &self.p, 20))
    }

    /// The merged builder: `None` when the merge shape check fails.
    pub(super) fn banks(&self) -> Option<CopyBanks> {
        let (ok, stable, late, merged) = merged_banks(&self.w, &self.p);
        if !ok {
            return None;
        }
        Some(CopyBanks { stable: columns(&stable), late: columns(&late), merged: columns(&merged) })
    }
}

/// The extracted bank merge on production banks (each 16 columns of 1024
/// rows): `None` when `merge_check` fails, otherwise `merge_copy`.
pub(super) fn merge_banks(stable: &[Vec<M31>; 16], late: &[Vec<M31>; 16]) -> Option<[Vec<M31>; 16]> {
    let mut s = Box::new([0u32; cp::TRACE_CELLS]);
    let mut l = Box::new([0u32; cp::TRACE_CELLS]);
    for c in 0..16 {
        for r in 0..1024 {
            s[c * 1024 + r] = stable[c][r].0;
            l[c * 1024 + r] = late[c][r].0;
        }
    }
    if !cp::merge_check(&s, &l) {
        return None;
    }
    Some(columns(&cp::merge_copy(&s, &l)))
}

// Extraction-only equivalence harness; absent from normal prover/program builds.
#[cfg(kani)]
#[path = "../../../aspis-builder-reference/records.rs"]
mod records_proofs;

// Owned reference only for bounded proof/extraction builds.
#[cfg(any(kani, aeneas_ref))]
#[path = "../../../aspis-builder-reference/records_reference.rs"]
mod records_reference;

#[cfg(test)]
fn app_bit_r_pinned(p: &RP, n: usize) -> bool { ((p.next_pair_index >> n) & 1) != 0 }

#[cfg(test)]
fn app_sib_r_pinned(p: &RP, n: usize) -> [u32; 8] { if app_bit_r_pinned(p, n) { p.frontier[n] } else { p.empty[n] } }

#[cfg(test)]
fn app_cur_r_pinned(w: &RW, p: &RP, n: usize) -> [u32; 8] {
    if n == 0 { out_pair_r(w, p) } else {
        let c = app_cur_r_pinned(w, p, n - 1);
        let o = ordered_r(c, app_sib_r_pinned(p, n - 1), app_bit_r_pinned(p, n - 1));
        node_digest_r(o.0, o.1)
    }
}

#[cfg(test)]
fn inv_r_pinned(x: u32) -> u32 {
    let (mut b, mut e, mut acc) = (x as u64 % P as u64, (P - 2) as u64, 1u64);
    while e > 0 {
        if e & 1 == 1 { acc = acc * b % P as u64; }
        b = b * b % P as u64;
        e >>= 1;
    }
    acc as u32
}

#[cfg(test)]
fn parts_pinned(w: &RW, p: &RP) -> Parts {
    let blocks = (0..57).map(|h| rust_writer_chain(w, p, h)).collect();
    let (cur, l, r) = path_arrays(w, p);
    let path = Box::new(cp::write_path_block(w.bits, cur, l, r));
    let aux = cp::write_aux_block([w.input_value, w.output_value, w.change_value], in_rec(w), out_rec(w, p));
    Parts { blocks, path, aux }
}

#[cfg(test)]
fn records_pinned(input: &PoolV1PairForestInputNoteWitnessV1, out: u32, rec: Option<&PoolV1OutputNoteWitnessV1>,
           chg: &PoolV1OutputNoteWitnessV1, snapshot: &PoolV1PairLiveSnapshotV1, asset: M31) -> (RW, RP) {
    let pair = &input.pair;
    let other = if pair.selected_second { pair.pair_leaf.first_commitment } else { pair.pair_leaf.second_commitment };
    let mut bits = [0u32; 24];
    let mut sibs = [[0u32; 8]; 24];
    for level in 0..24 {
        let (bit, sib) = if level == 0 {
            (u32::from(pair.selected_second), other)
        } else if level <= 20 {
            (((pair.membership.index >> (level - 1)) & 1) as u32, pair.membership.siblings[level - 1])
        } else {
            (u32::from(input.super_root_directions[level - 21]), input.super_root_siblings[level - 21])
        };
        bits[level] = bit;
        sibs[level] = raw(&sib);
    }
    let empty = pair_empty_roots();
    let w = RW {
        input_value: pair.value,
        output_value: out,
        change_value: chg.value,
        sk: raw(&pair.nullifier_key),
        salt: raw(&pair.salt),
        bits,
        sibs,
        pair_first: raw(&pair.pair_leaf.first_commitment),
        pair_occupied: pair.pair_leaf.second_occupied.0,
        pair_second: raw(&pair.pair_leaf.second_commitment),
        pair_inverse: pair.pair_leaf.second_occupancy_inverse.0,
        recipient_owner: rec.map(|r| raw(&r.owner_key)).unwrap_or(ZERO8),
        recipient_salt: rec.map(|r| raw(&r.salt)).unwrap_or(ZERO8),
        change_owner: raw(&chg.owner_key),
        change_salt: raw(&chg.salt),
    };
    let p = RP {
        transfer: rec.is_some(),
        asset: asset.0,
        next_pair_index: snapshot.next_pair_index,
        frontier: core::array::from_fn(|l| raw(&snapshot.frontier[l])),
        empty: core::array::from_fn(|l| raw(&empty[l])),
    };
    (w, p)
}

#[cfg(test)]
fn columns_pinned(flat: &[u32; cp::TRACE_CELLS]) -> [Vec<M31>; 16] {
    core::array::from_fn(|c| flat[c * 1024..(c + 1) * 1024].iter().map(|x| M31(*x)).collect())
}


#[cfg(test)]
#[test]
fn cemit2_builder_differential() {
    use super::{pair_trace::PoolV1PairInputNoteWitnessV1, pair_tree_profile::PoolV1PairLeafWitnessV1, payment_relation::PoolV1MembershipWitnessV1};
    let mut seed = 7u32;
    for i in 0..16 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let d = core::array::from_fn(|j| M31((seed ^ j as u32) % P));
        let input = PoolV1PairForestInputNoteWitnessV1 {
            pair: PoolV1PairInputNoteWitnessV1 { nullifier_key: d, salt: d, value: seed,
                pair_leaf: PoolV1PairLeafWitnessV1 { first_commitment: d, second_occupied: M31::ONE, second_commitment: d, second_occupancy_inverse: M31::ONE },
                selected_second: i % 2 == 0, membership: PoolV1MembershipWitnessV1 { index: seed, siblings: [d; 20] } },
            super_root_siblings: [d; 3], super_root_directions: [true, false, true],
        };
        let output = PoolV1OutputNoteWitnessV1 { owner_key: d, salt: d, value: seed };
        let snapshot = PoolV1PairLiveSnapshotV1 { pool: [0; 32], deployment_domain: [0; 32], sequence: i, next_pair_index: if i == 0 { u64::MAX } else { seed as u64 }, current_root: d, frontier: [d; 20] };
        for recipient in [None, Some(&output)] {
            let (w, p) = records(&input, seed, recipient, &output, &snapshot, M31(77));
            assert_eq!((w.clone(), p.clone()), records_pinned(&input, seed, recipient, &output, &snapshot, M31(77)));
            for n in 0u32..20 { assert_eq!(app_bit_r(&p, n), app_bit_r_pinned(&p, n as usize)); assert_eq!(app_sib_r(&p, n), app_sib_r_pinned(&p, n as usize)); }
            assert_eq!(app_cur_r(&w, &p, 20), app_cur_r_pinned(&w, &p, 20));
            let a = parts(&w, &p); let b = parts_pinned(&w, &p);
            assert_eq!(a.blocks, b.blocks); assert_eq!(a.path, b.path); assert_eq!(a.aux, b.aux);
        }
        assert_eq!(inv_r(seed), inv_r_pinned(seed));
    }
    for x in [0, 1, P - 1, P, u32::MAX] { assert_eq!(inv_r(x), inv_r_pinned(x)); }
    let mut flat = Box::new([0; cp::TRACE_CELLS]);
    for i in 0..flat.len() { flat[i] = (i as u32).wrapping_mul(1664525); }
    assert_eq!(columns(&flat), columns_pinned(&flat));
}

#[cfg(test)]
mod shared_prep2_cast_tests {
    /// S2-10: on the branch `34 <= h && h <= 53` the conversion `(h - 34).try_into().unwrap()` to `u32`
    /// never fails and equals the plain cast: checked for every `h` of the branch.
    #[test]
    fn level_cast_equals_try_into_on_the_branch() {
        for h in 34usize..=53 {
            let old: u32 = (h - 34).try_into().unwrap();
            assert_eq!(old, (h - 34) as u32);
            assert!(old <= 19);
        }
    }
}
