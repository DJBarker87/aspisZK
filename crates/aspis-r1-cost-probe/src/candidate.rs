//! ADOPTED R1 VERIFIER (PREREG-PROOF-SIZE-2, 2026-10-19; prototype from the
//! proof-size feasibility test). UNPROVED: PROOF-SIZE-OBLIGATIONS-20261019.
//!
//! Two-transaction verifier for the fixed-length compact binary-multiproof
//! format (`crate::compact`), re-exported as `verifier::{tx1, tx2,
//! tx2_authenticated, parse_shape}`. Child module of `verifier`, so it reuses
//! the transcript, folding, accumulation, relation and checkpoint code
//! unchanged. Differences from the retired eight-way path
//! (`verifier::eight_way`, audit builds only), and nothing else:
//! - the stored proof is the compact format; semantic rows 14..26 and `y1`
//!   are expanded to their logical 32-byte form (zero high half) before any
//!   parse or hash, so every Fiat-Shamir message keeps its byte definition;
//! - C1, C2 and the folded tree are binary trees; authentication is one
//!   multiproof per tree per transaction batch (queries 0..SPLIT in stage 1,
//!   SPLIT..17 in stage 2), from fixed, zero-padded node slots;
//! - the checkpoint hashes the compact stored bytes.
use super::*;
use crate::compact::{self, CodecError, OPENING, SLOT_NODES, SPLIT};
use crate::multiproof::{self, Arity};
use aspis_core::state_only_private_merkle::private_leaf_hash_with_digest;

impl From<CodecError> for Error {
    fn from(_: CodecError) -> Self {
        Error::Parse
    }
}

#[inline(always)]
fn opening(proof: &[u8], i: usize) -> &[u8] {
    let at = compact::OFF_OPENINGS + i * OPENING;
    &proof[at..at + OPENING]
}
#[inline(always)]
fn slot(proof: &[u8], s: usize) -> &[u8] {
    &proof[compact::slot_offset(s)..compact::slot_offset(s + 1)]
}

/// Fixed length, magic, variant S2, zero header tail.
#[inline(never)]
pub fn parse_shape(proof: &[u8]) -> Result<Variant, Error> {
    if proof.len() != compact::PROOF_BYTES
        || &proof[..8] != compact::MAGIC.as_slice()
        || proof[8] != Variant::S2.tag()
        || proof[9..16] != [0u8; 7][..]
    {
        return Err(Error::Parse);
    }
    Ok(Variant::S2)
}

/// The shipped strict scan for every field outside the semantic prefix
/// (the semantic prefix is checked by `Prefix::parse` after expansion).
#[inline(never)]
fn canonical_scan(proof: &[u8]) -> Result<(), Error> {
    compact::check_values(&proof[compact::OFF_Y1..compact::OFF_INACTIVE])?;
    echeck(&proof[compact::OFF_INACTIVE..compact::OFF_INACTIVE + 32], false)?;
    echeck(&proof[compact::OFF_ROUND0..compact::OFF_FOLDED_ROOT], false)?;
    echeck(&proof[compact::OFF_ROUND1..compact::OFF_OPENINGS], false)?;
    for i in 0..17 {
        scan_opening(opening(proof, i))?;
    }
    Ok(())
}
/// The 26 base-field limbs of slot `s` of one opening.
#[inline(always)]
fn scan_slot_base(q: &[u8], s: usize) -> Result<(), Error> {
    for l in 0..26 {
  match M31::from_le_bytes(q[s * 120 + l * 4..s * 120 + l * 4 + 4].try_into().unwrap()) { Some(_) => {} None => return Err(Error::Parse) }
    }
    Ok(())
}
/// Slot `s` of one opening: the 26 base-field limbs, the C1 tail value, the two C2 values.
#[inline(always)]
fn scan_slot(q: &[u8], s: usize) -> Result<(), Error> {
    scan_slot_base(q, s)?; match
    K::from_le_bytes(&q[s * 120 + 104..s * 120 + 120]) { Some(_) => {} None => return Err(Error::Parse) } match
    K::from_le_bytes(&q[480 + s * 32..480 + s * 32 + 16]) { Some(_) => {} None => return Err(Error::Parse) } match
    K::from_le_bytes(&q[480 + s * 32 + 16..480 + s * 32 + 32]) { Some(_) => {} None => return Err(Error::Parse) }
    Ok(())
}
/// One opening: its four slots in order, then the folded values.
#[inline(always)]
fn scan_opening(q: &[u8]) -> Result<(), Error> {
    scan_slot(q, 0)?;
    scan_slot(q, 1)?;
    scan_slot(q, 2)?;
    scan_slot(q, 3)?;
    echeck(&q[672..800], false)
}

/// FUTURE-VERSION EXPERIMENT G3. Every check of the pinned scan is "this
/// little-endian 32-bit limb is below P", over byte ranges whose lengths are
/// multiples of eight, and every failure is `Error::Parse`. A 64-bit word `x`
/// holds two canonical limbs exactly when
/// `(x | (x + 0x0000000100000001)) & 0x8000000080000000 == 0`: bit 31 of a limb
/// is clear, and adding one does not set it (which happens only for P). The
/// low limb's increment cannot carry into the high limb unless the low limb
/// already failed. Same verdict on every input.
#[allow(dead_code)]
#[inline(never)]
fn canonical_scan_words(proof: &[u8]) -> Result<(), Error> {
    #[inline(always)]
    fn limbs_ok(bytes: &[u8]) -> bool {
        const ONES: u64 = 0x0000_0001_0000_0001;
        const HIGHS: u64 = 0x8000_0000_8000_0000;
        let mut bad = 0u64;
        let mut chunks=bytes.chunks_exact(48);
        for block in &mut chunks {
            let x = u64::from_le_bytes(block[0..8].try_into().unwrap());
            bad |= x | x.wrapping_add(ONES);
            let x = u64::from_le_bytes(block[8..16].try_into().unwrap());
            bad |= x | x.wrapping_add(ONES);
            let x = u64::from_le_bytes(block[16..24].try_into().unwrap());
            bad |= x | x.wrapping_add(ONES);
            let x = u64::from_le_bytes(block[24..32].try_into().unwrap());
            bad |= x | x.wrapping_add(ONES);
            let x = u64::from_le_bytes(block[32..40].try_into().unwrap());
            bad |= x | x.wrapping_add(ONES);
            let x = u64::from_le_bytes(block[40..48].try_into().unwrap());
            bad |= x | x.wrapping_add(ONES);
        }
        for w in chunks.remainder().chunks_exact(8) {
            let x = u64::from_le_bytes([w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]]);
            bad |= x | x.wrapping_add(ONES);
        }
        bytes.len() % 8 == 0 && bad & HIGHS == 0
    }
    let mut ok = limbs_ok(&proof[compact::OFF_Y1..compact::OFF_FOLDED_ROOT])
        && limbs_ok(&proof[compact::OFF_ROUND1..compact::OFF_OPENINGS]);
    for i in 0..17 {
        let q = opening(proof, i);
        ok = ok && limbs_ok(&q[..608]) && limbs_ok(&q[672..800]);
    }
    if ok { Ok(()) } else { Err(Error::Parse) }
}

/// Test oracle only: a copy of the pinned body of `canonical_scan`.
#[cfg(test)]
#[inline(never)]
fn canonical_scan_pinned(proof: &[u8]) -> Result<(), Error> {
    compact::check_values(&proof[compact::OFF_Y1..compact::OFF_INACTIVE])?;
    echeck(&proof[compact::OFF_INACTIVE..compact::OFF_INACTIVE + 32], false)?;
    echeck(&proof[compact::OFF_ROUND0..compact::OFF_FOLDED_ROOT], false)?;
    echeck(&proof[compact::OFF_ROUND1..compact::OFF_OPENINGS], false)?;
    for i in 0..17 {
        let q = opening(proof, i);
        for s in 0..4 {
            for l in 0..26 {
                M31::from_le_bytes(q[s * 120 + l * 4..s * 120 + l * 4 + 4].try_into().unwrap()).ok_or(Error::Parse)?;
            }
            K::from_le_bytes(&q[s * 120 + 104..s * 120 + 120]).ok_or(Error::Parse)?;
            for l in 0..2 {
                K::from_le_bytes(&q[480 + s * 32 + l * 16..480 + s * 32 + l * 16 + 16]).ok_or(Error::Parse)?;
            }
        }
        echeck(&q[672..800], false)?;
    }
    Ok(())
}

/// The empty query-bytes slice of the views built here (a named constant, not a literal in the returned struct).
const NO_QUERY_BYTES: &[u8] = &[];
/// View over the logical semantic/y1 buffers and the stored wide fields.
fn wide_view<'a>(proof: &'a [u8], semantic: &'a [u8], y1: &'a [u8]) -> Result<View<'a>, Error> {
    Ok(View {
        variant: Variant::S2,
        semantic,
        y1, inactive:
        match     E::from_le_bytes(&proof[compact::OFF_INACTIVE..compact::OFF_ROUND0]) { Some(v) => v, None => return Err(Error::Parse) },
        round0: &proof[compact::OFF_ROUND0..compact::OFF_FOLDED_ROOT],
        folded_root: Some(proof[compact::OFF_FOLDED_ROOT..compact::OFF_ROUND1].try_into().unwrap()),
        round1: &proof[compact::OFF_ROUND1..compact::OFF_FINAL],
        final_message: &proof[compact::OFF_FINAL..compact::OFF_OPENINGS],
        query_bytes: NO_QUERY_BYTES,
    })
}


#[inline(always)]
fn batch_keys(queries: &[u32; 17], lo: usize, n: usize, tree: usize) -> [u64; multiproof::MAX_BATCH] {
    let mut keys = [0u64; multiproof::MAX_BATCH];
    for j in 0..n {
        let u = queries[lo + j];
        let index = if tree == 2 { u / 4 } else { u };
        keys[j] = (u64::from(index) << 8) | j as u64;
    }
    keys
}


#[inline(always)]
fn sort_batch_keys(mut keys: [u64; multiproof::MAX_BATCH], n: usize) -> [u64; multiproof::MAX_BATCH] {
    for i in 1..n {
        let mut j = i;
        while j > 0 && batch_key_at(&keys, j - 1) > batch_key_at(&keys, j) {
            keys.swap(j - 1, j);
            j -= 1;
        }
    }
    keys
}


#[inline(always)]
fn batch_leaf<H: Digest32>(hash: H, tree: usize, q: &[u8]) -> [u8; 32] {
    match tree {
        0 => private_leaf_hash_with_digest(hash, merkle::C1_TAG, &q[..480], q[608..640].try_into().unwrap()),
        1 => private_leaf_hash_with_digest(hash, merkle::C2_TAG, &q[480..608], q[640..672].try_into().unwrap()),
        _ => private_leaf_hash_with_digest(hash, 0x72, &q[672..800], q[800..832].try_into().unwrap()),
    }
}


#[inline(always)]
fn same_batch_leaf(values: &[[u8; 32]; multiproof::MAX_BATCH], index: usize, leaf: [u8; 32]) -> bool {
    values[index] == leaf
}


#[inline(always)]
fn same_batch_index(values: &[u32; multiproof::MAX_BATCH], index: usize, expected: u32) -> bool {
    values[index] == expected
}


#[inline(always)]
fn batch_key_at(keys: &[u64; multiproof::MAX_BATCH], index: usize) -> u64 {
    keys[index]
}

/// Verify the three multiproofs of one batch. Indices are sorted as u64
/// keys (index << 8 | position) so leaf hashes are written once, in sorted
/// order; equal folded indices must carry identical leaves and are merged.
#[inline(never)]
fn batch_merkle<H: Digest32>(proof: &[u8], p: &Prepared, folded_root: &[u8; 32], batch: usize, hash: H) -> Result<(), Error> {
    let [root0, root1] = p.roots;
    batch_merkle_values(proof, p.queries, [root0, root1, *folded_root], batch, hash)
}

#[inline(always)]
fn batch_merkle_values<H: Digest32>(proof: &[u8], queries: [u32; 17], roots: [[u8; 32]; 3], batch: usize, hash: H) -> Result<(), Error> {
    let mut idx = [0u32; multiproof::MAX_BATCH];
    let mut val = [[0u8; 32]; multiproof::MAX_BATCH];
    let [root0, root1, root2] = roots;
    batch_tree(proof, queries, root0, batch, 0, &mut idx, &mut val, hash)?;
    batch_tree(proof, queries, root1, batch, 1, &mut idx, &mut val, hash)?;
    batch_tree(proof, queries, root2, batch, 2, &mut idx, &mut val, hash)?;
    Ok(())
}

#[cfg(not(feature = "merkle-single-pass"))]
#[inline(always)]
fn batch_tree<H: Digest32>(proof: &[u8], queries: [u32; 17], root: [u8; 32], batch: usize, tree: usize, idx: &mut [u32; multiproof::MAX_BATCH], val: &mut [[u8; 32]; multiproof::MAX_BATCH], hash: H) -> Result<(), Error> {
    let (lo, hi) = if batch == 0 { (0, SPLIT) } else { (SPLIT, 17) };
    let n = hi - lo;
    let s = 3 * batch + tree;
    let keys = sort_batch_keys(batch_keys(&queries, lo, n, tree), n);
    let mut d = 0;
    let mut key_position = 0;
    while key_position < n {
        let key = batch_key_at(&keys, key_position);
        key_position += 1;
        let index = (key >> 8) as u32;
        let q = opening(proof, lo + (key & 0xff) as usize);
        let leaf = batch_leaf(hash, tree, q);
        if d > 0 && same_batch_index(idx, d - 1, index) {
            if !same_batch_leaf(val, d - 1, leaf) {
                return Err(Error::Merkle);
            }
            continue;
        }
        idx[d] = index;
        val[d] = leaf;
        d += 1;
    }
    let count = multiproof::node_count(Arity::Two, &idx[..d]).ok_or(Error::Merkle)?;
    let nodes = slot(proof, s);
    // Padding is whole 32-byte words: scan it 8 bytes at a time.
    if count > SLOT_NODES[s] || nodes[32 * count..].chunks_exact(8).any(|w| u64::from_le_bytes(w.try_into().unwrap()) != 0) {
        return Err(Error::Parse);
    }
    if !multiproof::verify_in_place(hash, Arity::Two, &root, idx, val, d, &nodes[..32 * count]) {
        return Err(Error::Merkle);
    }
    Ok(())
}
/// Aspis new gate (replaces the pinned `batch_tree` when `merkle-single-pass` is on); equality with the pinned function is owed.
#[cfg(feature = "merkle-single-pass")]
#[inline(always)]
fn batch_tree<H: Digest32>(proof: &[u8], queries: [u32; 17], root: [u8; 32], batch: usize, tree: usize, idx: &mut [u32; multiproof::MAX_BATCH], val: &mut [[u8; 32]; multiproof::MAX_BATCH], hash: H) -> Result<(), Error> {
    let (lo, hi) = if batch == 0 { (0, SPLIT) } else { (SPLIT, 17) };
    let n = hi - lo;
    let s = 3 * batch + tree;
    let keys = sort_batch_keys(batch_keys(&queries, lo, n, tree), n);
    let mut d = 0;
    let mut key_position = 0;
    while key_position < n {
        let key = batch_key_at(&keys, key_position);
        key_position += 1;
        let index = (key >> 8) as u32;
        let q = opening(proof, lo + (key & 0xff) as usize);
        let leaf = batch_leaf(hash, tree, q);
        if d > 0 && same_batch_index(idx, d - 1, index) {
            if !same_batch_leaf(val, d - 1, leaf) {
                return Err(Error::Merkle);
            }
            continue;
        }
        idx[d] = index;
        val[d] = leaf;
        d += 1;
    }
    let nodes = slot(proof, s);
    debug_assert_eq!(nodes.len(), 32 * SLOT_NODES[s]);
    {
        merkle_tail_single_pass(hash, &root, idx, val, d, nodes)
    }
}

/// The pinned tail of `batch_tree`: count the sibling nodes, check the slot's
/// padding, then verify the counted prefix. `nodes` is the whole fixed slot
/// (its length is `32 * SLOT_NODES[s]`).
#[cfg(test)] #[inline(always)]
fn merkle_tail_two_pass<H: Digest32>(hash: H, root: &[u8; 32], idx: &mut [u32; multiproof::MAX_BATCH], val: &mut [[u8; 32]; multiproof::MAX_BATCH], d: usize, nodes: &[u8]) -> Result<(), Error> {
    let count = multiproof::node_count(Arity::Two, &idx[..d]).ok_or(Error::Merkle)?;
    // Padding is whole 32-byte words: scan it 8 bytes at a time.
    if 32 * count > nodes.len() || nodes[32 * count..].chunks_exact(8).any(|w| u64::from_le_bytes(w.try_into().unwrap()) != 0) {
        return Err(Error::Parse);
    }
    if !multiproof::verify_in_place(hash, Arity::Two, root, idx, val, d, &nodes[..32 * count]) {
        return Err(Error::Merkle);
    }
    Ok(())
}

/// FUTURE-VERSION EXPERIMENT E4a: one traversal. The verdict is deferred so
/// that every input gets the same result as the two-pass tail, error kind
/// included: malformed indices, then too many nodes for the slot or nonzero
/// padding, then a root mismatch.
#[allow(dead_code)]
#[inline(always)]
fn merkle_tail_single_pass<H: Digest32>(hash: H, root: &[u8; 32], idx: &mut [u32; multiproof::MAX_BATCH], val: &mut [[u8; 32]; multiproof::MAX_BATCH], d: usize, nodes: &[u8]) -> Result<(), Error> {
    let counted = if cfg!(feature = "merkle-in-place") {
        multiproof::verify_counting_direct(hash, root, idx, val, d, nodes)
    } else {
        multiproof::verify_counting(hash, root, idx, val, d, nodes)
    };
    merkle_verdict(counted, nodes)
}

/// The deferred verdict shared by the single-pass traversals.
#[allow(dead_code)]
#[inline(always)]
fn merkle_verdict(counted: multiproof::Counted, nodes: &[u8]) -> Result<(), Error> {
    match counted {
        multiproof::Counted::Malformed => Err(Error::Merkle),
        multiproof::Counted::Short => Err(Error::Parse),
        multiproof::Counted::Done { root_ok, used } => {
            if nodes[used..].chunks_exact(8).any(|w| u64::from_le_bytes(w.try_into().unwrap()) != 0) {
                Err(Error::Parse)
            } else if !root_ok {
                Err(Error::Merkle)
            } else {
                Ok(())
            }
        }
    }
}

/// The shipped per-query folding and accumulation, reading the candidate
/// opening (C1/C2 values at the shipped offsets 0..608, folded values at
/// 672..800). Merkle authentication was done per batch.
#[inline(always)]
fn query_values(proof: &[u8], p: &Prepared, mut a: Accumulator, g: &[E; 29], obs: Observer, geometry: &QueryGeometry, mut pending: BatchedWeights) -> Result<(Accumulator, BatchedWeights), Error> {
    let i = a.next;
    let u = p.queries[i] as usize;
    let q = opening(proof, i);
    let dots = crate::fast_dots::four_dots(q, g);
    crate::trace::value(9, 4 * i, dots[0]);
    crate::trace::value(9, 4 * i + 1, dots[1]);
    crate::trace::value(9, 4 * i + 2, dots[2]);
    crate::trace::value(9, 4 * i + 3, dots[3]);
    let inverse = *geometry.for_query(i);
    let folded = circle_fold_with_inverses(p.alpha[0], dots, &inverse);
    crate::trace::value(10, 2 * i, folded);
    let values = core::array::from_fn(|s| field(&q[672..800], s));
    if folded != values[u % 4] {
        return Err(Error::Query);
    }
    let folded = line_fold_with_inverses(p.alpha[1], values, &inverse);
    crate::trace::value(10, 2 * i + 1, folded);
    let z = geometry.line_z[i - geometry.start];
    let node = z.mul(z).double().sub(M31::ONE);
    accumulate_batched_with_node(p, &mut a, node, folded, &mut pending);
    mark(obs, Phase::Query(i));
    Ok((a, pending))
}


#[inline(always)]
fn query_loop(proof: &[u8], p: &Prepared, a: Accumulator, g: &[E; 29], obs: Observer, geometry: &QueryGeometry, pending: BatchedWeights, end: usize) -> Result<(Accumulator, BatchedWeights), Error> {
    let mut state = Ok((a, pending));
    loop {
        match state {
            Err(error) => return Err(error),
            Ok((a, pending)) => {
                if a.next >= end {
                    return Ok((a, pending));
                }
                state = query_values(proof, p, a, g, obs, geometry, pending);
            }
        }
    }
}

#[inline(never)]
fn prepare<H: Digest32>(public: Public<'_>, proof: &[u8], hash: H, obs: Observer, g: &mut [E; 29]) -> Result<Box<Prepared>, Error> {
    let mut logical = aspis_core::r0::heap::filled(compact::LOGICAL_SEMANTIC + compact::LOGICAL_Y1, 0u8).map_err(|_| Error::Allocation)?;
    let (semantic, y1) = logical.split_at_mut(compact::LOGICAL_SEMANTIC);
    compact::expand_semantic(&proof[compact::OFF_SEMANTIC..compact::OFF_Y1], semantic)?;
    compact::expand_values(&proof[compact::OFF_Y1..compact::OFF_INACTIVE], y1)?;
    let v = wide_view(proof, &logical[..compact::LOGICAL_SEMANTIC], &logical[compact::LOGICAL_SEMANTIC..])?;
    let sem = crate::r1_semantic::verify_observed(public, v.semantic, hash, obs).map_err(|_| Error::Semantic)?;
    mark(obs, Phase::Semantic);
    Prepared::new(&sem, &v, hash, g)
}

/// Stage 1: strict parse of the whole stored proof, semantic layer,
/// challenges, batch-A multiproofs and queries 0..SPLIT; returns the
/// checkpoint over the compact stored bytes.
#[inline(never)]
pub fn tx1<H: Digest32>(public: Public<'_>, public_bytes: &[u8], proof: &[u8], k: usize, hash: H, obs: Observer) -> Result<Vec<u8>, Error> {
    if k != SPLIT {
        return Err(Error::Parse);
    }
    parse_shape(proof)?;
    canonical_scan(proof)?;
    mark(obs, Phase::Parsed);
    let mut g = [E::ZERO; 29];
    let p = prepare(public, proof, hash, obs, &mut g)?;
    let a = Accumulator::new(Variant::S2)?;
    mark(obs, Phase::Prepare);
    let folded_root: [u8; 32] = proof[compact::OFF_FOLDED_ROOT..compact::OFF_ROUND1].try_into().unwrap();
    batch_merkle(proof, &p, &folded_root, 0, hash)?;
    mark(obs, Phase::Merkle(0));
    let geometry = QueryGeometry::for_range(&p.queries, 0, k)?;
    let pending = BatchedWeights::new(&a.weights)?;
    let (mut a, pending) = query_loop(proof, &p, a, &g, obs, &geometry, pending, k)?;
    pending.finish(&mut a.weights);
    let bytes = checkpoint(&p, &a, proof, public_bytes, hash);
    mark(obs, Phase::CheckpointWrite);
    Ok(bytes)
}

#[inline(never)]
fn tx2_common<H: Digest32>(public_bytes: &[u8], proof: &[u8], checkpoint: &[u8], hash: H, obs: Observer) -> Result<(), Error> {
    let (p, a) = resume(checkpoint, proof, public_bytes, Variant::S2, hash)?;
    if a.next != SPLIT {
        return Err(Error::Checkpoint);
    }
    let g = powers::<29>(p.gamma);
    mark(obs, Phase::CheckpointRead);
    let inactive = E::from_le_bytes(&proof[compact::OFF_INACTIVE..compact::OFF_ROUND0]).ok_or(Error::Parse)?;
    let folded_root: [u8; 32] = proof[compact::OFF_FOLDED_ROOT..compact::OFF_ROUND1].try_into().unwrap();
    batch_merkle(proof, &p, &folded_root, 1, hash)?;
    mark(obs, Phase::Merkle(SPLIT));
    let geometry = QueryGeometry::for_range(&p.queries, a.next, 17)?;
    let pending = BatchedWeights::new(&a.weights)?;
    let (a, pending) = query_loop(proof, &p, a, &g, obs, &geometry, pending, 17)?;
    // End the loop accumulator borrow before finishing its weights.
    let Accumulator { mut weights, rhs, power, next } = a;
    pending.finish(&mut weights);
    let a = Accumulator { weights, rhs, power, next };
    // Construct only the relation view after the last proof-consuming loop.
    let v = View {
        variant: Variant::S2, semantic: &[], y1: &[], inactive,
        round0: &proof[compact::OFF_ROUND0..compact::OFF_FOLDED_ROOT],
        folded_root: None,
        round1: &proof[compact::OFF_ROUND1..compact::OFF_FINAL],
        final_message: &proof[compact::OFF_FINAL..compact::OFF_OPENINGS],
        query_bytes: &[],
    };
    finish_relation(&v, &p, &a, obs)
}

/// Stage 2 with checkpoint provenance established by the caller (Pool
/// route); same precondition as the shipped `tx2_authenticated`.
#[inline(never)]
pub fn tx2_authenticated<H: Digest32>(public_bytes: &[u8], proof: &[u8], checkpoint: &[u8], hash: H, obs: Observer) -> Result<(), Error> {
    parse_shape(proof)?;
    mark(obs, Phase::Parsed);
    tx2_common(public_bytes, proof, checkpoint, hash, obs)
}

/// Stage 2 repeating the full canonical scan.
#[inline(never)]
pub fn tx2<H: Digest32>(public_bytes: &[u8], proof: &[u8], checkpoint: &[u8], hash: H, obs: Observer) -> Result<(), Error> {
    parse_shape(proof)?;
    canonical_scan(proof)?;
    mark(obs, Phase::Parsed);
    tx2_common(public_bytes, proof, checkpoint, hash, obs)
}

#[cfg(test)]
mod canonical_scan_tests {
    use super::*;
    /// The reshaped scan against the pinned nested-loop form (`canonical_scan_pinned`): on an all-zero buffer,
    /// and with every 32-bit limb position from the first scanned byte to the end of the openings set to P.
    #[test]
    fn reshaped_scan_equals_the_pinned_scan() {
        let mut proof = alloc::vec![0u8; compact::PROOF_BYTES];
        assert_eq!(canonical_scan(&proof), Ok(()));
        assert_eq!(canonical_scan(&proof), canonical_scan_pinned(&proof));
        let p = 0x7fff_ffffu32.to_le_bytes();
        let mut at = compact::OFF_Y1;
        while at + 4 <= compact::OFF_NODES {
            let saved: [u8; 4] = proof[at..at + 4].try_into().unwrap();
            proof[at..at + 4].copy_from_slice(&p);
            assert_eq!(canonical_scan(&proof), canonical_scan_pinned(&proof), "limb at {at}");
            proof[at..at + 4].copy_from_slice(&saved);
            at += 4;
        }
    }
}

// Aspis one-transaction verifier (module `one_tx`): single-invocation
// verifiers. Unproved. Not reachable from the two-transaction entrypoints.
#[path = "one_tx.rs"]
pub mod one_tx;

/// Differential test of `scan_slot` (and through it `scan_slot_base`) against the frozen bodies
/// (candidate.rs 65-79).
#[cfg(test)]
mod ok_or_explicit_match {
    extern crate std;
    use super::*;
    fn old_scan_slot_base(q: &[u8], s: usize) -> Result<(), Error> {
        for l in 0..26 {
            M31::from_le_bytes(q[s * 120 + l * 4..s * 120 + l * 4 + 4].try_into().unwrap()).ok_or(Error::Parse)?;
        }
        Ok(())
    }
    fn old_scan_slot(q: &[u8], s: usize) -> Result<(), Error> {
        old_scan_slot_base(q, s)?;
        K::from_le_bytes(&q[s * 120 + 104..s * 120 + 120]).ok_or(Error::Parse)?;
        K::from_le_bytes(&q[480 + s * 32..480 + s * 32 + 16]).ok_or(Error::Parse)?;
        K::from_le_bytes(&q[480 + s * 32 + 16..480 + s * 32 + 32]).ok_or(Error::Parse)?;
        Ok(())
    }
    fn next(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }
    /// Little-endian 4-byte limbs, mostly canonical M31 values, with the edges 0, p - 1, p, p + 1 and 2^32 - 1;
    /// with probability 1/4 per 16-byte group the group is zero (so wide values with a zero high half occur).
    fn limbs(s: &mut u64, n: usize) -> std::vec::Vec<u8> {
        let mut out = std::vec::Vec::new();
        while out.len() < n {
            let zero = next(s) % 4 == 0;
            for _ in 0..4 {
                let v = if zero { 0 } else { match next(s) % 32 { 0 => 0, 1 => 0x7fff_fffe, 2 => 0x7fff_ffff, 3 => 0x8000_0000, 4 => u32::MAX, _ => (next(s) as u32) % 0x7fff_ffff } };
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        out.truncate(n);
        out
    }
    #[test]
    fn same_result() {
        let mut st = 9u64;
        let mut seen = [0usize; 2];
        for n in 0..20_000 {
            let mut q = limbs(&mut st, 800);
            // Mostly canonical openings, so that the later checks of a slot are reached.
            if n % 2 == 0 { for x in q.iter_mut().skip(3).step_by(4) { *x &= 0x3f; } }
            for s in 0..4 {
                let r = scan_slot(&q, s);
                seen[r.is_ok() as usize] += 1;
                assert_eq!(r, old_scan_slot(&q, s));
            }
        }
        assert!(seen[0] > 1000 && seen[1] > 1000);
    }
}

/// Differential test of `wide_view` against its frozen body (commit 3d700effcabe, candidate.rs 151-163). The frozen
/// body is kept verbatim; adapted only by its name. The complete result is compared (every field of the view, the
/// slices by address and length, or the error value), and where the frozen body panics (a proof shorter than the
/// fields it reads) the new one must panic with the same message.
#[cfg(test)]
mod differential_wide_view {
    extern crate std;
    use super::*;
    use alloc::vec::Vec;
    use aspis_core::field::P;

    fn frozen_wide_view<'a>(proof: &'a [u8], semantic: &'a [u8], y1: &'a [u8]) -> Result<View<'a>, Error> {
        Ok(View {
            variant: Variant::S2,
            semantic,
            y1,
            inactive: E::from_le_bytes(&proof[compact::OFF_INACTIVE..compact::OFF_ROUND0]).ok_or(Error::Parse)?,
            round0: &proof[compact::OFF_ROUND0..compact::OFF_FOLDED_ROOT],
            folded_root: Some(proof[compact::OFF_FOLDED_ROOT..compact::OFF_ROUND1].try_into().unwrap()),
            round1: &proof[compact::OFF_ROUND1..compact::OFF_FINAL],
            final_message: &proof[compact::OFF_FINAL..compact::OFF_OPENINGS],
            query_bytes: NO_QUERY_BYTES,
        })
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
        /// A canonical limb: 0, 1, 2, p - 2 or p - 1 with probability 3/8, otherwise uniform below p.
        fn limb(&mut self) -> u32 {
            match self.next() % 8 {
                0 => 0,
                1 => 1,
                2 => [2, P - 2, P - 1][(self.next() % 3) as usize],
                _ => (self.next() % u64::from(P)) as u32,
            }
        }
        /// Any limb: as `limb`, or with probability 1/16 one of p, p + 1, 2^31, u32::MAX.
        fn any_limb(&mut self) -> u32 {
            if self.next() % 16 == 0 {
                [P, P + 1, 1 << 31, u32::MAX][(self.next() % 4) as usize]
            } else {
                self.limb()
            }
        }
        fn bytes(&mut self, n: usize) -> Vec<u8> {
            (0..n).map(|_| self.next() as u8).collect()
        }
    }

    /// Eight little-endian limbs into 32 bytes.
    fn put(out: &mut [u8], limbs: [u32; 8]) {
        for (k, limb) in limbs.iter().enumerate() {
            out[4 * k..4 * k + 4].copy_from_slice(&limb.to_le_bytes());
        }
    }

    /// The panic message, or the value.
    fn outcome<T>(f: impl FnOnce() -> T) -> Result<T, std::string::String> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|payload| {
            if let Some(s) = payload.downcast_ref::<&str>() {
                std::string::String::from(*s)
            } else if let Some(s) = payload.downcast_ref::<std::string::String>() {
                s.clone()
            } else {
                std::string::String::from("non-string panic payload")
            }
        })
    }

    /// Every field of a view: each slice as (address, length), an empty slice as (0, 0); the inactive value; the
    /// folded root as (address, bytes).
    type Key = (Variant, [(usize, usize); 6], E, Option<(usize, [u8; 32])>);
    fn key(v: View<'_>) -> Key {
        fn s(x: &[u8]) -> (usize, usize) {
            if x.is_empty() {
                (0, 0)
            } else {
                (x.as_ptr() as usize, x.len())
            }
        }
        (
            v.variant,
            [s(v.semantic), s(v.y1), s(v.round0), s(v.round1), s(v.final_message), s(v.query_bytes)],
            v.inactive,
            v.folded_root.map(|r| (r.as_ptr() as usize, *r)),
        )
    }

    /// Proof lengths: zero, and one short, exact and one long at the end of every field the view reads, and at
    /// the full proof length.
    fn lengths() -> [usize; 23] {
        use compact::*;
        [
            0,
            1,
            OFF_INACTIVE,
            OFF_ROUND0 - 1,
            OFF_ROUND0,
            OFF_ROUND0 + 1,
            OFF_FOLDED_ROOT - 1,
            OFF_FOLDED_ROOT,
            OFF_FOLDED_ROOT + 1,
            OFF_ROUND1 - 1,
            OFF_ROUND1,
            OFF_ROUND1 + 1,
            OFF_FINAL - 1,
            OFF_FINAL,
            OFF_FINAL + 1,
            OFF_OPENINGS - 1,
            OFF_OPENINGS,
            OFF_OPENINGS + 1,
            PROOF_BYTES - 1,
            PROOF_BYTES,
            PROOF_BYTES + 1,
            OFF_INACTIVE + 16,
            OFF_INACTIVE + 31,
        ]
    }

    /// The inactive field: canonical, or one limb (0 or 7) non-canonical.
    fn inactive_variants(rng: &mut Rng) -> [[u32; 8]; 9] {
        let good: [u32; 8] = core::array::from_fn(|_| rng.limb());
        let mut out = [good; 9];
        for (k, v) in [P, P + 1, 1 << 31, u32::MAX].into_iter().enumerate() {
            out[1 + 2 * k][0] = v;
            out[2 + 2 * k][7] = v;
        }
        out
    }

    /// [view, Parse, panic]
    fn compare(proof: &[u8], semantic: &[u8], y1: &[u8], seen: &mut [usize; 3]) {
        let new = outcome(|| wide_view(proof, semantic, y1).map(key));
        let old = outcome(|| frozen_wide_view(proof, semantic, y1).map(key));
        assert_eq!(new, old, "proof length {} inactive {:?}", proof.len(), proof.get(compact::OFF_INACTIVE..compact::OFF_ROUND0));
        seen[match new {
            Ok(Ok(_)) => 0,
            Ok(Err(_)) => 1,
            Err(_) => 2,
        }] += 1;
    }

    #[test]
    fn same_result_as_frozen_body() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0x01de_0000_0000_000a);
        let mut seen = [0usize; 3];
        let mut cases = 0usize;
        let semantic = rng.bytes(SEMANTIC_BYTES);
        let y1 = rng.bytes(29 * 32);
        // Every length edge with three inactive fields (canonical, limb 0 = p, limb 7 = p): the short lengths panic
        // in both bodies, or return Parse in both when the inactive field is present and non-canonical.
        for length in lengths() {
            let variants = inactive_variants(&mut rng);
            for limbs in [variants[0], variants[1], variants[2]] {
                let mut proof = rng.bytes(compact::PROOF_BYTES + 1);
                put(&mut proof[compact::OFF_INACTIVE..compact::OFF_ROUND0], limbs);
                compare(&proof[..length], &semantic, &y1, &mut seen);
                cases += 1;
            }
        }
        // Full-length proofs: every inactive variant, with empty and non-empty semantic and y1 buffers.
        for _ in 0..20 {
            for limbs in inactive_variants(&mut rng) {
                let mut proof = rng.bytes(compact::PROOF_BYTES);
                put(&mut proof[compact::OFF_INACTIVE..compact::OFF_ROUND0], limbs);
                compare(&proof, &semantic, &y1, &mut seen);
                compare(&proof, &[], &[], &mut seen);
                cases += 2;
            }
        }
        // Random full-length proofs: inactive limbs over the whole range, some non-canonical.
        for _ in 0..20_000 {
            let mut proof = rng.bytes(compact::PROOF_BYTES);
            let limbs = core::array::from_fn(|_| rng.any_limb());
            put(&mut proof[compact::OFF_INACTIVE..compact::OFF_ROUND0], limbs);
            let s = (rng.next() % 64) as usize;
            compare(&proof, &semantic[..s], &y1[s..], &mut seen);
            cases += 1;
        }
        assert_eq!(cases, 23 * 3 + 20 * 9 * 2 + 20_000);
        assert!(seen[0] > 5_000 && seen[1] > 1_000 && seen[2] > 10, "{seen:?}");
        std::println!(
            "differential_wide_view: {cases} cases (view {}, Parse {}, panic in both {}), {} ms",
            seen[0],
            seen[1],
            seen[2],
            start.elapsed().as_millis()
        );
    }
}

/// Differential test of `parse_shape` against its frozen body (commit 3d700effcabe, candidate.rs 40-49). The frozen
/// body is kept verbatim; adapted only by its name and by dropping `pub` and `#[inline(never)]`.
#[cfg(test)]
mod differential_parse_shape {
    extern crate std;
    use super::*;
    use alloc::vec::Vec;

    fn frozen_parse_shape(proof: &[u8]) -> Result<Variant, Error> {
        if proof.len() != compact::PROOF_BYTES
            || &proof[..8] != compact::MAGIC
            || proof[8] != Variant::S2.tag()
            || proof[9..16].iter().any(|&x| x != 0)
        {
            return Err(Error::Parse);
        }
        Ok(Variant::S2)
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
        fn bytes(&mut self, n: usize) -> Vec<u8> {
            (0..n).map(|_| self.next() as u8).collect()
        }
    }

    fn header(proof: &mut [u8]) {
        proof[..8].copy_from_slice(&compact::MAGIC[..]);
        proof[8] = Variant::S2.tag();
        proof[9..16].fill(0);
    }

    #[test]
    fn same_result_as_frozen_body() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0x5a9e_0000_0000_000b);
        // [Ok, Parse]
        let mut seen = [0usize; 2];
        let mut cases = 0usize;
        let check = |proof: &[u8], seen: &mut [usize; 2]| {
            let new = parse_shape(proof);
            assert_eq!(new, frozen_parse_shape(proof), "length {} header {:?}", proof.len(), &proof[..proof.len().min(16)]);
            seen[usize::from(new.is_err())] += 1;
        };
        let mut proof = rng.bytes(compact::PROOF_BYTES + 1);
        header(&mut proof);
        // Every length from 0 to 17, and one short, exact and one long.
        for length in (0..=17).chain([compact::PROOF_BYTES - 1, compact::PROOF_BYTES, compact::PROOF_BYTES + 1]) {
            check(&proof[..length], &mut seen);
            cases += 1;
        }
        // Every value of every header byte, at the exact length.
        for position in 0..16 {
            for value in 0..=255u8 {
                let mut p = proof[..compact::PROOF_BYTES].to_vec();
                p[position] = value;
                check(&p, &mut seen);
                cases += 1;
            }
        }
        // Random headers: valid magic and tag, tail bytes zero or with up to three random bytes.
        for n in 0..20_000 {
            let mut p = proof[..compact::PROOF_BYTES].to_vec();
            for _ in 0..(n % 4) {
                p[9 + (rng.next() % 7) as usize] = rng.next() as u8;
            }
            if n % 5 == 0 {
                p[(rng.next() % 9) as usize] = rng.next() as u8;
            }
            check(&p, &mut seen);
            cases += 1;
        }
        assert_eq!(cases, 21 + 16 * 256 + 20_000);
        assert!(seen[0] > 1_000 && seen[1] > 1_000, "{seen:?}");
        std::println!(
            "differential_parse_shape: {cases} cases (Ok {}, Parse {}), {} ms",
            seen[0],
            seen[1],
            start.elapsed().as_millis()
        );
    }
}
