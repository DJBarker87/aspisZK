#!/usr/bin/env python3
"""Measurement-only harness overlay for worst-case 2^21, q=21 CU benchmarking.

Adds `prove_f5w24_worst_case` to `crates/aspis-r1-cost-probe/src/f5w24_prover.rs`
(compiled ONLY on the host under `#[cfg(feature = "prover")]`, never into the SBF
verifier ELF). Not part of the frozen V2 design of record; used strictly to grind
genuine transcripts whose 21 query indices attain the mathematical maximum binary
Merkle siblings [347, 347, 307] and parents 1,061 (367 + 367 + 327) on the
unmodified verifier ELF.
"""

from pathlib import Path
import sys


HELPER = r'''
/// Measurement-only result for worst-case binary Merkle query set benchmarking.
pub struct WorstCaseProofResult {
    pub proof: Vec<u8>,
    pub ranks: [usize; 3],
    pub queries: [u32; QUERIES],
    pub used_c: usize,
    pub used_f: usize,
    pub par_c: usize,
    pub par_f: usize,
    pub odd_c: usize,
    pub odd_f: usize,
    pub sort_swaps: usize,
    pub counter: u64,
}

fn wc_merkle_stats(indices: &[u32]) -> (usize, usize, usize) {
    let mut row: Vec<u32> = indices.to_vec();
    let mut sibs = 0usize;
    let mut parents = 0usize;
    let mut odd_sibs = 0usize;
    for _ in 0..TOTAL_TREE_LEVELS {
        let mut next = Vec::with_capacity(row.len());
        let mut i = 0usize;
        while i < row.len() {
            let cur = row[i];
            let p = cur >> 1;
            if i + 1 < row.len() && (row[i + 1] >> 1) == p {
                i += 2;
            } else {
                sibs += 1;
                if (cur & 1) == 1 {
                    odd_sibs += 1;
                }
                i += 1;
            }
            parents += 1;
            next.push(p);
        }
        row = next;
    }
    (sibs, parents, odd_sibs)
}

fn wc_sort_swaps(queries: &[u32; QUERIES]) -> usize {
    let mut keys = [0u64; QUERIES];
    for i in 0..QUERIES {
        keys[i] = (u64::from(queries[i]) << 8) | i as u64;
    }
    let mut swaps = 0usize;
    for i in 1..QUERIES {
        let mut j = i;
        while j > 0 && keys[j - 1] > keys[j] {
            keys.swap(j - 1, j);
            swaps += 1;
            j -= 1;
        }
    }
    swaps
}

/// Measurement-only harness: constructs genuine 2^21, q=21 proofs on the unmodified
/// protocol by varying the private 32-byte salt of the single unopened inactive folded
/// leaf `(1 << TOTAL_TREE_LEVELS) - 1` until `queries` attains the exact worst-case
/// binary Merkle capacity `[347, 347, 307]` siblings and `1,061` parents. Returns
/// `(hits_found, max_odd_proof, min_odd_proof)` for CU ceiling and sensitivity measurement.
pub fn prove_f5w24_worst_case(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    raw_hash: HashFn,
    seed: &[u8; 32],
    max_trials: u64,
    threads: usize,
) -> Result<(usize, WorstCaseProofResult, WorstCaseProofResult), Error> {
    use sha2::{Digest as _, Sha256};

    let hash = LegacyHashFn(raw_hash);
    let fast_sha = (raw_hash as usize) == (aspis_prover::HOST_HASH as usize);
    let shared1024 = SharedLoPoints::new(STREAM_BLOCK)?;
    let shared256 = SharedLoPoints::new(SUBTREE_LEAVES)?;

    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;
    let fixture_secret = |dom: &[u8]| -> [u8; 32] {
        raw_hash(&[dom, seed, &public_bytes, &[Variant::S2.tag()]])
    };
    let context = StateOnlyHidingContext::pool_v1_pair_forest_v1(
        raw_hash(&[&public_bytes]),
        fixture_secret(b"UNPROVED:V2:F5W24:fixture-mask-nonce"),
    );
    let ctx_bytes = context.encode();
    let binding = raw_hash(&[
        b"UNPROVED:V2:F5W24:PRIVATE-ATTEMPT",
        &public_bytes,
        &[Variant::S2.tag()],
        &ctx_bytes,
    ]);
    let attempt = StateOnlyAttemptSecrets::deterministic_spend_fixture(
        context.mask_nonce,
        fixture_secret(b"UNPROVED:V2:F5W24:fixture-field-entropy"),
        fixture_secret(b"UNPROVED:V2:F5W24:fixture-leaf-seed"),
    );
    let mut nonce_store = InMemoryStateOnlyMaskNonceStore::default();
    let (reserved, _) = attempt
        .reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest(
            hash,
            binding,
            context,
            &mut nonce_store,
        )
        .map_err(|_| Error::Semantic)?;
    let private_trace_seed = reserved
        .derive_pool_v1_leaf_salt_with_digest(hash, context, 0x7e, 0)
        .map_err(|_| Error::Semantic)?;
    let private_col_seed = reserved
        .derive_pool_v1_leaf_salt_with_digest(hash, context, 0x7f, 0)
        .map_err(|_| Error::Semantic)?;
    let mut noised = Box::new(trace.clone());
    apply_hiding_noise_24(&mut noised, raw_hash, &private_trace_seed);
    let masks = ACTIVE_ROW_MASKS_24;

    let d_rows = Box::new(derive_balanced_d(hash, &private_col_seed, &ctx_bytes, &masks));
    let h1_pad_rows = Box::new(derive_balanced_h_padding(hash, b"UNPROVED:V2:F5H:H1-PAD", &private_col_seed, &ctx_bytes, &masks));
    let h2_pad_rows = Box::new(derive_balanced_h_padding(hash, b"UNPROVED:V2:F5H:H2-PAD", &private_col_seed, &ctx_bytes, &masks));

    let mut base_rows: Box<[[M31; 1024]; 27]> = vec![[M31::ZERO; 1024]; 27].into_boxed_slice().try_into().unwrap();
    let mut base_coeffs: Box<[[M31; 1024]; 27]> = vec![[M31::ZERO; 1024]; 27].into_boxed_slice().try_into().unwrap();
    for i in 0..27 {
        base_rows[i] = noised.base_column_array(i);
        base_coeffs[i] = Variant::S2.coefficients(&base_rows[i]);
    }
    let d_coeffs = Box::new(Variant::S2.coefficients(&d_rows));

    let salt_seed = reserved
        .derive_pool_v1_leaf_salt_with_digest(hash, context, 0x7d, 0)
        .map_err(|_| Error::Semantic)?;
    let c1_salt_seed = derive_salt_seed(hash, &salt_seed, &ctx_bytes, merkle::C1_TAG);
    let c2_salt_seed = derive_salt_seed(hash, &salt_seed, &ctx_bytes, merkle::C2_TAG);
    let folded_salt_seed = derive_salt_seed(hash, &salt_seed, &ctx_bytes, 0x72);

    let c1_tree = commit_c1_f5(hash, fast_sha, &shared1024, &base_coeffs, &d_coeffs, &c1_salt_seed)?;
    let c1_root = c1_tree.root();

    let mut sem_bytes = Vec::with_capacity(crate::f5w24_format::SEMANTIC_BYTES);
    sem_bytes.extend_from_slice(&c1_root);
    let mut state = hash.digest(&[
        r1_wire::DOMAIN,
        DOMAIN_TAG,
        &[0],
        &(public_bytes.len() as u32).to_le_bytes(),
        &public_bytes,
        &c1_root,
    ]);
    let absorb_sample = |row: u8, payload: &[u8], st: &mut [u8; 32], buf: &mut Vec<u8>| -> Result<F, Error> {
        let framed = encode_record_f5(row, payload)?;
        let absorbed = hash.digest(&[st, &[0, 0xa0 + row], &framed]);
        let block = hash.digest(&[&absorbed, &[1]]);
        *st = hash.digest(&[&absorbed, &[2]]);
        buf.extend_from_slice(&framed);
        Ok(ordinary_sample_f(&block))
    };
    let mut wide = [F::ZERO; 17];
    wide[13] = absorb_sample(0, &[], &mut state, &mut sem_bytes)?;
    wide[14] = absorb_sample(1, &[], &mut state, &mut sem_bytes)?;
    wide[15] = absorb_sample(2, &[], &mut state, &mut sem_bytes)?;
    wide[16] = absorb_sample(3, &[], &mut state, &mut sem_bytes)?;

    let variant24 = match public.payment {
        PaymentPublic24::PrivateTransfer(_) => Variant24::PrivateTransfer,
        PaymentPublic24::Withdrawal(_) => Variant24::Withdrawal,
    };
    let h1_rows = {
        let h1_active = build_copy_helper_f5w24(&noised.state, public.transition.live_snapshot.next_pair_index, variant24, wide[13], wide[14]);
        let mut out = Box::new([F::ZERO; 1024]);
        for r in 0..1024 { out[r] = h1_active[r].add(h1_pad_rows[r]); }
        out
    };
    let h2_rows = {
        let h2_active = build_copy_helper_f5w24(&noised.state, public.transition.live_snapshot.next_pair_index, variant24, wide[15], wide[16]);
        let mut out = Box::new([F::ZERO; 1024]);
        for r in 0..1024 { out[r] = h2_active[r].add(h2_pad_rows[r]); }
        out
    };
    let h1_coeffs = Box::new(Variant::S2.coefficients(&h1_rows));
    let h2_coeffs = Box::new(Variant::S2.coefficients(&h2_rows));
    let c2_tree = commit_c2_f5(hash, fast_sha, &shared1024, &h1_coeffs, &h2_coeffs, &c2_salt_seed)?;
    let c2_root = c2_tree.root();

    wide[12] = absorb_sample(4, &c2_root, &mut state, &mut sem_bytes)?;
    for row in 5..16u8 {
        wide[(row - 5) as usize] = absorb_sample(row, &[], &mut state, &mut sem_bytes)?;
    }
    let mask_sum = cube_sum_f(&d_coeffs);
    wide[11] = absorb_sample(16, &mask_sum.to_le_bytes(), &mut state, &mut sem_bytes)?;

    let columns_ref = ColumnsRef { base: &base_rows, h1: &h1_rows, h2: &h2_rows, d: &d_rows };
    let mask_at = |x: &[F; 10]| -> F {
        let mut sum = F::ZERO;
        for i in 0..10 {
            let start = if i < 8 { 64 + 32 * i } else { 960 + 32 * (i - 8) };
            let mut val = F::ZERO;
            for j in (0..28).rev() {
                let k = start + j + 2 * (j / 14);
                val = val.mul_add(x[i], d_coeffs[k]);
            }
            sum = sum.add(val);
        }
        sum
    };
    let (alpha, _) = prove_sumcheck_f5(hash, &mut state, &mut sem_bytes, mask_sum, &columns_ref, &mut |claims, x| {
        let term = terminal_f5w24(public, claims, x, &wide).map_err(|_| Error::Semantic)?;
        Ok(mask_at(x).add(wide[11].mul(term)))
    })?;
    let claims = point_claims_f5(&columns_ref, &alpha);

    let mut alpha_pows = [[F::ZERO; 28]; 10];
    for i in 0..10 {
        let mut p = F::ONE;
        for j in 0..28 { alpha_pows[i][j] = p; p = p.mul(alpha[i]); }
    }
    let extras: [F; COLS] = core::array::from_fn(|l| {
        let mut sum = F::ZERO;
        if l < 27 {
            let coeff = &base_coeffs[l];
            for i in 0..10 {
                let start = if i < 8 { 64 + 32 * i } else { 960 + 32 * (i - 8) };
                for j in 0..28 {
                    let k = start + j + 2 * (j / 14);
                    sum = sum.add(alpha_pows[i][j].mul_m31(coeff[k]));
                }
            }
        } else {
            let coeff: &[F; 1024] = if l == 27 { &h1_coeffs } else if l == 28 { &h2_coeffs } else { &d_coeffs };
            for i in 0..10 {
                let start = if i < 8 { 64 + 32 * i } else { 960 + 32 * (i - 8) };
                for j in 0..28 {
                    let k = start + j + 2 * (j / 14);
                    sum = sum.add(alpha_pows[i][j].mul(coeff[k]));
                }
            }
        }
        sum
    });
    let mut payload25 = Vec::with_capacity(4 * COLS * F_BYTES);
    for c_row in &claims { for v in c_row { payload25.extend_from_slice(&v.to_le_bytes()); } }
    for v in &extras { payload25.extend_from_slice(&v.to_le_bytes()); }
    let rec27 = encode_record_f5(27, &payload25)?;
    let ([z0, z1, z2], state3) = sample_ood_f_simul(state, &rec27, hash).ok_or(Error::Rejected)?;
    sem_bytes.extend_from_slice(&rec27);

    let eval_at_ood = |pt: QuinticCirclePoint| -> [F; COLS] {
        let mut basis = [F::ONE; 512];
        let mut width = 1usize;
        let mut factor = pt.x;
        while width < 512 {
            for j in 0..width { basis[width + j] = basis[j].mul(factor); }
            width *= 2;
            let sq = factor.mul(factor);
            factor = sq.add(sq).sub(F::ONE);
        }
        core::array::from_fn(|l| {
            let mut p0 = F::ZERO;
            let mut p1 = F::ZERO;
            if l < 27 {
                let col = &base_coeffs[l];
                for k in 0..512 {
                    p0 = p0.add(basis[k].mul_m31(col[2 * k]));
                    p1 = p1.add(basis[k].mul_m31(col[2 * k + 1]));
                }
            } else {
                let col: &[F; 1024] = if l == 27 { &h1_coeffs } else if l == 28 { &h2_coeffs } else { &d_coeffs };
                for k in 0..512 {
                    p0 = p0.add(col[2 * k].mul(basis[k]));
                    p1 = p1.add(col[2 * k + 1].mul(basis[k]));
                }
            }
            p0.add(pt.y.mul(p1))
        })
    };
    let ep0 = eval_at_ood(z0);
    let ep1 = eval_at_ood(z1);
    let y2 = eval_at_ood(z2);
    let mut ood_bytes = Vec::with_capacity(crate::f5w24_format::OOD_ENDPOINTS_BYTES);
    ood_bytes.extend_from_slice(&encode_f_slice(&ep0));
    ood_bytes.extend_from_slice(&encode_f_slice(&ep1));
    ood_bytes.extend_from_slice(&encode_f_slice(&y2));

    let mut t = TranscriptF5::new(hash, state3, Variant::S2);
    let gp = t.sample_affine_g(30, &ood_bytes);
    let mut q = vec![G::ZERO; 1024];
    for j in 0..1024 {
        let mut acc = G::from_m31(base_coeffs[0][j]);
        for l in 1..27 { acc = acc.add(gp[l].mul_m31(base_coeffs[l][j])); }
        acc = acc.add(gp[27].mul_f(h1_coeffs[j]));
        acc = acc.add(gp[28].mul_f(h2_coeffs[j]));
        acc = acc.add(gp[29].mul_f(d_coeffs[j]));
        q[j] = acc;
    }

    let w = PointWeightsF5W24::new(alpha, &[z0, z1, z2])?;
    let inactive_bytes = G::ZERO.to_le_bytes();
    let kappa = t.scalar_f(31, &inactive_bytes, false);
    let weights = w.materialize(kappa);
    let c0 = round_poly_gf(&q, &weights);
    let c0_bytes = encode_g_slice(&[c0[0], c0[1], c0[2], c0[3], c0[5], c0[6]]);
    let alpha0 = t.scalar_g(32, &c0_bytes, false);
    let q1 = fold_g(&q, alpha0, false);
    let w1 = fold_f_to_g_dual(&weights, alpha0);

    let mut folded_tree = commit_folded_g(hash, fast_sha, &shared1024, &q1, &folded_salt_seed)?;
    let c1 = round_poly_gg(&q1, &w1);
    let c1_bytes = encode_g_slice(&[c1[0], c1[1], c1[2], c1[3], c1[5], c1[6]]);
    let t_state_before_33 = t.state;

    // Precompute exact 20 left-siblings on the rightmost path of folded_tree (leaf = 2^21 - 1).
    let last_sid = (TOP_LEAVES - 1) as u32;
    let last_sub_leaves = subtree_folded_leaves_g(hash, fast_sha, &shared1024, &q1, &folded_salt_seed, last_sid)?;
    let last_local = LocalSubtree::new(hash, last_sid, last_sub_leaves, fast_sha);
    let mut right_path_sibs = [[0u8; 32]; TOTAL_TREE_LEVELS - 1];
    let mut idx_local = SUBTREE_LEAVES - 1;
    for d in 0..KEEP_LEVEL {
        right_path_sibs[d] = last_local.levels[d][idx_local ^ 1];
        idx_local >>= 1;
    }
    let mut idx_top = TOP_LEAVES - 1;
    for d in 0..(TOP_TREE_LEVELS - 1) {
        right_path_sibs[KEEP_LEVEL + d] = folded_tree.levels[d][idx_top ^ 1];
        idx_top >>= 1;
    }
    let left_half = folded_tree.levels[TOP_TREE_LEVELS - 1][0];
    // Verify precomputed sibling path reproduces exact original folded_root!
    {
        let orig_salt = salt_at(hash, &folded_salt_seed, (1usize << TOTAL_TREE_LEVELS) - 1);
        let mut cur = private_leaf_hash_with_digest(hash, 0x72, &[0u8; FOLDED_LEAF_BYTES], &orig_salt);
        for d in 0..(TOTAL_TREE_LEVELS - 1) {
            cur = hash.digest(&[&[0x52, 2], &right_path_sibs[d], &cur]);
        }
        assert_eq!(cur, folded_tree.levels[TOP_TREE_LEVELS - 1][1], "right_half path mismatch");
        let chk_root = hash.digest(&[&[0x52, 2], &left_half, &cur]);
        assert_eq!(chk_root, folded_tree.root(), "folded_root path mismatch");
    }

    // Search for genuine worst-case query sets across `threads` worker threads.
    #[derive(Clone)]
    struct Hit {
        ctr: u64,
        right_half: [u8; 32],
        folded_root: [u8; 32],
        alpha1: G,
        final_message: Vec<G>,
        queries: [u32; QUERIES],
        odd_c: usize,
        odd_f: usize,
        sort_swaps: usize,
    }
    let hits_mutex = std::sync::Mutex::new(Vec::<Hit>::new());
    let n_threads = threads.max(1);
    let chunk = (max_trials + n_threads as u64 - 1) / n_threads as u64;
    let q1_ref = &q1;
    let c1_bytes_ref = &c1_bytes;
    let sibs_ref = &right_path_sibs;

    std::thread::scope(|s| {
        for tid in 0..n_threads {
            let start = tid as u64 * chunk;
            let end = (start + chunk).min(max_trials);
            let hits_ref = &hits_mutex;
            s.spawn(move || {
                let mut local_hits = Vec::new();
                let mut payload33 = vec![0u8; 32 + c1_bytes_ref.len()];
                payload33[32..].copy_from_slice(c1_bytes_ref);
                let mut final_bytes = vec![0u8; 64 * crate::f5w24_format::G_BYTES];
                let zero_leaf = [0u8; FOLDED_LEAF_BYTES];
                for ctr in start..end {
                    // Genuine 32-byte salt for unopened inactive leaf (2^21 - 1)
                    let mut sh = Sha256::new();
                    sh.update(b"V2-WC-MEASURE-SALT");
                    sh.update(&folded_salt_seed);
                    sh.update(&ctr.to_le_bytes());
                    let salt_t: [u8; 32] = sh.finalize().into();

                    let mut lh = Sha256::new();
                    lh.update(&[0x10u8, 0x72u8]);
                    lh.update(&zero_leaf);
                    lh.update(&salt_t);
                    let mut cur: [u8; 32] = lh.finalize().into();

                    for d in 0..(TOTAL_TREE_LEVELS - 1) {
                        let mut ph = Sha256::new();
                        ph.update(&[0x52u8, 2u8]);
                        ph.update(&sibs_ref[d]);
                        ph.update(&cur);
                        cur = ph.finalize().into();
                    }
                    let right_half_t = cur;
                    let mut rh = Sha256::new();
                    rh.update(&[0x52u8, 2u8]);
                    rh.update(&left_half);
                    rh.update(&right_half_t);
                    let folded_root_t: [u8; 32] = rh.finalize().into();

                    payload33[..32].copy_from_slice(&folded_root_t);
                    let mut tt = TranscriptF5::resume(hash, t_state_before_33);
                    let alpha1 = tt.scalar_g(33, &payload33, false);
                    let final_message = fold_g(q1_ref, alpha1, false);
                    for (idx, v) in final_message.iter().enumerate() {
                        final_bytes[idx * 40..(idx + 1) * 40].copy_from_slice(&v.to_le_bytes());
                    }
                    let Ok(queries) = tt.queries(34, &final_bytes) else {
                        continue;
                    };
                    // Exact worst-case filter at b=21, q=21: 21 distinct 5-bit prefixes covering all 16 4-bit prefixes
                    let mut m5 = 0u32;
                    let mut m4 = 0u16;
                    for &u in &queries {
                        let p5 = u >> (TOTAL_TREE_LEVELS - 5);
                        m5 |= 1u32 << p5;
                        m4 |= 1u16 << (p5 >> 1);
                    }
                    if m5.count_ones() == QUERIES as u32 && m4 == 0xFFFF {
                        let c_idx = distinct_sorted(&queries, false);
                        let f_idx = distinct_sorted(&queries, true);
                        let (used_c, par_c, odd_c) = wc_merkle_stats(&c_idx);
                        let (used_f, par_f, odd_f) = wc_merkle_stats(&f_idx);
                        if used_c == SLOT_NODES[0] && used_f == SLOT_NODES[2] && par_c == 367 && par_f == 327 {
                            let sort_swaps = wc_sort_swaps(&queries);
                            local_hits.push(Hit {
                                ctr,
                                right_half: right_half_t,
                                folded_root: folded_root_t,
                                alpha1,
                                final_message,
                                queries,
                                odd_c,
                                odd_f,
                                sort_swaps,
                            });
                        }
                    }
                }
                if !local_hits.is_empty() {
                    hits_ref.lock().unwrap().extend(local_hits);
                }
            });
        }
    });

    let mut hits = hits_mutex.into_inner().unwrap();
    // Filter hits by full active rank guards!
    let mut valid_hits: Vec<(Hit, [usize; 3])> = Vec::new();
    for h in hits.drain(..) {
        let rt = ranks_joint_g(&w, &weights, [gp[27], gp[28], gp[29]], [alpha0, h.alpha1], &h.queries);
        if hiding_rank_f5(rt) && trace_guard_w24(&w, &h.queries, 3).is_ok() {
            valid_hits.push((h, rt));
        }
    }
    if valid_hits.is_empty() {
        return Err(Error::AttemptsExhausted);
    }
    let total_hits = valid_hits.len();
    valid_hits.sort_by_key(|(h, _)| (2 * h.odd_c + h.odd_f, h.sort_swaps, h.ctr));
    let min_hit = valid_hits.first().unwrap().clone();
    let max_hit = valid_hits.last().unwrap().clone();

    let mut assemble = |h: Hit, ranks: [usize; 3]| -> Result<WorstCaseProofResult, Error> {
        folded_tree.levels[TOP_TREE_LEVELS - 1][1] = h.right_half;
        folded_tree.levels[TOP_TREE_LEVELS][0] = h.folded_root;
        let final_bytes = encode_g_slice(&h.final_message);

        let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);
        prefix.extend_from_slice(MAGIC);
        prefix.push(Variant::S2.tag());
        prefix.extend_from_slice(&[0u8; 7]);
        prefix.extend_from_slice(&sem_bytes);
        prefix.extend_from_slice(&ood_bytes);
        prefix.extend_from_slice(&inactive_bytes);
        prefix.extend_from_slice(&c0_bytes);
        prefix.extend_from_slice(&h.folded_root);
        prefix.extend_from_slice(&c1_bytes);
        prefix.extend_from_slice(&final_bytes);

        for &query in &h.queries {
            let u = FibreIndex::new(query as usize).map_err(|_| Error::Query)?;
            let (c1_leaf, c2_leaf) = open_fibre_f5(u, &base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs);
            prefix.extend_from_slice(&c1_leaf);
            prefix.extend_from_slice(&c2_leaf);
            prefix.extend_from_slice(&salt_at(hash, &c1_salt_seed, u.get()));
            prefix.extend_from_slice(&salt_at(hash, &c2_salt_seed, u.get()));
            let f_idx = u.get() / 4;
            for s in 0..4 {
                let v = eval_q1_at_g(&q1, 4 * f_idx + s);
                prefix.extend_from_slice(&v.to_le_bytes());
            }
            prefix.extend_from_slice(&salt_at(hash, &folded_salt_seed, f_idx));
        }

        let c_indices = distinct_sorted(&h.queries, false);
        let f_indices = distinct_sorted(&h.queries, true);
        let mp_c1 = c1_tree.multiproof_recomputed(hash, &c_indices, fast_sha, |sid| {
            subtree_c1_leaves(hash, fast_sha, &shared256, &base_coeffs, &d_coeffs, &c1_salt_seed, sid)
        }).ok_or(Error::Merkle)?;
        let mp_c2 = c2_tree.multiproof_recomputed(hash, &c_indices, fast_sha, |sid| {
            subtree_c2_leaves(hash, fast_sha, &shared256, &h1_coeffs, &h2_coeffs, &c2_salt_seed, sid)
        }).ok_or(Error::Merkle)?;
        let mp_f = folded_tree.multiproof_recomputed(hash, &f_indices, fast_sha, |sid| {
            subtree_folded_leaves_g(hash, fast_sha, &shared1024, &q1, &folded_salt_seed, sid)
        }).ok_or(Error::Merkle)?;
        for (mp, cap) in [(mp_c1, SLOT_NODES[0]), (mp_c2, SLOT_NODES[1]), (mp_f, SLOT_NODES[2])] {
            let slot_bytes = cap * 32;
            if mp.len() != slot_bytes {
                return Err(Error::Merkle);
            }
            prefix.extend_from_slice(&mp);
        }
        let full = build_certificate_and_hints_f5(public, &prefix, hash)?;
        crate::f5w24_one_tx::verify_unobserved(public, &full, hash)?;
        Ok(WorstCaseProofResult {
            proof: full,
            ranks,
            queries: h.queries,
            used_c: SLOT_NODES[0],
            used_f: SLOT_NODES[2],
            par_c: 367,
            par_f: 327,
            odd_c: h.odd_c,
            odd_f: h.odd_f,
            sort_swaps: h.sort_swaps,
            counter: h.ctr,
        })
    };

    let max_res = assemble(max_hit.0, max_hit.1)?;
    let min_res = assemble(min_hit.0, min_hit.1)?;
    Ok((total_hits, max_res, min_res))
}
'''


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
    s = p.read_text()
    assert "pub fn prove_f5w24_worst_case" not in s, "already patched"
    p.write_text(s + "\n" + HELPER)
    print("v2_worst_harness.py applied cleanly to f5w24_prover.rs")


if __name__ == "__main__":
    main()
