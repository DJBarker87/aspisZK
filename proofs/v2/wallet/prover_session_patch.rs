// ============================================================================
// Split-commitment SharedArrayBuffer multi-worker session API (appended by
// docs/v2-128/wallet/wallet_v2_overlay.py; zero edits to pinned V2-PIN-5 functions).
// ============================================================================

pub const C1_PACKED_BYTES_24: usize = 8 * 4 * 256 * 16; // 131_072
pub const C2_PACKED_BYTES_24: usize = 3 * 4 * 256 * 16; // 49_152
pub const Q1_PACKED_BYTES_24: usize = 3 * 256 * 16; // 12_288
pub const TOP_LEAVES_COUNT_24: usize = TOP_LEAVES; // 8_192
pub const TOP_LEAVES_BYTES_24: usize = TOP_LEAVES * 32; // 262_144
pub const NUM_BLOCKS_24: usize = FIBRE_COUNT / STREAM_BLOCK; // 2_048
pub const SUBTREES_PER_BLOCK_24: usize = STREAM_BLOCK / SUBTREE_LEAVES; // 4

pub struct WorkerScratch24 {
    shared1024: SharedLoPoints,
    dom: BlockDomainF5,
    c1_leaf_bufs: Vec<u8>,
    c2_leaf_bufs: Vec<u8>,
    folded_leaf_bufs: Vec<u8>,
    ch: [Vec<crate::speed_kernels::M31x4>; 4],
    scratch: Vec<crate::speed_kernels::M31x4>,
    block_leaves: Vec<[u8; 32]>,
    sub_buf: Vec<[u8; 32]>,
}

impl WorkerScratch24 {
    pub fn new() -> Result<Self, Error> {
        use crate::speed_kernels::M31x4;
        let n = STREAM_BLOCK;
        let shared1024 = SharedLoPoints::new(n)?;
        let dom = BlockDomainF5::new(n)?;
        Ok(Self {
            shared1024,
            dom,
            c1_leaf_bufs: vec![0u8; n * C1_LEAF_BYTES],
            c2_leaf_bufs: vec![0u8; n * C2_LEAF_BYTES],
            folded_leaf_bufs: vec![0u8; SUBTREE_LEAVES * FOLDED_LEAF_BYTES],
            ch: [
                vec![M31x4::zero(); n],
                vec![M31x4::zero(); n],
                vec![M31x4::zero(); n],
                vec![M31x4::zero(); n],
            ],
            scratch: vec![M31x4::zero(); n],
            block_leaves: vec![[0u8; 32]; n],
            sub_buf: vec![[0u8; 32]; SUBTREE_LEAVES],
        })
    }
}

#[inline]
fn write_m31x4_le(v: crate::speed_kernels::M31x4, out: &mut Vec<u8>) {
    let a = v.to_array();
    for x in a {
        out.extend_from_slice(&x.to_le_bytes());
    }
}

#[inline]
fn read_m31x4_le(bytes: &[u8]) -> crate::speed_kernels::M31x4 {
    crate::speed_kernels::M31x4::from_array([
        u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]),
        u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]),
        u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]),
        u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]),
    ])
}

fn serialize_c1_packed(base_coeffs: &[[M31; 1024]; 27], d_coeffs: &[F; 1024]) -> Vec<u8> {
    let mut out = Vec::with_capacity(C1_PACKED_BYTES_24);
    for g in 0..8usize {
        for s in 0..4usize {
            let arr = pack_c1_channel_coeffs(base_coeffs, d_coeffs, g, s);
            for j in 0..256usize {
                write_m31x4_le(arr[j], &mut out);
            }
        }
    }
    debug_assert_eq!(out.len(), C1_PACKED_BYTES_24);
    out
}

fn deserialize_c1_packed(bytes: &[u8]) -> Result<Box<[[[crate::speed_kernels::M31x4; 256]; 4]; 8]>, Error> {
    if bytes.len() != C1_PACKED_BYTES_24 {
        return Err(Error::Semantic);
    }
    let mut pos = 0usize;
    let packed = Box::new(core::array::from_fn(|_| {
        core::array::from_fn(|_| {
            core::array::from_fn(|_| {
                let v = read_m31x4_le(&bytes[pos..pos + 16]);
                pos += 16;
                v
            })
        })
    }));
    Ok(packed)
}

fn serialize_c2_packed(h1_coeffs: &[F; 1024], h2_coeffs: &[F; 1024]) -> Vec<u8> {
    let mut out = Vec::with_capacity(C2_PACKED_BYTES_24);
    for g in 0..3usize {
        for s in 0..4usize {
            let arr = pack_c2_channel_coeffs(h1_coeffs, h2_coeffs, g, s);
            for j in 0..256usize {
                write_m31x4_le(arr[j], &mut out);
            }
        }
    }
    debug_assert_eq!(out.len(), C2_PACKED_BYTES_24);
    out
}

fn deserialize_c2_packed(bytes: &[u8]) -> Result<Box<[[[crate::speed_kernels::M31x4; 256]; 4]; 3]>, Error> {
    if bytes.len() != C2_PACKED_BYTES_24 {
        return Err(Error::Semantic);
    }
    let mut pos = 0usize;
    let packed = Box::new(core::array::from_fn(|_| {
        core::array::from_fn(|_| {
            core::array::from_fn(|_| {
                let v = read_m31x4_le(&bytes[pos..pos + 16]);
                pos += 16;
                v
            })
        })
    }));
    Ok(packed)
}

fn serialize_q1_packed(q1: &[G]) -> Vec<u8> {
    let q1_packed = pack_q1_g_coeffs(q1);
    let mut out = Vec::with_capacity(Q1_PACKED_BYTES_24);
    for g in 0..3usize {
        for j in 0..256usize {
            write_m31x4_le(q1_packed[g][j], &mut out);
        }
    }
    debug_assert_eq!(out.len(), Q1_PACKED_BYTES_24);
    out
}

fn deserialize_q1_packed(bytes: &[u8]) -> Result<[[crate::speed_kernels::M31x4; 256]; 3], Error> {
    if bytes.len() != Q1_PACKED_BYTES_24 {
        return Err(Error::Semantic);
    }
    let mut pos = 0usize;
    Ok(core::array::from_fn(|_| {
        core::array::from_fn(|_| {
            let v = read_m31x4_le(&bytes[pos..pos + 16]);
            pos += 16;
            v
        })
    }))
}

fn deserialize_top_leaves(bytes: &[u8]) -> Result<Vec<[u8; 32]>, Error> {
    if bytes.len() != TOP_LEAVES_BYTES_24 {
        return Err(Error::Semantic);
    }
    let mut out = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    for (i, chunk) in bytes.chunks_exact(32).enumerate() {
        out[i].copy_from_slice(chunk);
    }
    Ok(out)
}

/// Compute `C1` subtree roots for blocks `start_blk..end_blk` (`STREAM_BLOCK` fibres each).
/// Byte-identical to the corresponding slice of `commit_c1_f5`'s `top_leaves`.
pub fn c1_subtrees_range_24(
    ws: &mut WorkerScratch24,
    c1_packed_bytes: &[u8],
    salt_seed: &[u8; 32],
    start_blk: usize,
    end_blk: usize,
) -> Result<Vec<u8>, Error> {
    if start_blk > end_blk || end_blk > NUM_BLOCKS_24 {
        return Err(Error::Semantic);
    }
    let c1_packed = deserialize_c1_packed(c1_packed_bytes)?;
    let n = ws.shared1024.len;
    let subtrees_per_block = n / SUBTREE_LEAVES;
    let mut out = Vec::with_capacity((end_blk - start_blk) * subtrees_per_block * 32);
    let hash = Host;
    for blk in start_blk..end_blk {
        let start = blk * n;
        encode_c1_block_into(
            hash,
            true,
            &ws.shared1024,
            &mut ws.dom,
            start,
            &c1_packed,
            salt_seed,
            &mut ws.c1_leaf_bufs,
            &mut ws.ch,
            &mut ws.scratch,
            &mut ws.block_leaves,
        );
        for sub in 0..subtrees_per_block {
            let off = sub * SUBTREE_LEAVES;
            ws.sub_buf.copy_from_slice(&ws.block_leaves[off..off + SUBTREE_LEAVES]);
            let root = reduce_subtree_root(hash, &mut ws.sub_buf, true);
            out.extend_from_slice(&root);
        }
    }
    Ok(out)
}

/// Compute `C2` subtree roots for blocks `start_blk..end_blk` (`STREAM_BLOCK` fibres each).
/// Byte-identical to the corresponding slice of `commit_c2_f5`'s `top_leaves`.
pub fn c2_subtrees_range_24(
    ws: &mut WorkerScratch24,
    c2_packed_bytes: &[u8],
    salt_seed: &[u8; 32],
    start_blk: usize,
    end_blk: usize,
) -> Result<Vec<u8>, Error> {
    if start_blk > end_blk || end_blk > NUM_BLOCKS_24 {
        return Err(Error::Semantic);
    }
    let c2_packed = deserialize_c2_packed(c2_packed_bytes)?;
    let n = ws.shared1024.len;
    let subtrees_per_block = n / SUBTREE_LEAVES;
    let mut out = Vec::with_capacity((end_blk - start_blk) * subtrees_per_block * 32);
    let hash = Host;
    for blk in start_blk..end_blk {
        let start = blk * n;
        encode_c2_block_into(
            hash,
            true,
            &ws.shared1024,
            &mut ws.dom,
            start,
            &c2_packed,
            salt_seed,
            &mut ws.c2_leaf_bufs,
            &mut ws.ch,
            &mut ws.scratch,
            &mut ws.block_leaves,
        );
        for sub in 0..subtrees_per_block {
            let off = sub * SUBTREE_LEAVES;
            ws.sub_buf.copy_from_slice(&ws.block_leaves[off..off + SUBTREE_LEAVES]);
            let root = reduce_subtree_root(hash, &mut ws.sub_buf, true);
            out.extend_from_slice(&root);
        }
    }
    Ok(out)
}

/// Compute folded-`G` subtree roots for `start_sid..end_sid` (`0..TOP_LEAVES`).
/// Byte-identical to the corresponding slice of `commit_folded_g`'s `top_leaves`.
pub fn folded_subtrees_range_24(
    ws: &mut WorkerScratch24,
    q1_packed_bytes: &[u8],
    salt_seed: &[u8; 32],
    start_sid: usize,
    end_sid: usize,
) -> Result<Vec<u8>, Error> {
    if start_sid > end_sid || end_sid > TOP_LEAVES {
        return Err(Error::Semantic);
    }
    let q1_packed = deserialize_q1_packed(q1_packed_bytes)?;
    let active_subtrees = (FIBRE_COUNT >> 2u32) >> (SUBTREE_BITS as u32);
    let mut out = Vec::with_capacity((end_sid - start_sid) * 32);
    let hash = Host;
    for sid in start_sid..end_sid {
        let leaf_base = sid << (SUBTREE_BITS as u32);
        if sid < active_subtrees {
            let start = leaf_base * 4;
            ws.dom.fill_block(&ws.shared1024, start);
            ws.dom.eval_256_m31x4(&q1_packed[0], &mut ws.ch[0], &mut ws.scratch);
            ws.dom.eval_256_m31x4(&q1_packed[1], &mut ws.ch[1], &mut ws.scratch);
            ws.dom.eval_256_m31x4(&q1_packed[2], &mut ws.ch[2], &mut ws.scratch);
            for k in 0..SUBTREE_LEAVES {
                let base = k * FOLDED_LEAF_BYTES;
                for s in 0..4usize {
                    let idx = 4 * k + s;
                    let off = base + 40 * s;
                    ws.ch[0][idx].store_le_16(&mut ws.folded_leaf_bufs[off..off + 16]);
                    ws.ch[1][idx].store_le_16(&mut ws.folded_leaf_bufs[off + 16..off + 32]);
                    ws.ch[2][idx].store_le_8(&mut ws.folded_leaf_bufs[off + 32..off + 40]);
                }
            }
            crate::speed_kernels::hash_folded_active_g_batch(
                salt_seed,
                leaf_base,
                &ws.folded_leaf_bufs,
                &mut ws.sub_buf,
            );
        } else {
            crate::speed_kernels::hash_folded_inactive_g_batch(
                salt_seed,
                leaf_base,
                &mut ws.sub_buf,
            );
        }
        let root = reduce_subtree_root(hash, &mut ws.sub_buf, true);
        out.extend_from_slice(&root);
    }
    Ok(out)
}

pub struct ProverSessionC1 {
    public: PairForestTerminalStatement24,
    public_bytes: Vec<u8>,
    c1_salt_seed: [u8; 32],
    c2_salt_seed: [u8; 32],
    folded_salt_seed: [u8; 32],
    noised: Box<Trace24>,
    base_rows: Box<[[M31; 1024]; 27]>,
    base_coeffs: Box<[[M31; 1024]; 27]>,
    d_rows: Box<[F; 1024]>,
    d_coeffs: Box<[F; 1024]>,
    h1_pad_rows: Box<[F; 1024]>,
    h2_pad_rows: Box<[F; 1024]>,
}

pub struct ProverSessionC2 {
    public: PairForestTerminalStatement24,
    c1_salt_seed: [u8; 32],
    c2_salt_seed: [u8; 32],
    folded_salt_seed: [u8; 32],
    c1_tree: PrunedArityTree,
    state: [u8; 32],
    sem_bytes: Vec<u8>,
    wide: [F; 17],
    base_rows: Box<[[M31; 1024]; 27]>,
    base_coeffs: Box<[[M31; 1024]; 27]>,
    d_rows: Box<[F; 1024]>,
    d_coeffs: Box<[F; 1024]>,
    h1_rows: Box<[F; 1024]>,
    h2_rows: Box<[F; 1024]>,
    h1_coeffs: Box<[F; 1024]>,
    h2_coeffs: Box<[F; 1024]>,
}

pub struct ProverSessionFolded {
    public: PairForestTerminalStatement24,
    c1_salt_seed: [u8; 32],
    c2_salt_seed: [u8; 32],
    folded_salt_seed: [u8; 32],
    c1_tree: PrunedArityTree,
    c2_tree: PrunedArityTree,
    base_coeffs: Box<[[M31; 1024]; 27]>,
    h1_coeffs: Box<[F; 1024]>,
    h2_coeffs: Box<[F; 1024]>,
    d_coeffs: Box<[F; 1024]>,
    sem_bytes: Vec<u8>,
    ood_bytes: Vec<u8>,
    inactive_bytes: [u8; 40],
    c0_bytes: Vec<u8>,
    gp: [G; COLS],
    w: PointWeightsF5W24,
    weights: Vec<F>,
    alpha0: G,
    q1: Vec<G>,
    w1: Vec<G>,
    t: TranscriptF5<Host>,
}

impl ProverSessionC1 {
    /// Prepare one prover attempt for `seed`, returning the `C1` packed polynomial
    /// coefficients and `c1_salt_seed` for parallel subtree evaluation.
    pub fn start_attempt(
        public: PairForestTerminalStatement24,
        trace: &Trace24,
        seed: &[u8; 32],
    ) -> Result<(Self, Vec<u8>, [u8; 32]), Error> {
        let hash = Host;
        let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;
        fn fixture_secret<H: Digest32>(hash: H, seed: &[u8], public_bytes: &[u8], dom: &[u8]) -> [u8; 32] {
            hash.digest(&[dom, seed, public_bytes, &[Variant::S2.tag()]])
        }
        let context = StateOnlyHidingContext::pool_v1_pair_forest_v1(
            hash.digest(&[&public_bytes]),
            fixture_secret(hash, seed, &public_bytes, b"UNPROVED:V2:F5W24:fixture-mask-nonce"),
        );
        let ctx_bytes = context.encode();
        let binding = hash.digest(&[
            b"UNPROVED:V2:F5W24:PRIVATE-ATTEMPT",
            &public_bytes,
            &[Variant::S2.tag()],
            &ctx_bytes,
        ]);
        let attempt = StateOnlyAttemptSecrets::deterministic_spend_fixture(
            context.mask_nonce,
            fixture_secret(hash, seed, &public_bytes, b"UNPROVED:V2:F5W24:fixture-field-entropy"),
            fixture_secret(hash, seed, &public_bytes, b"UNPROVED:V2:F5W24:fixture-leaf-seed"),
        );
        let mut nonce_store = InMemoryStateOnlyMaskNonceStore::default();
        let (reserved, _legacy_material) = attempt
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
        apply_hiding_noise_24(&mut noised, hash, &private_trace_seed);
        let masks = ACTIVE_ROW_MASKS_24;
        let d_rows = Box::new(derive_balanced_d(hash, &private_col_seed, &ctx_bytes, &masks)?);
        let h1_pad_rows = Box::new(derive_balanced_h_padding(
            hash,
            b"UNPROVED:V2:F5H:H1-PAD",
            &private_col_seed,
            &ctx_bytes,
            &masks,
        )?);
        let h2_pad_rows = Box::new(derive_balanced_h_padding(
            hash,
            b"UNPROVED:V2:F5H:H2-PAD",
            &private_col_seed,
            &ctx_bytes,
            &masks,
        )?);
        let mut base_rows: Box<[[M31; 1024]; 27]> = vec![[M31::ZERO; 1024]; 27]
            .into_boxed_slice()
            .try_into()
            .unwrap();
        let mut base_coeffs: Box<[[M31; 1024]; 27]> = vec![[M31::ZERO; 1024]; 27]
            .into_boxed_slice()
            .try_into()
            .unwrap();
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
        let c1_packed = serialize_c1_packed(&base_coeffs, &d_coeffs);
        Ok((
            Self {
                public,
                public_bytes,
                c1_salt_seed,
                c2_salt_seed,
                folded_salt_seed,
                noised,
                base_rows,
                base_coeffs,
                d_rows,
                d_coeffs,
                h1_pad_rows,
                h2_pad_rows,
            },
            c1_packed,
            c1_salt_seed,
        ))
    }

    /// Consume `C1` `top_leaves` (`TOP_LEAVES_BYTES_24`), compute copy helpers `H1`/`H2`,
    /// and return `C2` packed polynomial coefficients and `c2_salt_seed`.
    pub fn finish_c1(self, c1_top_leaves_bytes: &[u8]) -> Result<(ProverSessionC2, Vec<u8>, [u8; 32]), Error> {
        let hash = Host;
        let top_leaves = deserialize_top_leaves(c1_top_leaves_bytes)?;
        let c1_tree = PrunedArityTree::from_top_leaves(hash, top_leaves, true)
            .ok_or(Error::Allocation)?;
        let c1_root = c1_tree.root();
        let mut sem_bytes = Vec::with_capacity(crate::f5w24_format::SEMANTIC_BYTES);
        sem_bytes.extend_from_slice(&c1_root);
        let mut state = hash.digest(&[
            r1_wire::DOMAIN,
            DOMAIN_TAG,
            &[0],
            &(self.public_bytes.len() as u32).to_le_bytes(),
            &self.public_bytes,
            &c1_root,
        ]);
        fn absorb_sample<H: Digest32>(hash: H, row: u8, payload: &[u8], st: &mut [u8; 32], buf: &mut Vec<u8>) -> Result<F, Error> {
            let framed = encode_record_f5(row, payload)?;
            let absorbed = hash.digest(&[st, &[0, 0xa0 + row], &framed]);
            let block = hash.digest(&[&absorbed, &[1]]);
            *st = hash.digest(&[&absorbed, &[2]]);
            buf.extend_from_slice(&framed);
            Ok(ordinary_sample_f(&block))
        }
        let mut wide = [F::ZERO; 17];
        wide[13] = absorb_sample(hash, 0, &[], &mut state, &mut sem_bytes)?;
        wide[14] = absorb_sample(hash, 1, &[], &mut state, &mut sem_bytes)?;
        wide[15] = absorb_sample(hash, 2, &[], &mut state, &mut sem_bytes)?;
        wide[16] = absorb_sample(hash, 3, &[], &mut state, &mut sem_bytes)?;
        let variant24 = match self.public.payment {
            PaymentPublic24::PrivateTransfer(_) => Variant24::PrivateTransfer,
            PaymentPublic24::Withdrawal(_) => Variant24::Withdrawal,
        };
        let h1_rows = {
            let h1_active = build_copy_helper_f5w24(
                &self.noised.state,
                self.public.transition.live_snapshot.next_pair_index,
                variant24,
                wide[13],
                wide[14],
            );
            add_padding(&h1_active, &self.h1_pad_rows)
        };
        let h2_rows = {
            let h2_active = build_copy_helper_f5w24(
                &self.noised.state,
                self.public.transition.live_snapshot.next_pair_index,
                variant24,
                wide[15],
                wide[16],
            );
            add_padding(&h2_active, &self.h2_pad_rows)
        };
        let h1_coeffs = Box::new(Variant::S2.coefficients(&h1_rows));
        let h2_coeffs = Box::new(Variant::S2.coefficients(&h2_rows));
        let c2_packed = serialize_c2_packed(&h1_coeffs, &h2_coeffs);
        let c2_salt = self.c2_salt_seed;
        Ok((
            ProverSessionC2 {
                public: self.public,
                c1_salt_seed: self.c1_salt_seed,
                c2_salt_seed: self.c2_salt_seed,
                folded_salt_seed: self.folded_salt_seed,
                c1_tree,
                state,
                sem_bytes,
                wide,
                base_rows: self.base_rows,
                base_coeffs: self.base_coeffs,
                d_rows: self.d_rows,
                d_coeffs: self.d_coeffs,
                h1_rows,
                h2_rows,
                h1_coeffs,
                h2_coeffs,
            },
            c2_packed,
            c2_salt,
        ))
    }
}

impl ProverSessionC2 {
    /// Consume `C2` `top_leaves`, execute sumcheck + OOD sampling + fold0, and return
    /// `q1` packed polynomial coefficients and `folded_salt_seed`.
    pub fn finish_c2(mut self, c2_top_leaves_bytes: &[u8]) -> Result<(ProverSessionFolded, Vec<u8>, [u8; 32]), Error> {
        let hash = Host;
        let top_leaves = deserialize_top_leaves(c2_top_leaves_bytes)?;
        let c2_tree = PrunedArityTree::from_top_leaves(hash, top_leaves, true)
            .ok_or(Error::Allocation)?;
        let c2_root = c2_tree.root();
        fn absorb_sample<H: Digest32>(hash: H, row: u8, payload: &[u8], st: &mut [u8; 32], buf: &mut Vec<u8>) -> Result<F, Error> {
            let framed = encode_record_f5(row, payload)?;
            let absorbed = hash.digest(&[st, &[0, 0xa0 + row], &framed]);
            let block = hash.digest(&[&absorbed, &[1]]);
            *st = hash.digest(&[&absorbed, &[2]]);
            buf.extend_from_slice(&framed);
            Ok(ordinary_sample_f(&block))
        }
        self.wide[12] = absorb_sample(hash, 4, &c2_root, &mut self.state, &mut self.sem_bytes)?;
        let mut row = 5;
        while row < 16 {
            self.wide[(row - 5) as usize] = absorb_sample(hash, row, &[], &mut self.state, &mut self.sem_bytes)?;
            row += 1;
        }
        let mask_sum = cube_sum_f(&self.d_coeffs);
        self.wide[11] = absorb_sample(hash, 16, &mask_sum.to_le_bytes(), &mut self.state, &mut self.sem_bytes)?;
        let columns_ref = ColumnsRef {
            base: self.base_rows,
            h1: self.h1_rows,
            h2: self.h2_rows,
            d: self.d_rows,
        };
        let (alpha, final_val) = prove_sumcheck_f5(
            hash,
            &mut self.state,
            &mut self.sem_bytes,
            mask_sum,
            &columns_ref,
            &self.public,
            &self.wide,
            &self.d_coeffs,
        )?;
        let claims = point_claims_f5(&columns_ref, &alpha);
        drop(columns_ref);
        let term_check = terminal_f5w24(&self.public, &claims, &alpha, &self.wide)
            .map_err(|_| Error::Semantic)?;
        if final_val != mask_at(&self.d_coeffs, &alpha).add(self.wide[11].mul(term_check)) {
            return Err(Error::Semantic);
        }
        let payload25 = claim_payload(&self.base_coeffs, &self.h1_coeffs, &self.h2_coeffs, &self.d_coeffs, &alpha, &claims);
        let rec27 = encode_record_f5(27, &payload25)?;
        let ([z0, z1, z2], state3) = match sample_ood_f_simul(self.state, &rec27, hash) {
            Some(x) => x,
            None => return Err(Error::Rejected),
        };
        self.sem_bytes.extend_from_slice(&rec27);
        debug_assert_eq!(self.sem_bytes.len(), crate::f5w24_format::SEMANTIC_BYTES);

        let ep0 = eval_at_ood(&self.base_coeffs, &self.h1_coeffs, &self.h2_coeffs, &self.d_coeffs, z0);
        let ep1 = eval_at_ood(&self.base_coeffs, &self.h1_coeffs, &self.h2_coeffs, &self.d_coeffs, z1);
        let y2 = eval_at_ood(&self.base_coeffs, &self.h1_coeffs, &self.h2_coeffs, &self.d_coeffs, z2);
        let mut ood_bytes = Vec::with_capacity(crate::f5w24_format::OOD_ENDPOINTS_BYTES);
        ood_bytes.extend_from_slice(&encode_f_slice(&ep0));
        ood_bytes.extend_from_slice(&encode_f_slice(&ep1));
        ood_bytes.extend_from_slice(&encode_f_slice(&y2));

        let mut t = TranscriptF5::new(hash, state3, Variant::S2);
        let gp = t.sample_affine_g(30, &ood_bytes);
        let q = combine(&self.base_coeffs, &self.h1_coeffs, &self.h2_coeffs, &self.d_coeffs, &gp);
        let w = PointWeightsF5W24::new(alpha, &[z0, z1, z2])?;
        let inactive = inactive_sum_g(&w, &q);
        debug_assert_eq!(inactive, G::ZERO);
        let inactive_bytes = inactive.to_le_bytes();
        let kappa = t.scalar_f(31, &inactive_bytes, false);
        let weights = w.materialize(kappa);
        let c0 = round_poly_gf(&q, &weights);
        let c0_bytes = encode_g_slice(&[c0[0], c0[1], c0[2], c0[3], c0[5], c0[6]]);
        let alpha0 = t.scalar_g(32, &c0_bytes, false);
        let q1 = fold_g(&q, alpha0, false);
        let w1 = fold_f_to_g_dual(&weights, alpha0);
        let q1_packed = serialize_q1_packed(&q1);
        let folded_salt = self.folded_salt_seed;
        Ok((
            ProverSessionFolded {
                public: self.public,
                c1_salt_seed: self.c1_salt_seed,
                c2_salt_seed: self.c2_salt_seed,
                folded_salt_seed: self.folded_salt_seed,
                c1_tree: self.c1_tree,
                c2_tree,
                base_coeffs: self.base_coeffs,
                h1_coeffs: self.h1_coeffs,
                h2_coeffs: self.h2_coeffs,
                d_coeffs: self.d_coeffs,
                sem_bytes: self.sem_bytes,
                ood_bytes,
                inactive_bytes,
                c0_bytes,
                gp,
                w,
                weights,
                alpha0,
                q1,
                w1,
                t,
            },
            q1_packed,
            folded_salt,
        ))
    }
}

impl ProverSessionFolded {
    /// Consume folded `top_leaves`, execute rank guards, and assemble the 65,372-byte proof.
    pub fn finish_folded(mut self, folded_top_leaves_bytes: &[u8]) -> Result<(Vec<u8>, [usize; 4]), Error> {
        let hash = Host;
        let shared1024 = SharedLoPoints::new(STREAM_BLOCK)?;
        let shared256 = SharedLoPoints::new(SUBTREE_LEAVES)?;
        let top_leaves = deserialize_top_leaves(folded_top_leaves_bytes)?;
        let folded_tree = PrunedArityTree::from_top_leaves(hash, top_leaves, true)
            .ok_or(Error::Allocation)?;
        let folded_root = folded_tree.root();
        let c1 = round_poly_gg(&self.q1, &self.w1);
        drop(self.w1);
        let c1_bytes = encode_g_slice(&[c1[0], c1[1], c1[2], c1[3], c1[5], c1[6]]);
        let mut payload33 = Vec::with_capacity(32 + c1_bytes.len());
        payload33.extend_from_slice(&folded_root);
        payload33.extend_from_slice(&c1_bytes);
        let alpha1 = self.t.scalar_g(33, &payload33, false);

        let final_message = fold_g(&self.q1, alpha1, false);
        let final_bytes = encode_g_slice(&final_message);
        let queries = self.t.queries(34, &final_bytes)?;
        let _rho = self.t.scalar_f(35, &[], false);

        let ranks = ranks_joint_g(&self.w, &self.weights, [self.gp[27], self.gp[28], self.gp[29]], [self.alpha0, alpha1], &queries);
        if !hiding_rank_f5(ranks, self.gp[27], self.gp[28]) {
            return Err(Error::Rejected);
        }
        let _base_trace_ranks = trace_guard_w24(&self.w, &queries, 3)?;

        let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);
        prefix.extend_from_slice(MAGIC);
        prefix.push(Variant::S2.tag());
        prefix.extend_from_slice(&[0u8; 7]);
        prefix.extend_from_slice(&self.sem_bytes);
        prefix.extend_from_slice(&self.ood_bytes);
        prefix.extend_from_slice(&self.inactive_bytes);
        prefix.extend_from_slice(&self.c0_bytes);
        prefix.extend_from_slice(&folded_root);
        prefix.extend_from_slice(&c1_bytes);
        prefix.extend_from_slice(&final_bytes);

        append_openings(
            hash,
            &mut prefix,
            &queries,
            &self.base_coeffs,
            &self.h1_coeffs,
            &self.h2_coeffs,
            &self.d_coeffs,
            &self.q1,
            &self.c1_salt_seed,
            &self.c2_salt_seed,
            &self.folded_salt_seed,
        )?;
        append_paths(
            &self.public,
            hash,
            true,
            &shared1024,
            &shared256,
            self.c1_salt_seed,
            self.c2_salt_seed,
            self.folded_salt_seed,
            self.c1_tree,
            self.base_coeffs,
            self.d_coeffs,
            self.c2_tree,
            self.h1_coeffs,
            self.h2_coeffs,
            folded_tree,
            self.q1,
            queries,
            ranks,
            prefix,
        )
    }
}

/// Deterministic single-threaded attempt wrapper for equivalence testing against `ProverSession*`.
pub fn prove_f5w24_attempt_seeded_test(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    seed: &[u8; 32],
) -> Result<(Vec<u8>, [usize; 4]), Error> {
    let shared1024 = SharedLoPoints::new(STREAM_BLOCK)?;
    let shared256 = SharedLoPoints::new(SUBTREE_LEAVES)?;
    prove_f5w24_attempt(public, trace, &shared1024, &shared256, Host, seed)
}
