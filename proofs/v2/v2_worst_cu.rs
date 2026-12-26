//! Worst-case CU measurement harness for Aspis V2 (N = 2^21, q = 21).
//!
//! Uses `prove_f5w24_worst_case` (measurement-only harness, zero protocol or
//! verifier changes) to produce genuine 65,372-byte proofs attaining the exact
//! worst-case binary multiproof capacity `[347, 347, 307]` siblings and `1,061`
//! parent SHA-256 calls (`367 + 367 + 327`), and measures signed LiteSVM CU
//! (sigverify ON) across the heaviest payment and pool settlement paths:
//!   - SPL-withdrawal-fee37 (5 leaves, normal marker)
//!   - SPL-withdrawal-fee37 (5 leaves, prefunded marker)
//!   - SPL-withdrawal-fee37 (0 leaves, genesis root page, prefunded marker)
//!   - SPL-withdrawal-fee37 (127 leaves, rollover boundary, normal marker)
//!   - SPL-withdrawal-fee37 (127 leaves, rollover boundary, prefunded marker)
//!
//! Usage: v2_worst_cu <aspis_pool.so> <verifier.so> <spl_noop.so> <out.json> [max_trials]

use anyhow::{anyhow, ensure, Result};
use aspis_core::digest::LegacyHashFn;
use aspis_core::field::{M31, P};
use aspis_core::Digest32;
use aspis_pool::pair_forest_w24::pool_v1_pair_forest_nullifier_marker_24_address;
use aspis_pool::*;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::{QUERIES, SLOT_NODES, TREE_ARITY, TREE_LEVELS};
use aspis_r1_cost_probe::f5w24_verify::PreparedF5W24;
use aspis_r1_cost_probe::{f5w24_one_tx, f5w24_prover, transport::Variant};
use aspis_statement::pool_v1::f5w24_trace::{build_withdrawal_trace_24, Trace24};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, IncrementalMerkleTree24, OutputNoteWitness24,
    PairForestCheckpoint24, PairForestLaneState24, PairForestTerminalRequest24,
    PairForestTerminalStatement24, PairInputNoteWitness24, PairLeafWitness24, PairLiveSnapshot24,
    WithdrawalPublic24, ROOT_PAGE_24_ACCOUNT_BYTES, ROOT_PAGE_24_CAPACITY_LOG2,
    ROOT_PAGE_24_DIGEST_VER, ROOT_PAGE_24_HEADER_BYTES, ROOT_PAGE_24_MAGIC, ROOT_PAGE_24_VERSION,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    derive_nullifier_24, derive_owner_key_24, encode_digest24_canonical, merkle_node_compress_24,
    note_commitment_24, pair_forest_global_root_24, Digest24, PAIR_EMPTY_ROOTS_24,
};
use litesvm::LiteSVM;
use sha2::{Digest as _, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_message::{v1, VersionedMessage};
use solana_program::pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::cell::Cell;
use std::fs;
use std::path::Path;

const POOL: Pubkey = Pubkey::new_from_array([0x41; 32]);
const MINT: Pubkey = Pubkey::new_from_array([0x42; 32]);
const REGISTRY: Pubkey = Pubkey::new_from_array([0x44; 32]);
const VERIFIER: Pubkey = Pubkey::new_from_array([0x46; 32]);
const VCHECK: Pubkey = Pubkey::new_from_array([0x47; 32]);
const PROOF_KEY: Pubkey = Pubkey::new_from_array([0x48; 32]);
const PAYOUT: Pubkey = Pubkey::new_from_array([9; 32]);
const DEST: Pubkey = Pubkey::new_from_array([6; 32]);
const DOMAIN: [u8; 32] = [0x55; 32];
const PROFILE: [u8; 32] = [
    0x7e, 0xb0, 0xf1, 0x0d, 0x80, 0xaf, 0xab, 0x5b, 0xac, 0x95, 0x68, 0x00, 0xb9, 0x38, 0x83, 0x10,
    0xd1, 0x38, 0xce, 0x5e, 0xc0, 0x2c, 0x0d, 0xf8, 0xe2, 0x08, 0xee, 0xb7, 0x5e, 0xc5, 0x86, 0x6e,
];
const RELEASE: [u8; 32] = [
    0xab, 0xec, 0x85, 0x1c, 0xce, 0x3f, 0xc5, 0xe1, 0x57, 0x4e, 0xda, 0xf2, 0xe7, 0x24, 0x82, 0x13,
    0xcc, 0x45, 0x3d, 0x30, 0x59, 0x20, 0x17, 0x23, 0x4e, 0x7d, 0x5c, 0xcb, 0x4e, 0x87, 0xf2, 0x19,
];
const STRICT_LIMIT: u32 = 1_299_999;
const DIAG_LIMIT: u32 = 1_400_000;

fn addr(p: Pubkey) -> Address {
    Address::new_from_array(p.to_bytes())
}

fn sha_hex(b: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(b).into();
    let mut s = String::with_capacity(64);
    for x in d {
        s.push_str(&format!("{x:02x}"));
    }
    s
}

fn sha_slices(slices: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for s in slices {
        h.update(s);
    }
    h.finalize().into()
}

fn signer() -> &'static solana_keypair::Keypair {
    static KEY: std::sync::OnceLock<solana_keypair::Keypair> = std::sync::OnceLock::new();
    KEY.get_or_init(|| {
        let path = std::env::var_os("SIM_SIGNER").expect("SIM_SIGNER env var required");
        solana_keypair::read_keypair_file(path).expect("read SIM_SIGNER keypair")
    })
}

fn sim_payer() -> Pubkey {
    Pubkey::new_from_array(signer().pubkey().to_bytes())
}

struct Rng(u64);
impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn m31(&mut self) -> M31 {
        M31(((self.u64() >> 33) as u32) % P)
    }
    fn digest24(&mut self) -> Digest24 {
        let mut d: Digest24 = core::array::from_fn(|_| self.m31());
        if d[9] == M31::ZERO {
            d[9] = M31::ONE;
        }
        d
    }
}

#[derive(Clone, Copy)]
struct CountingDigest<'a> {
    calls: &'a Cell<usize>,
    parents: &'a Cell<usize>,
    leaves: &'a Cell<usize>,
}

impl<'a> Digest32 for CountingDigest<'a> {
    fn digest(&self, inputs: &[&[u8]]) -> [u8; 32] {
        let mut out = [0u8; 32];
        self.digest_into(inputs, &mut out);
        out
    }
    fn digest_into(&self, inputs: &[&[u8]], out: &mut [u8; 32]) {
        self.calls.set(self.calls.get() + 1);
        if let Some(first) = inputs.first() {
            if (first.len() == 2 || first.len() == 34)
                && first[0] == 0x52
                && first[1] == TREE_ARITY as u8
            {
                self.parents.set(self.parents.get() + 1);
            } else if first.len() == 2 && first[0] == 0x10 {
                self.leaves.set(self.leaves.get() + 1);
            }
        }
        let mut h = Sha256::new();
        for s in inputs {
            h.update(s);
        }
        out.copy_from_slice(&h.finalize());
    }
}

fn merkle_stats(indices: &[u32]) -> (usize, usize, usize) {
    let mut row = indices.to_vec();
    let mut sibs = 0usize;
    let mut parents = 0usize;
    let mut odd = 0usize;
    for _ in 0..TREE_LEVELS {
        let mut next = Vec::with_capacity(row.len());
        let mut i = 0;
        while i < row.len() {
            let cur = row[i];
            let p = cur >> 1;
            if i + 1 < row.len() && (row[i + 1] >> 1) == p {
                i += 2;
            } else {
                sibs += 1;
                if (cur & 1) == 1 {
                    odd += 1;
                }
                i += 1;
            }
            parents += 1;
            next.push(p);
        }
        row = next;
    }
    (sibs, parents, odd)
}

fn sort_swaps(queries: &[u32; QUERIES]) -> usize {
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

fn make_carrier_payload() -> (Vec<u8>, [u8; 32]) {
    let mut data = vec![0x33u8; 400];
    data[..4].copy_from_slice(&POOL_V1_DELIVERY_CARRIER_MAGIC);
    data[4] = POOL_V2_DELIVERY_CARRIER_VERSION;
    data[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] = 2;
    data[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] = 1;
    let digest = sha_slices(&[
        POOL_V1_DELIVERY_DIGEST_DOMAIN,
        &data[POOL_V2_DELIVERY_RANGE_START..],
    ]);
    (data, digest)
}

fn token_account_data(mint: Pubkey, authority: Pubkey, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(authority.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

fn build_root_page_bytes(
    lane_key: Pubkey,
    page_number: u64,
    first_sequence: u64,
    roots: &[Digest24],
) -> Vec<u8> {
    let mut page_data = vec![0u8; ROOT_PAGE_24_ACCOUNT_BYTES];
    page_data[..4].copy_from_slice(&ROOT_PAGE_24_MAGIC);
    page_data[4] = ROOT_PAGE_24_VERSION;
    page_data[5] = ROOT_PAGE_24_CAPACITY_LOG2;
    page_data[6] = ROOT_PAGE_24_DIGEST_VER;
    page_data[8..40].copy_from_slice(lane_key.as_ref());
    page_data[40..48].copy_from_slice(&page_number.to_le_bytes());
    page_data[48..56].copy_from_slice(&first_sequence.to_le_bytes());
    page_data[56..58].copy_from_slice(&(roots.len() as u16).to_le_bytes());
    for (slot, root) in roots.iter().enumerate() {
        let start = ROOT_PAGE_24_HEADER_BYTES + slot * 40;
        page_data[start..start + 40].copy_from_slice(&encode_digest24_canonical(root));
    }
    page_data
}

struct CaseSetup {
    master_key: Pubkey,
    master_bump: u8,
    ckpt_key: Pubkey,
    ckpt_bump: u8,
    output_lane: u8,
    lane_key: Pubkey,
    lane_bump: u8,
    page0_key: Pubkey,
    page0_bump: u8,
    page1_key: Pubkey,
    page1_bump: u8,
    marker_key: Pubkey,
    marker_bump: u8,
    vault_key: Pubkey,
    vault_bump: u8,
    auth_key: Pubkey,
    vault_auth_bump: u8,
    reg_v2_key: Pubkey,
    reg_v2_bump: u8,
    ent_v2_key: Pubkey,
    ent_v2_bump: u8,
    reg_pd: Pubkey,
    reg_pd_bump: u8,
    ver_pd: Pubkey,
    ver_pd_bump: u8,
    global_root: Digest24,
    live_tree: IncrementalMerkleTree24,
    page0_data: Vec<u8>,
    trace: Trace24,
    stmt: PairForestTerminalStatement24,
    carrier_data: Vec<u8>,
    req: PairForestTerminalRequest24,
}

impl CaseSetup {
    fn new(initial_leaves: usize, seed: u64) -> Result<Self> {
        let mut rng = Rng(seed);
        let asset_id = M31(77);
        let (master_key, master_bump) = pool_v1_pair_forest_master_address(&POOL, &MINT);
        let (carrier_data, delivery_digest) = make_carrier_payload();

        let nk = rng.digest24();
        let owner = derive_owner_key_24(&nk);
        let in_salt = rng.digest24();
        let in_val = 1_000u32;
        let in_cm = note_commitment_24(&owner, in_val, asset_id, &in_salt);
        let pair_leaf = PairLeafWitness24::single_output(in_cm).map_err(|_| anyhow!("leaf"))?;
        let (in_tree, _) = IncrementalMerkleTree24::empty()
            .append_one(pair_leaf.leaf_digest())
            .map_err(|_| anyhow!("app"))?;
        let input_lane = 3u8;
        let mut lane_roots = [PAIR_EMPTY_ROOTS_24[20]; 8];
        lane_roots[usize::from(input_lane)] = in_tree.root;
        let global_root = pair_forest_global_root_24(&lane_roots);
        let h01 = merkle_node_compress_24(&lane_roots[0], &lane_roots[1]);
        let h45 = merkle_node_compress_24(&lane_roots[4], &lane_roots[5]);
        let h67 = merkle_node_compress_24(&lane_roots[6], &lane_roots[7]);
        let super_sibs = [lane_roots[2], h01, merkle_node_compress_24(&h45, &h67)];
        let mem_sibs: [Digest24; 20] = core::array::from_fn(|l| PAIR_EMPTY_ROOTS_24[l]);
        let input_w = PairInputNoteWitness24 {
            nullifier_key: nk,
            value: in_val,
            salt: in_salt,
            pair_leaf,
            selected_second: false,
            membership_siblings: mem_sibs,
            membership_index: 0,
            input_lane,
            super_root_siblings: super_sibs,
        };
        let nullifier = derive_nullifier_24(&nk, &in_salt);
        let output_lane = pair_forest_output_lane_24(&nullifier).map_err(|_| anyhow!("lane"))?;
        let (lane_key, lane_bump) =
            pool_v1_pair_forest_lane_address(&POOL, &master_key, output_lane)
                .map_err(|e| anyhow!("{e:?}"))?;
        let (ckpt_key, ckpt_bump) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 1);
        let (page0_key, page0_bump) = pool_v1_root_page_address(&POOL, &lane_key, 0);
        let (page1_key, page1_bump) = pool_v1_root_page_address(&POOL, &lane_key, 1);
        let nf_bytes = encode_digest24_canonical(&nullifier);
        let (marker_key, marker_bump) =
            pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes);
        let (vault_key, vault_bump) = pool_v1_vault_token_account_address(&POOL, &master_key);
        let (auth_key, vault_auth_bump) = pool_v1_vault_authority_address(&POOL, &master_key);

        let mut live_tree = IncrementalMerkleTree24::empty();
        let mut retained = vec![live_tree.root];
        for _ in 0..initial_leaves {
            let d = rng.digest24();
            live_tree = live_tree.append_one(d).map_err(|_| anyhow!("live"))?.0;
            retained.push(live_tree.root);
        }
        let page0_data = if initial_leaves == 0 {
            vec![0u8; ROOT_PAGE_24_ACCOUNT_BYTES]
        } else {
            build_root_page_bytes(lane_key, 0, 0, &retained)
        };

        let snapshot = PairLiveSnapshot24 {
            pool: master_key.to_bytes(),
            deployment_domain: DOMAIN,
            sequence: live_tree.next_leaf_index,
            next_pair_index: live_tree.next_leaf_index,
            current_root: live_tree.root,
            frontier: live_tree.frontier,
        };
        let wd_amount = 250u32;
        let fee = 37u32;
        let chg_w = OutputNoteWitness24 {
            owner_key: rng.digest24(),
            value: in_val - wd_amount - fee,
            salt: rng.digest24(),
        };
        let pub_w = WithdrawalPublic24 {
            pool: master_key.to_bytes(),
            deployment_domain: DOMAIN,
            anchor_sequence: 1,
            anchor_root: global_root,
            nullifier,
            asset_id,
            amount: wd_amount,
            destination_token_account: DEST.to_bytes(),
            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &chg_w.salt),
            fee_amount: fee,
            fee_payout_token_account: PAYOUT.to_bytes(),
            delivery_digest,
        };
        let (trace, stmt) = build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, output_lane, 1)
            .map_err(|_| anyhow!("wtrace"))?;

        let loader = solana_program::bpf_loader_upgradeable::id();
        let (reg_v2_key, reg_v2_bump) =
            aspis_pool::registry::pool_v1_verifier_registry_v2_address(&REGISTRY, &master_key);
        let (ent_v2_key, ent_v2_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(
            &REGISTRY, &master_key, &PROFILE, &RELEASE,
        );
        let (reg_pd, reg_pd_bump) = Pubkey::find_program_address(&[REGISTRY.as_ref()], &loader);
        let (ver_pd, ver_pd_bump) = Pubkey::find_program_address(&[VERIFIER.as_ref()], &loader);

        let req = PairForestTerminalRequest24 {
            verifier_profile: PROFILE,
            verifier_release: RELEASE,
            pool: POOL.to_bytes(),
            output_lane,
            checkpoint_sequence: 1,
            payment: stmt.payment,
        };

        Ok(Self {
            master_key, master_bump, ckpt_key, ckpt_bump, output_lane,
            lane_key, lane_bump, page0_key, page0_bump, page1_key, page1_bump,
            marker_key, marker_bump, vault_key, vault_bump, auth_key, vault_auth_bump,
            reg_v2_key, reg_v2_bump, ent_v2_key, ent_v2_bump, reg_pd, reg_pd_bump,
            ver_pd, ver_pd_bump, global_root, live_tree, page0_data, trace, stmt,
            carrier_data, req,
        })
    }

    fn run_litesvm(
        &self,
        pool_elf: &[u8],
        verifier_elf: &[u8],
        noop_elf: &[u8],
        proof: &[u8],
        adapter_only: bool,
        rollover: bool,
        prefund_marker: bool,
        limit: u32,
    ) -> Result<u64, String> {
        let mut s = LiteSVM::new().with_sigverify(true);
        let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
        cb.compute_unit_limit = limit as u64;
        cb.heap_size = 256 * 1024;
        s = s.with_compute_budget(cb);
        s.warp_to_slot(150);
        s.add_program(addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)), noop_elf)
            .map_err(|e| format!("{e:?}"))?;
        s.add_program(addr(POOL), pool_elf).map_err(|e| format!("{e:?}"))?;
        s.add_program(addr(VERIFIER), verifier_elf).map_err(|e| format!("{e:?}"))?;

        let put = |s: &mut LiteSVM, k: Pubkey, owner: Pubkey, data: Vec<u8>| -> Result<(), String> {
            s.set_account(addr(k), Account {
                lamports: 100_000_000_000,
                data,
                owner: addr(owner),
                executable: false,
                rent_epoch: 0,
            }).map_err(|e| format!("{e:?}"))
        };

        let master = PoolV1PairForestMasterV1 {
            bump: self.master_bump,
            initialized_lane_mask: 0xFF,
            has_checkpoint: true,
            next_checkpoint_sequence: 2,
            identity: PoolIdentityV1 {
                pool: self.master_key.to_bytes(),
                asset_mint: MINT.to_bytes(),
                token_program: LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes(),
                deployment_domain: DOMAIN,
                asset_id: M31(77),
            },
            verifier_policy: VerifierPolicyV1 {
                registry_program: REGISTRY.to_bytes(),
                registry_authority: [0; 32],
                policy_binding: [7; 32],
                flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
                    | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
            },
            last_checkpoint_lane_sequences: [1; 8],
        };
        let ckpt = PairForestCheckpoint24 {
            master: self.master_key.to_bytes(),
            deployment_domain: DOMAIN,
            sequence: 1,
            global_root: self.global_root,
            lane_sequences: [1; 8],
            bump: self.ckpt_bump,
        };
        let lane = PairForestLaneState24 {
            master: self.master_key.to_bytes(),
            lane_id: self.output_lane,
            bump: self.lane_bump,
            tree: self.live_tree,
        };
        let loader = solana_program::bpf_loader_upgradeable::id();
        let reg = VerifierRegistryV2 {
            bump: self.reg_v2_bump,
            programdata_bump: self.reg_pd_bump,
            flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
            pool: self.master_key.to_bytes(),
            authority: [0; 32],
            policy_binding: [7; 32],
            generation: 1,
            minimum_activation_delay_slots: 1,
            registry_program: REGISTRY.to_bytes(),
            loader_program: loader.to_bytes(),
            programdata_address: self.reg_pd.to_bytes(),
            executable_hash: [0xa5; 32],
        };
        let ent = VerifierRegistryEntryV2 {
            bump: self.ent_v2_bump,
            programdata_bump: self.ver_pd_bump,
            status: VerifierEntryStatusV1::Active,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
            pool: self.master_key.to_bytes(),
            verifier_program: VERIFIER.to_bytes(),
            profile_binding: PROFILE,
            release_binding: RELEASE,
            loader_program: loader.to_bytes(),
            programdata_address: self.ver_pd.to_bytes(),
            executable_hash: [0x5a; 32],
            expected_upgrade_authority: [0; 32],
            activation_slot: 0,
            retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
            policy_binding: [7; 32],
        };

        let mut proof_acct_data = Vec::with_capacity(848 + proof.len());
        proof_acct_data.extend_from_slice(&self.stmt.transition.candidate_afterstate.encode());
        proof_acct_data.extend_from_slice(proof);

        put(&mut s, sim_payer(), Pubkey::default(), vec![])?;
        put(&mut s, self.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&master).unwrap().to_vec())?;
        put(&mut s, self.ckpt_key, POOL, ckpt.encode().to_vec())?;
        put(&mut s, self.lane_key, POOL, lane.encode().to_vec())?;
        put(&mut s, self.page0_key, POOL, self.page0_data.clone())?;
        put(&mut s, self.page1_key, POOL, vec![0u8; ROOT_PAGE_24_ACCOUNT_BYTES])?;
        put(&mut s, self.reg_v2_key, REGISTRY, encode_verifier_registry_v2(&reg).unwrap().to_vec())?;
        put(&mut s, self.ent_v2_key, REGISTRY, encode_verifier_registry_entry_v2(&ent).unwrap().to_vec())?;
        put(&mut s, PROOF_KEY, Pubkey::default(), proof_acct_data)?;
        put(&mut s, VCHECK, VERIFIER, vec![0u8; 1768])?;

        let mut mint_data = vec![0u8; 82];
        mint_data[36..44].copy_from_slice(&10_000_000u64.to_le_bytes());
        mint_data[44] = 6;
        mint_data[45] = 1;
        put(&mut s, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, mint_data)?;
        put(&mut s, self.vault_key, LEGACY_SPL_TOKEN_PROGRAM_ID, token_account_data(MINT, self.auth_key, 1_000_000))?;
        put(&mut s, PAYOUT, LEGACY_SPL_TOKEN_PROGRAM_ID, token_account_data(MINT, sim_payer(), 17_000))?;
        put(&mut s, DEST, LEGACY_SPL_TOKEN_PROGRAM_ID, token_account_data(MINT, sim_payer(), 23_000))?;
        put(&mut s, self.auth_key, Pubkey::default(), vec![])?;
        if prefund_marker {
            s.set_account(addr(self.marker_key), Account {
                lamports: 5_000,
                data: vec![],
                owner: addr(Pubkey::default()),
                executable: false,
                rent_epoch: 0,
            }).map_err(|e| format!("{e:?}"))?;
        }

        let meta = |k: Pubkey, w: bool| {
            if w { AccountMeta::new(addr(k), false) } else { AccountMeta::new_readonly(addr(k), false) }
        };
        let ixs = if adapter_only {
            vec![Instruction {
                program_id: addr(VERIFIER),
                accounts: vec![
                    meta(PROOF_KEY, false),
                    meta(self.master_key, false),
                    meta(self.ckpt_key, false),
                    meta(self.lane_key, false),
                    meta(self.reg_v2_key, false),
                    meta(self.ent_v2_key, false),
                    meta(VCHECK, false),
                ],
                data: self.req.encode().unwrap().to_vec(),
            }]
        } else {
            let mut accounts = vec![
                meta(self.master_key, false),
                meta(self.ckpt_key, false),
                meta(self.lane_key, true),
                meta(self.page0_key, !rollover),
            ];
            if rollover {
                accounts.push(meta(self.page1_key, true));
            }
            accounts.extend([
                meta(self.marker_key, true),
                AccountMeta::new(addr(sim_payer()), true),
                meta(Pubkey::default(), false),
                meta(self.reg_v2_key, false),
                meta(self.ent_v2_key, false),
                meta(VERIFIER, false),
                meta(PROOF_KEY, false),
                meta(MINT, false),
                meta(self.vault_key, true),
                meta(DEST, true),
                meta(self.auth_key, false),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false),
                meta(PAYOUT, true),
                meta(VCHECK, false),
                meta(solana_program::sysvar::instructions::ID, false),
            ]);
            let mut ix_data = self.req.encode().unwrap().to_vec();
            let next_pb = if rollover { self.page1_bump } else { 0u8 };
            ix_data.extend_from_slice(&[self.page0_bump, next_pb, self.marker_bump, self.vault_auth_bump, self.vault_bump]);
            vec![
                Instruction {
                    program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
                    accounts: vec![AccountMeta::new_readonly(addr(sim_payer()), true)],
                    data: self.carrier_data.clone(),
                },
                Instruction { program_id: addr(POOL), accounts, data: ix_data },
            ]
        };

        let config = v1::TransactionConfig::empty()
            .with_priority_fee(0)
            .with_compute_unit_limit(limit)
            .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
            .with_heap_size(256 * 1024);
        let msg = VersionedMessage::V1(
            v1::Message::try_compile_with_config(&addr(sim_payer()), &ixs, s.latest_blockhash(), config)
                .map_err(|e| format!("compile: {e:?}"))?,
        );
        let tx = VersionedTransaction::try_new(msg, &[signer()]).map_err(|e| format!("sign: {e:?}"))?;
        s.send_transaction(tx)
            .map(|m| m.compute_units_consumed)
            .map_err(|e| format!("{e:?}"))
    }
}

fn proof_stats(stmt: &PairForestTerminalStatement24, proof: &[u8]) -> serde_json::Value {
    let calls = Cell::new(0usize);
    let parents = Cell::new(0usize);
    let leaves = Cell::new(0usize);
    let c_hash = CountingDigest { calls: &calls, parents: &parents, leaves: &leaves };
    f5w24_one_tx::verify_unobserved(stmt, proof, c_hash).expect("verify_unobserved failed");
    let mut g = [aspis_core::field::decic::Decic::ZERO; 30];
    let prep = PreparedF5W24::from_proof(stmt, proof, LegacyHashFn(HOST_HASH), &mut g).unwrap();
    let mut c_idx = prep.queries.to_vec();
    c_idx.sort_unstable();
    c_idx.dedup();
    let mut f_idx: Vec<u32> = prep.queries.iter().map(|&u| u / 4).collect();
    f_idx.sort_unstable();
    f_idx.dedup();
    let (used_c, par_c, odd_c) = merkle_stats(&c_idx);
    let (used_f, par_f, odd_f) = merkle_stats(&f_idx);
    let swaps = sort_swaps(&prep.queries);
    serde_json::json!({
        "proof_sha256": sha_hex(proof),
        "proof_bytes": proof.len(),
        "used_sibs": [used_c, used_c, used_f],
        "slot_nodes": SLOT_NODES,
        "parents": [par_c, par_c, par_f],
        "total_parents": 2 * par_c + par_f,
        "sha_calls": calls.get(),
        "sha_leaves": leaves.get(),
        "sha_parents": parents.get(),
        "sha_transcript": calls.get() - leaves.get() - parents.get(),
        "odd_sibs": [odd_c, odd_c, odd_f],
        "total_odd_sibs": 2 * odd_c + odd_f,
        "sort_swaps": swaps,
    })
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build required");
    let args: Vec<String> = std::env::args().collect();
    ensure!(args.len() >= 5, "usage: v2_worst_cu <pool.so> <verifier.so> <noop.so> <out.json> [max_trials]");
    let pool_elf = fs::read(&args[1])?;
    let verifier_elf = fs::read(&args[2])?;
    let noop_elf = fs::read(&args[3])?;
    let out_path = Path::new(&args[4]);
    let max_trials: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(1_500_000);

    let mut results = Vec::new();
    let mut measure = |label: &str, setup: &CaseSetup, proof: &[u8], adapter_only: bool, rollover: bool, prefund_marker: bool| -> Result<()> {
        let stats = proof_stats(&setup.stmt, proof);
        let strict_res = setup.run_litesvm(&pool_elf, &verifier_elf, &noop_elf, proof, adapter_only, rollover, prefund_marker, STRICT_LIMIT);
        let (strict_pass, cu) = match strict_res {
            Ok(c) => (true, c),
            Err(e) => {
                let diag = setup.run_litesvm(&pool_elf, &verifier_elf, &noop_elf, proof, adapter_only, rollover, prefund_marker, DIAG_LIMIT)
                    .map_err(|e2| anyhow!("{label}: strict failed ({e}) and diag failed ({e2})"))?;
                (false, diag)
            }
        };
        let headroom_1299999 = STRICT_LIMIT as i64 - cu as i64;
        let headroom_1300000 = 1_300_000i64 - cu as i64;
        println!(
            "{label:48} | strict={strict_pass:<5} | CU={cu:7} | hr(1,299,999)={headroom_1299999:+7} | par={} | odd={} | swaps={}",
            stats["total_parents"], stats["total_odd_sibs"], stats["sort_swaps"]
        );
        results.push(serde_json::json!({
            "case": label,
            "strict_pass": strict_pass,
            "strict_limit": STRICT_LIMIT,
            "cu": cu,
            "headroom_below_1299999": headroom_1299999,
            "headroom_below_1300000": headroom_1300000,
            "adapter_only": adapter_only,
            "rollover": rollover,
            "prefund_marker": prefund_marker,
            "stats": stats,
        }));
        Ok(())
    };

    // 1. Standard SPL-withdrawal-fee37 (5 leaves): fixture vs min_odd worst-case vs max_odd worst-case
    let spl5 = CaseSetup::new(5, 0x24_00_01_37)?;
    let (fix_proof, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(
        &spl5.stmt, &spl5.trace, Variant::S2, HOST_HASH, &[1u8; 32],
    ).map_err(|e| anyhow!("fix spl5: {e:?}"))?;
    let (hits5, wc5_max, wc5_min) = f5w24_prover::prove_f5w24_worst_case(
        &spl5.stmt, &spl5.trace, HOST_HASH, &[1u8; 32], max_trials, 3,
    ).map_err(|e| anyhow!("wc spl5: {e:?}"))?;
    println!("spl5 worst-case search ({max_trials} trials): {hits5} valid [347,347,307] hits");

    measure("adapter_spl5_fixture", &spl5, &fix_proof, true, false, false)?;
    measure("adapter_spl5_wc_min_odd", &spl5, &wc5_min.proof, true, false, false)?;
    measure("adapter_spl5_wc_max_odd", &spl5, &wc5_max.proof, true, false, false)?;
    measure("pool_spl5_fixture_normal", &spl5, &fix_proof, false, false, false)?;
    measure("pool_spl5_wc_min_odd_normal", &spl5, &wc5_min.proof, false, false, false)?;
    measure("pool_spl5_wc_max_odd_normal", &spl5, &wc5_max.proof, false, false, false)?;
    measure("pool_spl5_wc_max_odd_prefunded", &spl5, &wc5_max.proof, false, false, true)?;

    // 2. Rollover boundary (127 leaves -> 128, page 0 -> page 1)
    let rol127 = CaseSetup::new(127, 0x24_00_02_7f)?;
    let (hits_rol, wc_rol_max, _) = f5w24_prover::prove_f5w24_worst_case(
        &rol127.stmt, &rol127.trace, HOST_HASH, &[1u8; 32], max_trials, 3,
    ).map_err(|e| anyhow!("wc rol127: {e:?}"))?;
    println!("rol127 worst-case search ({max_trials} trials): {hits_rol} valid [347,347,307] hits");
    measure("pool_rol127_wc_max_odd_normal", &rol127, &wc_rol_max.proof, false, true, false)?;
    measure("pool_rol127_wc_max_odd_prefunded", &rol127, &wc_rol_max.proof, false, true, true)?;

    // 3. Genesis root page (0 leaves -> 1)
    let gen0 = CaseSetup::new(0, 0x24_00_02_00)?;
    let (hits_gen, wc_gen_max, _) = f5w24_prover::prove_f5w24_worst_case(
        &gen0.stmt, &gen0.trace, HOST_HASH, &[1u8; 32], max_trials, 3,
    ).map_err(|e| anyhow!("wc gen0: {e:?}"))?;
    println!("gen0 worst-case search ({max_trials} trials): {hits_gen} valid [347,347,307] hits");
    measure("pool_gen0_wc_max_odd_normal", &gen0, &wc_gen_max.proof, false, false, false)?;
    measure("pool_gen0_wc_max_odd_prefunded", &gen0, &wc_gen_max.proof, false, false, true)?;

    let out = serde_json::json!({
        "pool_elf_sha256": sha_hex(&pool_elf),
        "verifier_elf_sha256": sha_hex(&verifier_elf),
        "max_trials_per_case": max_trials,
        "hits_found": { "spl5": hits5, "rol127": hits_rol, "gen0": hits_gen },
        "cases": results,
    });
    fs::write(out_path, serde_json::to_string_pretty(&out)? + "\n")?;
    Ok(())
}
