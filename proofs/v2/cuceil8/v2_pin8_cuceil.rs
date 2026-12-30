//! Uniform compute-ceiling empirical probe for V2-PIN-8.
//! Measures every Pool layout dimension and adversarial worst-case proof against the pinned ELFs.

use anyhow::{anyhow, ensure, Result};
use aspis_core::digest::LegacyHashFn;
use aspis_core::field::{M31, P};
use aspis_core::Digest32;
use aspis_pool::pair_forest_w24::pool_v1_pair_forest_nullifier_marker_24_address;
use aspis_pool::*;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::{QUERIES, TREE_ARITY, TREE_LEVELS};
use aspis_r1_cost_probe::f5w24_verify::PreparedF5W24;
use aspis_r1_cost_probe::{f5w24_one_tx, f5w24_prover, transport::Variant};
use aspis_statement::pool_v1::f5w24_trace::{
    build_transfer_trace_24, build_withdrawal_trace_24, Trace24,
};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, IncrementalMerkleTree24, OutputNoteWitness24,
    PairForestCheckpoint24, PairForestLaneState24, PairForestTerminalRequest24,
    PairForestTerminalStatement24, PairInputNoteWitness24, PairLeafWitness24, PairLiveSnapshot24,
    PaymentPublic24, PrivateTransferPublic24, WithdrawalPublic24,
    ROOT_PAGE_24_ACCOUNT_BYTES, ROOT_PAGE_24_CAPACITY_LOG2, ROOT_PAGE_24_DIGEST_VER,
    ROOT_PAGE_24_HEADER_BYTES, ROOT_PAGE_24_MAGIC, ROOT_PAGE_24_VERSION,
};
const NULLIFIER_MARKER_BYTES: usize = 48;
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    derive_auth_key_24, derive_nullifier_24, derive_output_salts_24, encode_digest24_canonical,
    merkle_node_compress_24, note_commitment_24, pair_forest_global_root_24, split_owner,
    Digest24, PAIR_EMPTY_ROOTS_24,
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
const MINT_254: Pubkey = Pubkey::new_from_array([0x42; 32]);
const MINT_241: Pubkey = Pubkey::new_from_array([
    0x72, 0xfa, 0x00, 0x00, 0x42, 0x42, 0x42, 0x42,
    0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42,
    0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42,
    0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42,
]);
const REGISTRY: Pubkey = Pubkey::new_from_array([0x44; 32]);
const VERIFIER: Pubkey = Pubkey::new_from_array([0x46; 32]);
const VCHECK: Pubkey = Pubkey::new_from_array([0x47; 32]);
const PROOF_KEY: Pubkey = Pubkey::new_from_array([0x48; 32]);
const PAYOUT: Pubkey = Pubkey::new_from_array([9; 32]);
const DEST: Pubkey = Pubkey::new_from_array([6; 32]);
const DOMAIN: [u8; 32] = [0x55; 32];
const POLICY: [u8; 32] = [7; 32];
const PROFILE: [u8; 32] = [
    0x3d, 0xc8, 0xbb, 0x7e, 0x74, 0x1c, 0x66, 0xa8, 0xde, 0x29, 0x68, 0x84, 0xaf, 0x45, 0x49, 0x2f,
    0x4b, 0x9b, 0x70, 0x5d, 0x64, 0x81, 0x20, 0xc2, 0x09, 0x56, 0x7a, 0x36, 0x3f, 0x89, 0x6a, 0xe0,
];
const RELEASE: [u8; 32] = [
    0x2f, 0x80, 0xee, 0xbe, 0x3f, 0xf5, 0x6b, 0x5a, 0x82, 0x39, 0x93, 0xba, 0x99, 0x17, 0xac, 0x75,
    0xa0, 0xa1, 0x67, 0xcc, 0x9f, 0xb7, 0xc5, 0xd4, 0x63, 0xba, 0xa6, 0x68, 0x81, 0xc2, 0xeb, 0x86,
];
const SK: [M31; 10] = [
    M31(958301060), M31(1227920729), M31(1528314896), M31(574979679), M31(1635473808),
    M31(1176158893), M31(948850427), M31(900180982), M31(1903647589), M31(1258665564),
];
const STRICT_LIMIT: u32 = 1_299_999;
const DIAG_LIMIT: u32 = 1_400_000;

fn pin8_owner(nk: &Digest24) -> Digest24 {
    split_owner(&derive_auth_key_24(&SK), nk)
}
fn addr(p: Pubkey) -> Address { Address::new_from_array(p.to_bytes()) }
fn sha_hex(b: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(b).into();
    d.iter().map(|x| format!("{x:02x}")).collect()
}
fn sha_slices(slices: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for s in slices { h.update(s); }
    h.finalize().into()
}
fn signer() -> &'static solana_keypair::Keypair {
    static KEY: std::sync::OnceLock<solana_keypair::Keypair> = std::sync::OnceLock::new();
    KEY.get_or_init(|| solana_keypair::Keypair::new_from_array([91; 32]))
}
fn sim_payer() -> Pubkey { Pubkey::new_from_array(signer().pubkey().to_bytes()) }

struct Rng(u64);
impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn m31(&mut self) -> M31 { M31(((self.u64() >> 33) as u32) % P) }
    fn digest24(&mut self) -> Digest24 {
        let mut d: Digest24 = core::array::from_fn(|_| self.m31());
        if d[9] == M31::ZERO { d[9] = M31::ONE; }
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
            if (first.len() == 2 || first.len() == 34) && first[0] == 0x52 && first[1] == TREE_ARITY as u8 {
                self.parents.set(self.parents.get() + 1);
            } else if first.len() == 2 && first[0] == 0x10 {
                self.leaves.set(self.leaves.get() + 1);
            }
        }
        let mut h = Sha256::new();
        for s in inputs { h.update(s); }
        out.copy_from_slice(&h.finalize());
    }
}

fn merkle_stats(indices: &[u32]) -> (usize, usize, usize) {
    let mut row = indices.to_vec();
    let (mut sibs, mut parents, mut odd) = (0, 0, 0);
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
                if (cur & 1) == 1 { odd += 1; }
                i += 1;
            }
            parents += 1;
            next.push(p);
        }
        row = next;
    }
    (sibs, parents, odd)
}

fn shell_sort_cost(queries: &[u32; QUERIES]) -> usize {
    let mut keys = [0u64; QUERIES];
    for i in 0..QUERIES { keys[i] = (u64::from(queries[i]) << 8) | i as u64; }
    let mut cost = 8usize;
    for gap in [9usize, 4, 1] {
        for i in gap..QUERIES {
            cost += if gap == 1 { 10 } else { 6 };
            let mut j = i;
            while j >= gap {
                cost += 5;
                if keys[j - gap] <= keys[j] { break; }
                keys.swap(j - gap, j);
                j -= gap;
                cost += if gap == 1 { 7 } else { 6 };
                if j < gap { cost += 1; }
            }
        }
    }
    cost
}

fn make_carrier(len: usize, withdrawal: bool) -> (Vec<u8>, [u8; 32]) {
    let mut data = vec![0x33u8; len];
    data[..4].copy_from_slice(&POOL_V1_DELIVERY_CARRIER_MAGIC);
    data[4] = POOL_V2_DELIVERY_CARRIER_VERSION;
    data[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] = if withdrawal { 2 } else { 1 };
    data[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] = 1;
    let digest = sha_slices(&[POOL_V1_DELIVERY_DIGEST_DOMAIN, &data[POOL_V2_DELIVERY_RANGE_START..]]);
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

fn build_root_page_bytes(lane_key: Pubkey, page_number: u64, first_sequence: u64, roots: &[Digest24]) -> Vec<u8> {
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

#[derive(Clone, Copy)]
enum MarkerMode { ZeroedProgram, Fresh0, PrefundRent, PrefundDeficit }

#[derive(Clone, Copy)]
struct CaseParams {
    native: bool,
    withdrawal: bool,
    fee: u32,
    mint: Pubkey,
    decimals: u8,
    initial_leaves: usize,
    carrier_len: usize,
    occ_second: bool,
    dest: Pubkey,
    payout: Pubkey,
    seed: u64,
}

struct Setup {
    params: CaseParams,
    master_key: Pubkey, master_bump: u8,
    ckpt_key: Pubkey, ckpt_bump: u8,
    output_lane: u8,
    lane_key: Pubkey, lane_bump: u8,
    page0_key: Pubkey, page0_bump: u8,
    page1_key: Pubkey, page1_bump: u8,
    marker_key: Pubkey,
    vault_key: Pubkey, vault_bump: u8,
    auth_key: Pubkey, vault_auth_bump: u8,
    reg_v1_key: Pubkey, reg_v1_bump: u8,
    ent_v1_key: Pubkey, ent_v1_bump: u8,
    reg_v2_key: Pubkey, reg_v2_bump: u8,
    ent_v2_key: Pubkey, ent_v2_bump: u8,
    reg_pd: Pubkey, reg_pd_bump: u8,
    ver_pd: Pubkey, ver_pd_bump: u8,
    global_root: Digest24,
    live_tree: IncrementalMerkleTree24,
    page0_data: Vec<u8>,
    trace: Trace24,
    stmt: PairForestTerminalStatement24,
    carrier_data: Vec<u8>,
    req: PairForestTerminalRequest24,
}

impl Setup {
    fn new(params: CaseParams) -> Result<Self> {
        let mut rng = Rng(params.seed);
        let asset_mint = if params.native { NATIVE_SOL_ASSET_MINT } else { params.mint };
        let asset_id = if params.native { M31(1) } else { M31(77) };
        let (master_key, master_bump) = pool_v1_pair_forest_master_address(&POOL, &asset_mint);
        let (carrier_data, delivery_digest) = make_carrier(params.carrier_len, params.withdrawal);

        let nk = rng.digest24();
        let owner = pin8_owner(&nk);
        let in_salt = rng.digest24();
        let in_val = 1_000u32;
        let in_cm = note_commitment_24(&owner, in_val, asset_id, &in_salt);
        let pair_leaf = if params.occ_second {
            let other_cm = note_commitment_24(&rng.digest24(), 50, asset_id, &rng.digest24());
            PairLeafWitness24::two_outputs(other_cm, in_cm).map_err(|_| anyhow!("leaf2"))?
        } else {
            PairLeafWitness24::single_output(in_cm).map_err(|_| anyhow!("leaf1"))?
        };
        let (in_tree, _) = IncrementalMerkleTree24::empty()
            .append_one(pair_leaf.leaf_digest()).map_err(|_| anyhow!("app"))?;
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
            auth_secret: SK,
            nullifier_key: nk,
            value: in_val,
            salt: in_salt,
            pair_leaf,
            selected_second: params.occ_second,
            membership_siblings: mem_sibs,
            membership_index: 0,
            input_lane,
            super_root_siblings: super_sibs,
        };
        let nullifier = derive_nullifier_24(&nk, &in_salt);
        let (change_salt, recipient_salt) = derive_output_salts_24(&nk, &in_salt);
        let output_lane = pair_forest_output_lane_24(&nullifier).map_err(|_| anyhow!("lane"))?;
        let (lane_key, lane_bump) = pool_v1_pair_forest_lane_address(&POOL, &master_key, output_lane).map_err(|e| anyhow!("{e:?}"))?;
        let (ckpt_key, ckpt_bump) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 1);
        let (page0_key, page0_bump) = pool_v1_root_page_address(&POOL, &lane_key, 0);
        let (page1_key, page1_bump) = pool_v1_root_page_address(&POOL, &lane_key, 1);
        let (marker_key, _) = pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &encode_digest24_canonical(&nullifier)).map_err(|e| anyhow!("{e:?}"))?;

        let mut live_tree = IncrementalMerkleTree24::empty();
        let mut page0_roots = vec![live_tree.root];
        for _ in 0..params.initial_leaves {
            let dummy = rng.digest24();
            let (t, _) = live_tree.append_one(dummy).map_err(|_| anyhow!("dummy"))?;
            live_tree = t;
            page0_roots.push(live_tree.root);
        }
        let page0_data = if params.initial_leaves == 0 {
            vec![0u8; ROOT_PAGE_24_ACCOUNT_BYTES]
        } else {
            build_root_page_bytes(lane_key, 0, 0, &page0_roots)
        };
        let snapshot = PairLiveSnapshot24 {
            pool: master_key.to_bytes(),
            deployment_domain: DOMAIN,
            sequence: live_tree.next_leaf_index,
            next_pair_index: live_tree.next_leaf_index,
            current_root: live_tree.root,
            frontier: live_tree.frontier,
        };
        let fee_payout = if params.fee > 0 { params.payout.to_bytes() } else { [0u8; 32] };
        let (payment, trace, stmt) = if params.withdrawal {
            let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: in_val - 250 - params.fee };
            let pub_w = WithdrawalPublic24 {
                expiry_slot: P - 1,
                pool: master_key.to_bytes(),
                deployment_domain: DOMAIN,
                anchor_sequence: 1,
                anchor_root: global_root,
                nullifier,
                asset_id,
                amount: 250,
                destination_token_account: params.dest.to_bytes(),
                change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &change_salt),
                fee_amount: params.fee,
                fee_payout_token_account: fee_payout,
                delivery_digest,
            };
            let (tr, st) = build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, output_lane, 1).map_err(|_| anyhow!("wtrace"))?;
            (PaymentPublic24::Withdrawal(pub_w), tr, st)
        } else {
            let rec_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 250 };
            let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: in_val - 250 - params.fee };
            let pub_t = PrivateTransferPublic24 {
                expiry_slot: P - 1,
                pool: master_key.to_bytes(),
                deployment_domain: DOMAIN,
                anchor_sequence: 1,
                anchor_root: global_root,
                nullifier,
                asset_id,
                recipient_commitment: note_commitment_24(&rec_w.owner_key, rec_w.value, asset_id, &recipient_salt),
                change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &change_salt),
                fee_amount: params.fee,
                fee_payout_token_account: fee_payout,
                delivery_digest,
            };
            let (tr, st) = build_transfer_trace_24(&pub_t, &input_w, &rec_w, &chg_w, snapshot, output_lane, 1).map_err(|_| anyhow!("ttrace"))?;
            (PaymentPublic24::PrivateTransfer(pub_t), tr, st)
        };

        let (vault_key, vault_bump) = if params.native {
            pool_v1_native_vault_address(&POOL, &master_key)
        } else {
            pool_v1_vault_token_account_address(&POOL, &master_key)
        };
        let (auth_key, vault_auth_bump) = if params.native {
            (Pubkey::default(), 0u8)
        } else {
            pool_v1_vault_authority_address(&POOL, &master_key)
        };
        let loader = solana_program::bpf_loader_upgradeable::id();
        let (reg_v1_key, reg_v1_bump) = aspis_pool::registry::pool_v1_verifier_registry_address(&REGISTRY, &master_key);
        let (ent_v1_key, ent_v1_bump) = aspis_pool::registry::pool_v1_verifier_entry_address(&REGISTRY, &master_key, &PROFILE, &RELEASE);
        let (reg_v2_key, reg_v2_bump) = aspis_pool::registry::pool_v1_verifier_registry_v2_address(&REGISTRY, &master_key);
        let (ent_v2_key, ent_v2_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(&REGISTRY, &master_key, &PROFILE, &RELEASE);
        let (reg_pd, reg_pd_bump) = Pubkey::find_program_address(&[REGISTRY.as_ref()], &loader);
        let (ver_pd, ver_pd_bump) = Pubkey::find_program_address(&[VERIFIER.as_ref()], &loader);

        let req = PairForestTerminalRequest24 {
            pool: POOL.to_bytes(),
            output_lane,
            checkpoint_sequence: 1,
            verifier_profile: PROFILE,
            verifier_release: RELEASE,
            payment,
        };
        Ok(Self {
            params, master_key, master_bump, ckpt_key, ckpt_bump, output_lane,
            lane_key, lane_bump, page0_key, page0_bump, page1_key, page1_bump,
            marker_key, vault_key, vault_bump, auth_key, vault_auth_bump,
            reg_v1_key, reg_v1_bump, ent_v1_key, ent_v1_bump,
            reg_v2_key, reg_v2_bump, ent_v2_key, ent_v2_bump,
            reg_pd, reg_pd_bump, ver_pd, ver_pd_bump,
            global_root, live_tree, page0_data, trace, stmt, carrier_data, req,
        })
    }

    fn run_litesvm(
        &self,
        pool_elf: &[u8],
        verifier_elf: &[u8],
        noop_elf: &[u8],
        proof: &[u8],
        v2_registry: bool,
        marker_mode: MarkerMode,
        decimals_override: Option<u8>,
        proof_key: Pubkey,
        trace_dir: Option<&Path>,
        limit: u32,
    ) -> std::result::Result<u64, String> {
        let rollover = self.params.initial_leaves == 127;
        let decimals = decimals_override.unwrap_or(if self.params.native { NATIVE_SOL_DECIMALS } else { self.params.decimals });
        let mut budget = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
        budget.compute_unit_limit = u64::from(limit);
        budget.heap_size = 256 * 1024;
        let mut s = LiteSVM::new()
            .with_sigverify(true)
            .with_sysvars()
            .with_builtins()
            .with_default_programs()
            .with_compute_budget(budget);
        s.add_program(addr(POOL), pool_elf).map_err(|e| format!("{e:?}"))?;
        s.add_program(addr(VERIFIER), verifier_elf).map_err(|e| format!("{e:?}"))?;
        s.add_program(addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)), noop_elf).map_err(|e| format!("{e:?}"))?;
        s.set_account(addr(sim_payer()), Account {
            lamports: 100_000_000_000, data: vec![], owner: addr(Pubkey::default()), executable: false, rent_epoch: 0,
        }).map_err(|e| format!("{e:?}"))?;

        let put = |s: &mut LiteSVM, k: Pubkey, owner: Pubkey, data: Vec<u8>| -> std::result::Result<(), String> {
            s.set_account(addr(k), Account {
                lamports: 50_000_000_000, data, owner: addr(owner), executable: false, rent_epoch: 0,
            }).map_err(|e| format!("{e:?}"))
        };

        let loader = solana_program::bpf_loader_upgradeable::id();
        let asset_mint = if self.params.native { NATIVE_SOL_ASSET_MINT } else { self.params.mint };
        let token_prog = if self.params.native { NATIVE_SOL_TOKEN_PROGRAM_ID } else { LEGACY_SPL_TOKEN_PROGRAM_ID };
        let asset_id = if self.params.native { M31(1) } else { M31(77) };
        let master_flags = if v2_registry {
            POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
        } else {
            POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
        };
        let master = PoolV1PairForestMasterV1 {
            bump: self.master_bump,
            vault_authority_bump: self.vault_auth_bump,
            initialized_lane_mask: POOL_V1_PAIR_FOREST_ALL_LANES_MASK,
            has_checkpoint: true,
            next_checkpoint_sequence: 2,
            identity: PoolIdentityV1 {
                pool: self.master_key.to_bytes(),
                deployment_domain: DOMAIN,
                asset_id,
                asset_mint: asset_mint.to_bytes(),
                token_program: token_prog.to_bytes(),
            },
            verifier_policy: VerifierPolicyV1 {
                registry_program: REGISTRY.to_bytes(),
                registry_authority: [0; 32],
                policy_binding: POLICY,
                flags: master_flags,
            },
            last_checkpoint_lane_sequences: [1; 8],
        };
        put(&mut s, self.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&master).unwrap().to_vec())?;
        let ckpt = PairForestCheckpoint24 {
            bump: self.ckpt_bump, master: self.master_key.to_bytes(), deployment_domain: DOMAIN,
            sequence: 1, global_root: self.global_root, lane_sequences: [1; 8],
        };
        put(&mut s, self.ckpt_key, POOL, ckpt.encode().to_vec())?;
        let lane = PairForestLaneState24 {
            bump: self.lane_bump, lane_id: self.output_lane, master: self.master_key.to_bytes(), tree: self.live_tree,
        };
        put(&mut s, self.lane_key, POOL, lane.encode().to_vec())?;
        put(&mut s, self.page0_key, POOL, self.page0_data.clone())?;
        if rollover {
            put(&mut s, self.page1_key, POOL, vec![0u8; ROOT_PAGE_24_ACCOUNT_BYTES])?;
        }
        let (reg_key, ent_key) = if v2_registry {
            let reg = VerifierRegistryV2 {
                bump: self.reg_v2_bump, programdata_bump: self.reg_pd_bump,
                flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
                pool: self.master_key.to_bytes(), authority: [0; 32], policy_binding: POLICY,
                registry_program: REGISTRY.to_bytes(), loader_program: loader.to_bytes(),
                programdata_address: self.reg_pd.to_bytes(), executable_hash: [0x3c; 32],
                generation: 1, minimum_activation_delay_slots: 1,
            };
            let ent = VerifierRegistryEntryV2 {
                bump: self.ent_v2_bump, programdata_bump: self.ver_pd_bump,
                status: VerifierEntryStatusV1::Active, statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
                pool: self.master_key.to_bytes(), verifier_program: VERIFIER.to_bytes(),
                profile_binding: PROFILE, release_binding: RELEASE, loader_program: loader.to_bytes(),
                programdata_address: self.ver_pd.to_bytes(), executable_hash: [0x5a; 32],
                expected_upgrade_authority: [0; 32], activation_slot: 0,
                retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT, policy_binding: POLICY,
            };
            put(&mut s, self.reg_v2_key, REGISTRY, encode_verifier_registry_v2(&reg).unwrap().to_vec())?;
            put(&mut s, self.ent_v2_key, REGISTRY, encode_verifier_registry_entry_v2(&ent).unwrap().to_vec())?;
            (self.reg_v2_key, self.ent_v2_key)
        } else {
            let reg = VerifierRegistryV1 {
                bump: self.reg_v1_bump, flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
                pool: self.master_key.to_bytes(), authority: [0; 32], policy_binding: POLICY,
                generation: 1, minimum_activation_delay_slots: 1,
            };
            let ent = VerifierRegistryEntryV1 {
                bump: self.ent_v1_bump, status: VerifierEntryStatusV1::Active,
                statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
                pool: self.master_key.to_bytes(), verifier_program: VERIFIER.to_bytes(),
                profile_binding: PROFILE, release_binding: RELEASE, activation_slot: 0,
                retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT, policy_binding: POLICY,
            };
            put(&mut s, self.reg_v1_key, REGISTRY, encode_verifier_registry_v1(&reg).unwrap().to_vec())?;
            put(&mut s, self.ent_v1_key, REGISTRY, encode_verifier_registry_entry_v1(&ent).unwrap().to_vec())?;
            (self.reg_v1_key, self.ent_v1_key)
        };

        let mut staged = self.stmt.transition.candidate_afterstate.encode().to_vec();
        staged.extend_from_slice(proof);
        put(&mut s, proof_key, Pubkey::default(), staged)?;
        put(&mut s, VCHECK, VERIFIER, vec![0u8; 1768])?;

        let has_custody = self.params.withdrawal || self.params.fee > 0;
        if has_custody {
            if self.params.native {
                put(&mut s, self.vault_key, POOL, vec![])?;
                if self.params.withdrawal { put(&mut s, self.params.dest, Pubkey::default(), vec![])?; }
                if self.params.fee > 0 { put(&mut s, self.params.payout, Pubkey::default(), vec![])?; }
            } else {
                let mut mint_data = vec![0u8; 82];
                mint_data[44] = decimals;
                mint_data[45] = 1;
                put(&mut s, self.params.mint, LEGACY_SPL_TOKEN_PROGRAM_ID, mint_data)?;
                let unit = aspis_pool::vault::value_unit_from_decimals(decimals).unwrap();
                put(&mut s, self.vault_key, LEGACY_SPL_TOKEN_PROGRAM_ID, token_account_data(self.params.mint, self.auth_key, 1000 * unit))?;
                if self.params.withdrawal {
                    put(&mut s, self.params.dest, LEGACY_SPL_TOKEN_PROGRAM_ID, token_account_data(self.params.mint, self.params.dest, 0))?;
                }
                if self.params.fee > 0 {
                    put(&mut s, self.params.payout, LEGACY_SPL_TOKEN_PROGRAM_ID, token_account_data(self.params.mint, self.params.payout, 0))?;
                }
            }
        }

        match marker_mode {
            MarkerMode::ZeroedProgram => {
                put(&mut s, self.marker_key, POOL, vec![0u8; NULLIFIER_MARKER_BYTES])?;
            }
            MarkerMode::Fresh0 => {}
            MarkerMode::PrefundRent => {
                s.set_account(addr(self.marker_key), Account {
                    lamports: 5_000_000, data: vec![], owner: addr(Pubkey::default()), executable: false, rent_epoch: 0,
                }).map_err(|e| format!("{e:?}"))?;
            }
            MarkerMode::PrefundDeficit => {
                s.set_account(addr(self.marker_key), Account {
                    lamports: 1, data: vec![], owner: addr(Pubkey::default()), executable: false, rent_epoch: 0,
                }).map_err(|e| format!("{e:?}"))?;
            }
        }

        let meta = |k: Pubkey, w: bool| {
            if w { AccountMeta::new(addr(k), false) } else { AccountMeta::new_readonly(addr(k), false) }
        };
        let mut accounts = vec![
            meta(self.master_key, false),
            meta(self.ckpt_key, false),
            meta(self.lane_key, true),
            meta(self.page0_key, !rollover),
        ];
        if rollover { accounts.push(meta(self.page1_key, true)); }
        accounts.extend([
            meta(self.marker_key, true),
            AccountMeta::new(addr(sim_payer()), true),
            meta(Pubkey::default(), false),
            meta(reg_key, false),
            meta(ent_key, false),
            meta(VERIFIER, false),
            meta(proof_key, false),
        ]);
        if has_custody {
            if self.params.native {
                accounts.push(meta(self.vault_key, true));
                if self.params.withdrawal { accounts.push(meta(self.params.dest, true)); }
                if self.params.fee > 0 { accounts.push(meta(self.params.payout, true)); }
            } else {
                accounts.push(meta(self.params.mint, false));
                accounts.push(meta(self.vault_key, true));
                if self.params.withdrawal { accounts.push(meta(self.params.dest, true)); }
                accounts.push(meta(self.auth_key, false));
                accounts.push(meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false));
                if self.params.fee > 0 { accounts.push(meta(self.params.payout, true)); }
            }
        }
        accounts.push(meta(VCHECK, false));
        accounts.push(meta(solana_program::sysvar::instructions::ID, false));

        let mut ix_data = self.req.encode().unwrap().to_vec();
        let next_pb = if rollover { self.page1_bump } else { 0u8 };
        let (vab, vb) = if has_custody {
            (self.vault_auth_bump, self.vault_bump)
        } else {
            (0u8, 0u8)
        };
        ix_data.extend_from_slice(&[self.page0_bump, next_pb, vab, vb]);
        let ixs = vec![
            Instruction {
                program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
                accounts: vec![AccountMeta::new_readonly(addr(sim_payer()), true)],
                data: self.carrier_data.clone(),
            },
            Instruction { program_id: addr(POOL), accounts, data: ix_data },
        ];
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
        let live_dir = trace_dir.and_then(|d| d.parent().map(|p| p.join("live")));
        if let Some(ref ld) = live_dir {
            let _ = fs::remove_dir_all(ld);
            fs::create_dir_all(ld).map_err(|e| format!("{e}"))?;
        }
        let res = s.send_transaction(tx)
            .map(|m| m.compute_units_consumed)
            .map_err(|e| format!("{e:?}"));
        if let (Some(td), Some(ld)) = (trace_dir, live_dir) {
            let _ = fs::remove_dir_all(td);
            if ld.exists() {
                fs::rename(&ld, td).map_err(|e| format!("rename trace: {e}"))?;
            }
        }
        res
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
    let mut c_idx = prep.queries.to_vec(); c_idx.sort_unstable(); c_idx.dedup();
    let mut f_idx: Vec<u32> = prep.queries.iter().map(|&u| u / 4).collect(); f_idx.sort_unstable(); f_idx.dedup();
    let (used_c, par_c, odd_c) = merkle_stats(&c_idx);
    let (used_f, par_f, odd_f) = merkle_stats(&f_idx);
    serde_json::json!({
        "proof_sha256": sha_hex(proof),
        "queries": prep.queries,
        "used_sibs": [used_c, used_c, used_f],
        "parents": [par_c, par_c, par_f],
        "total_parents": 2 * par_c + par_f,
        "odd_sibs": [odd_c, odd_c, odd_f],
        "total_odd_sibs": 2 * odd_c + odd_f,
        "shell_sort_cost": shell_sort_cost(&prep.queries),
        "sha_calls": calls.get(),
    })
}

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().collect();
    ensure!(args.len() >= 6, "usage: v2_pin8_cuceil pool.so ver.so noop.so out.json trace_root [max_trials]");
    let pool_elf = fs::read(&args[1])?;
    let ver_elf = fs::read(&args[2])?;
    let noop_elf = fs::read(&args[3])?;
    let out_path = &args[4];
    let trace_root = Path::new(&args[5]);
    let max_trials: u64 = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(4_000_000);

    let mut results = Vec::new();
    let mut record = |label: &str, setup: &Setup, proof: &[u8], v2_reg: bool, mm: MarkerMode, dec_ov: Option<u8>, pk: Pubkey, do_trace: bool| -> Result<u64> {
        let tdir = trace_root.join(label);
        let strict = setup.run_litesvm(&pool_elf, &ver_elf, &noop_elf, proof, v2_reg, mm, dec_ov, pk, if do_trace { Some(&tdir) } else { None }, STRICT_LIMIT);
        let (cu, strict_pass) = match strict {
            Ok(c) => (c, true),
            Err(e) => {
                eprintln!("[DIAG] {label} failed at STRICT_LIMIT: {e}");
                let c = setup.run_litesvm(&pool_elf, &ver_elf, &noop_elf, proof, v2_reg, mm, dec_ov, pk, if do_trace { Some(&tdir) } else { None }, DIAG_LIMIT)
                    .map_err(|e2| anyhow!("{label} failed even at DIAG_LIMIT: {e2}"))?;
                (c, false)
            }
        };
        let st = proof_stats(&setup.stmt, proof);
        println!("{label:44} CU={cu:7} headroom={:6} strict={strict_pass} par={} odd={} sort={}",
            1_300_000i64 - cu as i64, st["total_parents"], st["total_odd_sibs"], st["shell_sort_cost"]);
        results.push(serde_json::json!({
            "case": label, "cu": cu, "strict_pass": strict_pass,
            "v2_registry": v2_reg, "carrier_len": setup.params.carrier_len,
            "initial_leaves": setup.params.initial_leaves, "native": setup.params.native,
            "withdrawal": setup.params.withdrawal, "fee": setup.params.fee,
            "decimals": dec_ov.unwrap_or(if setup.params.native { 9 } else { setup.params.decimals }),
            "vault_auth_bump": setup.vault_auth_bump,
            "occ_second": setup.params.occ_second,
            "stats": st,
        }));
        Ok(cu)
    };

    let mut pref_dest = [0x66u8; 32]; pref_dest[31] = 1;
    let mut pref_pay = [0x66u8; 32]; pref_pay[31] = 2;
    let mut pref_proof = [0x66u8; 32]; pref_proof[31] = 3;

    let base_p = CaseParams {
        native: false, withdrawal: true, fee: 37, mint: MINT_241, decimals: 18,
        initial_leaves: 127, carrier_len: 2700, occ_second: false,
        dest: DEST, payout: PAYOUT, seed: 0x24_00_08_01,
    };
    let base = Setup::new(base_p)?;
    let (base_proof, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&base.stmt, &base.trace, Variant::S2, HOST_HASH, &[1u8; 32]).map_err(|e| anyhow!("{e:?}"))?;

    record("base_spl_wd_f37_v2_b241_rol_pref1_c2700_d18", &base, &base_proof, true, MarkerMode::PrefundDeficit, None, PROOF_KEY, true)?;
    record("sameproof_reg_v1", &base, &base_proof, false, MarkerMode::PrefundDeficit, None, PROOF_KEY, true)?;
    record("sameproof_marker_zeroed", &base, &base_proof, true, MarkerMode::ZeroedProgram, None, PROOF_KEY, true)?;
    record("sameproof_marker_fresh0", &base, &base_proof, true, MarkerMode::Fresh0, None, PROOF_KEY, true)?;
    record("sameproof_marker_pref_rent", &base, &base_proof, true, MarkerMode::PrefundRent, None, PROOF_KEY, true)?;
    record("sameproof_dec_0", &base, &base_proof, true, MarkerMode::PrefundDeficit, Some(0), PROOF_KEY, true)?;
    record("sameproof_dec_3", &base, &base_proof, true, MarkerMode::PrefundDeficit, Some(3), PROOF_KEY, true)?;
    record("sameproof_dec_6", &base, &base_proof, true, MarkerMode::PrefundDeficit, Some(6), PROOF_KEY, true)?;
    let mut coll_proof = base.master_key.to_bytes(); coll_proof[31] ^= 1;
    record("sameproof_prefix_collide_1pair", &base, &base_proof, true, MarkerMode::PrefundDeficit, None, Pubkey::new_from_array(coll_proof), true)?;

    for clen in [320usize, 400] {
        let mut p = base_p; p.carrier_len = clen;
        let st = Setup::new(p)?;
        let (pr, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&st.stmt, &st.trace, Variant::S2, HOST_HASH, &[1u8; 32]).map_err(|e| anyhow!("{e:?}"))?;
        record(&format!("carrier_{clen}"), &st, &pr, true, MarkerMode::PrefundDeficit, None, PROOF_KEY, true)?;
    }

    for leaves in [0usize, 1, 5, 126] {
        let mut p = base_p; p.initial_leaves = leaves;
        let st = Setup::new(p)?;
        let (pr, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&st.stmt, &st.trace, Variant::S2, HOST_HASH, &[1u8; 32]).map_err(|e| anyhow!("{e:?}"))?;
        record(&format!("page_leaves_{leaves}"), &st, &pr, true, MarkerMode::PrefundDeficit, None, PROOF_KEY, true)?;
    }

    {
        let mut p = base_p; p.mint = MINT_254;
        let st = Setup::new(p)?;
        let (pr, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&st.stmt, &st.trace, Variant::S2, HOST_HASH, &[1u8; 32]).map_err(|e| anyhow!("{e:?}"))?;
        record("bump_254_rol_pref1_c2700_d18", &st, &pr, true, MarkerMode::PrefundDeficit, None, PROOF_KEY, true)?;
    }

    {
        let mut p = base_p; p.occ_second = true;
        let st = Setup::new(p)?;
        let (pr, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&st.stmt, &st.trace, Variant::S2, HOST_HASH, &[1u8; 32]).map_err(|e| anyhow!("{e:?}"))?;
        record("occ_second_true", &st, &pr, true, MarkerMode::PrefundDeficit, None, PROOF_KEY, true)?;
    }

    for (name, native, wd, fee) in [
        ("sol_tr_f0_rol_v2_pref1_c2700", true, false, 0u32),
        ("sol_tr_f37_rol_v2_pref1_c2700", true, false, 37),
        ("sol_wd_f0_rol_v2_pref1_c2700", true, true, 0),
        ("sol_wd_f37_rol_v2_pref1_c2700", true, true, 37),
        ("spl_tr_f0_rol_v2_pref1_c2700", false, false, 0),
        ("spl_tr_f37_rol_v2_pref1_c2700", false, false, 37),
        ("spl_wd_f0_rol_v2_pref1_c2700", false, true, 0),
    ] {
        let mut p = base_p; p.native = native; p.withdrawal = wd; p.fee = fee;
        let st = Setup::new(p)?;
        let (pr, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&st.stmt, &st.trace, Variant::S2, HOST_HASH, &[1u8; 32]).map_err(|e| anyhow!("{e:?}"))?;
        record(name, &st, &pr, true, MarkerMode::PrefundDeficit, None, PROOF_KEY, true)?;
    }

    let adv_p = CaseParams {
        native: false, withdrawal: true, fee: 37, mint: MINT_241, decimals: 18,
        initial_leaves: 127, carrier_len: 2700, occ_second: true,
        dest: Pubkey::new_from_array(pref_dest),
        payout: Pubkey::new_from_array(pref_pay),
        seed: 0x24_00_08_ff,
    };
    let adv = Setup::new(adv_p)?;
    let (hits_241, wc_max_241, wc_min_241) = f5w24_prover::prove_f5w24_worst_case(
        &adv.stmt, &adv.trace, HOST_HASH, &[1u8; 32], max_trials, 2,
    ).map_err(|e| anyhow!("adv_241: {e:?}"))?;
    println!("adv_241 search: {hits_241} max-cap rank-valid hits in {max_trials} trials");
    record("adv_241_wc_min_c2700_pref1_rol_d18_coll", &adv, &wc_min_241.proof, true, MarkerMode::PrefundDeficit, None, Pubkey::new_from_array(pref_proof), true)?;
    record("adv_241_wc_max_c2700_pref1_rol_d18_coll", &adv, &wc_max_241.proof, true, MarkerMode::PrefundDeficit, None, Pubkey::new_from_array(pref_proof), true)?;
    record("adv_241_wc_max_reg_v1", &adv, &wc_max_241.proof, false, MarkerMode::PrefundDeficit, None, Pubkey::new_from_array(pref_proof), true)?;

    let mut adv254_p = adv_p; adv254_p.mint = MINT_254;
    let adv254 = Setup::new(adv254_p)?;
    let (hits_254, wc_max_254, _wc_min_254) = f5w24_prover::prove_f5w24_worst_case(
        &adv254.stmt, &adv254.trace, HOST_HASH, &[1u8; 32], max_trials / 2, 2,
    ).map_err(|e| anyhow!("adv_254: {e:?}"))?;
    println!("adv_254 search: {hits_254} max-cap rank-valid hits in {} trials", max_trials / 2);
    record("adv_254_wc_max_c2700_pref1_rol_d18_coll", &adv254, &wc_max_254.proof, true, MarkerMode::PrefundDeficit, None, Pubkey::new_from_array(pref_proof), true)?;

    let out = serde_json::json!({
        "pool_elf_sha256": sha_hex(&pool_elf),
        "verifier_elf_sha256": sha_hex(&ver_elf),
        "noop_elf_sha256": sha_hex(&noop_elf),
        "max_trials_241": max_trials,
        "hits_241": hits_241,
        "max_trials_254": max_trials / 2,
        "hits_254": hits_254,
        "cases": results,
    });
    fs::write(out_path, serde_json::to_string_pretty(&out)? + "\n")?;
    Ok(())
}
