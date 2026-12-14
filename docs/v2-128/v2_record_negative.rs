//! Negative and root-history rollover signed LiteSVM test suite for hardened V2 (F5H).
//!
//! Verifies every restored check in `r1_pool_adapter_w24.rs` and `pair_forest_w24.rs`
//! (REVIEW-F5.md items 2, 4, 5, 6): each negative test constructs a signed transaction
//! that violates exactly one check and asserts both transaction failure and byte-exact
//! preservation of all protected accounts. Also verifies:
//!   - V1 registry branch (IMMUTABLE_DEPLOYMENT flag clear) enforcement and valid acceptance
//!   - Prefunded System-owned nullifier marker anti-griefing (transfer deficit + allocate + assign)
//!   - Post-CPI exact SPL withdrawal delta enforcement (via no-op SPL Token program)
//!   - Genesis root-history page initialization (leaf index 0 -> 1)
//!   - Circular root-history page rollover across page boundary (leaf index 127 -> 128, page 0 -> page 1)
//!
//! Usage: f5h_negative <aspis_pool.so> <verifier.so> <spl_noop.so> <out.json>

use anyhow::{anyhow, ensure, Result};
use aspis_core::digest::LegacyHashFn;
use aspis_core::field::{M31, P};
use aspis_pool::pair_forest_w24::pool_v1_pair_forest_nullifier_marker_24_address;
use aspis_pool::*;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::{f5w24_one_tx, f5w24_prover, transport::Variant};
use aspis_statement::pool_v1::f5w24_trace::build_withdrawal_trace_24;
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, IncrementalMerkleTree24, OutputNoteWitness24,
    PairForestCheckpoint24, PairForestLaneState24, PairForestTerminalRequest24,
    PairForestTerminalStatement24, PairInputNoteWitness24, PairLeafWitness24, PairLiveSnapshot24,
    PaymentPublic24, WithdrawalPublic24, PAIR_CAPACITY_24, ROOT_PAGE_24_ACCOUNT_BYTES,
    ROOT_PAGE_24_CAPACITY, ROOT_PAGE_24_CAPACITY_LOG2, ROOT_PAGE_24_DIGEST_VER,
    ROOT_PAGE_24_HEADER_BYTES, ROOT_PAGE_24_MAGIC, ROOT_PAGE_24_VERSION, TREE_STATE_24_BYTES,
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
use std::fs;
use std::path::Path;

const POOL: Pubkey = Pubkey::new_from_array([0x41; 32]);
const MINT: Pubkey = Pubkey::new_from_array([0x42; 32]);
const REGISTRY: Pubkey = Pubkey::new_from_array([0x44; 32]);
const VERIFIER: Pubkey = Pubkey::new_from_array([0x46; 32]);
const VCHECK: Pubkey = Pubkey::new_from_array([0x47; 32]);
const PROOF_KEY: Pubkey = Pubkey::new_from_array([0x48; 32]);
const OTHER_PROG: Pubkey = Pubkey::new_from_array([0x49; 32]);
const EXTRA_KEY: Pubkey = Pubkey::new_from_array([0x4a; 32]);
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
const NATIVE_RENT_MIN: u64 = 890_880;
const LIMIT: u32 = 1_299_999;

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

fn make_carrier_payload(withdrawal: bool) -> (Vec<u8>, [u8; 32]) {
    let mut data = vec![0x33u8; 400];
    data[..4].copy_from_slice(&POOL_V1_DELIVERY_CARRIER_MAGIC);
    data[4] = POOL_V2_DELIVERY_CARRIER_VERSION;
    data[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] = if withdrawal { 2 } else { 1 };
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

struct Fixture {
    native: bool,
    fee: u32,
    asset_mint: Pubkey,
    token_prog: Pubkey,
    asset_id: M31,
    unit: u64,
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
    reg_v1_key: Pubkey,
    reg_v1_bump: u8,
    ent_v1_key: Pubkey,
    ent_v1_bump: u8,
    reg_pd: Pubkey,
    reg_pd_bump: u8,
    ver_pd: Pubkey,
    ver_pd_bump: u8,
    global_root: Digest24,
    live_tree: IncrementalMerkleTree24,
    page0_data: Vec<u8>,
    stmt: PairForestTerminalStatement24,
    proof_acct_data: Vec<u8>,
    carrier_data: Vec<u8>,
    req: PairForestTerminalRequest24,
}

impl Fixture {
    fn build(cache_dir: &Path, native: bool, fee: u32, initial_leaves: usize, seed: u64, tag: &str) -> Result<Self> {
        let mut rng = Rng(seed);
        let asset_mint = if native { NATIVE_SOL_ASSET_MINT } else { MINT };
        let token_prog = if native { NATIVE_SOL_TOKEN_PROGRAM_ID } else { LEGACY_SPL_TOKEN_PROGRAM_ID };
        let asset_id = if native { M31(1) } else { M31(77) };
        let unit: u64 = if native { 1_000_000 } else { 1_000 };
        let (master_key, master_bump) = pool_v1_pair_forest_master_address(&POOL, &asset_mint);
        let (carrier_data, delivery_digest) = make_carrier_payload(true);

        let nk = rng.digest24();
        let owner = derive_owner_key_24(&nk);
        let in_salt = rng.digest24();
        let in_val = 1_000u32;
        let in_cm = note_commitment_24(&owner, in_val, asset_id, &in_salt);
        let pair_leaf = PairLeafWitness24::single_output(in_cm).map_err(|_| anyhow!("leaf"))?;
        let (in_tree, _) = IncrementalMerkleTree24::empty().append_one(pair_leaf.leaf_digest()).map_err(|_| anyhow!("app"))?;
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
        let (lane_key, lane_bump) = pool_v1_pair_forest_lane_address(&POOL, &master_key, output_lane).map_err(|e| anyhow!("{e:?}"))?;
        let (ckpt_key, ckpt_bump) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 1);
        let (page0_key, page0_bump) = pool_v1_root_page_address(&POOL, &lane_key, 0);
        let (page1_key, page1_bump) = pool_v1_root_page_address(&POOL, &lane_key, 1);
        let nf_bytes = encode_digest24_canonical(&nullifier);
        let (marker_key, marker_bump) = pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes);
        let (vault_key, vault_bump) = if native {
            pool_v1_native_vault_address(&POOL, &master_key)
        } else {
            pool_v1_vault_token_account_address(&POOL, &master_key)
        };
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
        let fee_payout = if fee > 0 { PAYOUT.to_bytes() } else { [0u8; 32] };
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
            fee_payout_token_account: fee_payout,
            delivery_digest,
        };
        let (trace, stmt) = build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, output_lane, 1)
            .map_err(|_| anyhow!("wtrace"))?;

        fs::create_dir_all(cache_dir)?;
        let stmt_sha = sha_hex(&stmt.encode_public_bytes().map_err(|_| anyhow!("enc"))?);
        let cache_path = cache_dir.join(format!("neg-{tag}-{}.bin", &stmt_sha[..16]));
        let proof = if cache_path.exists() {
            fs::read(&cache_path)?
        } else {
            let (p, _ranks, _attempt) = f5w24_prover::prove_f5w24_fixture_with_ranks(
                &stmt, &trace, Variant::S2, HOST_HASH, &[1u8; 32],
            ).map_err(|e| anyhow!("prove {tag}: {e:?}"))?;
            fs::write(&cache_path, &p)?;
            p
        };
        f5w24_one_tx::verify_unobserved(&stmt, &proof, LegacyHashFn(HOST_HASH))
            .map_err(|e| anyhow!("host verify {tag}: {e:?}"))?;

        let mut proof_acct_data = Vec::with_capacity(848 + proof.len());
        proof_acct_data.extend_from_slice(&stmt.transition.candidate_afterstate.encode());
        proof_acct_data.extend_from_slice(&proof);

        let loader = solana_program::bpf_loader_upgradeable::id();
        let (reg_v2_key, reg_v2_bump) = aspis_pool::registry::pool_v1_verifier_registry_v2_address(&REGISTRY, &master_key);
        let (ent_v2_key, ent_v2_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(&REGISTRY, &master_key, &PROFILE, &RELEASE);
        let (reg_v1_key, reg_v1_bump) = aspis_pool::registry::pool_v1_verifier_registry_address(&REGISTRY, &master_key);
        let (ent_v1_key, ent_v1_bump) = aspis_pool::registry::pool_v1_verifier_entry_address(&REGISTRY, &master_key, &PROFILE, &RELEASE);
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
            native, fee, asset_mint, token_prog, asset_id, unit,
            master_key, master_bump, ckpt_key, ckpt_bump, output_lane,
            lane_key, lane_bump, page0_key, page0_bump, page1_key, page1_bump,
            marker_key, marker_bump, vault_key, vault_bump, auth_key, vault_auth_bump,
            reg_v2_key, reg_v2_bump, ent_v2_key, ent_v2_bump,
            reg_v1_key, reg_v1_bump, ent_v1_key, ent_v1_bump,
            reg_pd, reg_pd_bump, ver_pd, ver_pd_bump,
            global_root, live_tree, page0_data, stmt, proof_acct_data, carrier_data, req,
        })
    }

    fn default_master(&self) -> PoolV1PairForestMasterV1 {
        PoolV1PairForestMasterV1 {
            bump: self.master_bump,
            initialized_lane_mask: 0xFF,
            has_checkpoint: true,
            next_checkpoint_sequence: 2,
            identity: PoolIdentityV1 {
                pool: self.master_key.to_bytes(),
                asset_mint: self.asset_mint.to_bytes(),
                token_program: self.token_prog.to_bytes(),
                deployment_domain: DOMAIN,
                asset_id: self.asset_id,
            },
            verifier_policy: VerifierPolicyV1 {
                registry_program: REGISTRY.to_bytes(),
                registry_authority: [0; 32],
                policy_binding: [7; 32],
                flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
                    | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
            },
            last_checkpoint_lane_sequences: [1; 8],
        }
    }

    fn default_ckpt(&self) -> PairForestCheckpoint24 {
        PairForestCheckpoint24 {
            master: self.master_key.to_bytes(),
            deployment_domain: DOMAIN,
            sequence: 1,
            global_root: self.global_root,
            lane_sequences: [1; 8],
            bump: self.ckpt_bump,
        }
    }

    fn default_lane(&self) -> PairForestLaneState24 {
        PairForestLaneState24 {
            master: self.master_key.to_bytes(),
            lane_id: self.output_lane,
            bump: self.lane_bump,
            tree: self.live_tree,
        }
    }

    fn default_reg_v2(&self) -> VerifierRegistryV2 {
        let loader = solana_program::bpf_loader_upgradeable::id();
        VerifierRegistryV2 {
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
        }
    }

    fn default_ent_v2(&self) -> VerifierRegistryEntryV2 {
        let loader = solana_program::bpf_loader_upgradeable::id();
        VerifierRegistryEntryV2 {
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
        }
    }

    fn default_reg_v1(&self) -> VerifierRegistryV1 {
        VerifierRegistryV1 {
            bump: self.reg_v1_bump,
            flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
            pool: self.master_key.to_bytes(),
            authority: [0; 32],
            policy_binding: [7; 32],
            generation: 1,
            minimum_activation_delay_slots: 1,
        }
    }

    fn default_ent_v1(&self) -> VerifierRegistryEntryV1 {
        VerifierRegistryEntryV1 {
            bump: self.ent_v1_bump,
            status: VerifierEntryStatusV1::Active,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
            pool: self.master_key.to_bytes(),
            verifier_program: VERIFIER.to_bytes(),
            profile_binding: PROFILE,
            release_binding: RELEASE,
            activation_slot: 0,
            retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
            policy_binding: [7; 32],
        }
    }
}

fn put(s: &mut LiteSVM, k: Pubkey, owner: Pubkey, data: Vec<u8>) -> Result<()> {
    s.set_account(addr(k), Account {
        lamports: 100_000_000_000,
        data,
        owner: addr(owner),
        executable: false,
        rent_epoch: 0,
    }).map_err(|e| anyhow!("{e:?}"))
}

fn new_world(
    fix: &Fixture,
    pool_elf: &[u8],
    verifier_elf: &[u8],
    noop_elf: &[u8],
    use_noop_spl_token: bool,
) -> Result<LiteSVM> {
    let mut s = LiteSVM::new().with_sigverify(true);
    let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    cb.compute_unit_limit = LIMIT as u64;
    cb.heap_size = 256 * 1024;
    s = s.with_compute_budget(cb);
    s.warp_to_slot(150);
    s.add_program(addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)), noop_elf).map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(POOL), pool_elf).map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(VERIFIER), verifier_elf).map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(OTHER_PROG), noop_elf).map_err(|e| anyhow!("{e:?}"))?;
    if use_noop_spl_token {
        s.add_program(addr(LEGACY_SPL_TOKEN_PROGRAM_ID), noop_elf).map_err(|e| anyhow!("{e:?}"))?;
    }

    put(&mut s, sim_payer(), Pubkey::default(), vec![])?;
    put(&mut s, fix.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&fix.default_master()).map_err(|e| anyhow!("{e:?}"))?.to_vec())?;
    put(&mut s, fix.ckpt_key, POOL, fix.default_ckpt().encode().to_vec())?;
    put(&mut s, fix.lane_key, POOL, fix.default_lane().encode().to_vec())?;
    put(&mut s, fix.page0_key, POOL, fix.page0_data.clone())?;
    put(&mut s, fix.page1_key, POOL, vec![0u8; ROOT_PAGE_24_ACCOUNT_BYTES])?;
    put(&mut s, fix.reg_v2_key, REGISTRY, encode_verifier_registry_v2(&fix.default_reg_v2()).map_err(|e| anyhow!("{e:?}"))?.to_vec())?;
    put(&mut s, fix.ent_v2_key, REGISTRY, encode_verifier_registry_entry_v2(&fix.default_ent_v2()).map_err(|e| anyhow!("{e:?}"))?.to_vec())?;
    put(&mut s, fix.reg_v1_key, REGISTRY, encode_verifier_registry_v1(&fix.default_reg_v1()).map_err(|e| anyhow!("{e:?}"))?.to_vec())?;
    put(&mut s, fix.ent_v1_key, REGISTRY, encode_verifier_registry_entry_v1(&fix.default_ent_v1()).map_err(|e| anyhow!("{e:?}"))?.to_vec())?;
    put(&mut s, PROOF_KEY, Pubkey::default(), fix.proof_acct_data.clone())?;
    put(&mut s, VCHECK, VERIFIER, vec![0u8; 1768])?;
    put(&mut s, EXTRA_KEY, Pubkey::default(), vec![])?;

    if fix.native {
        s.set_account(addr(fix.vault_key), Account {
            lamports: NATIVE_RENT_MIN + 1_000 * fix.unit + 3_000_017,
            data: vec![], owner: addr(POOL), executable: false, rent_epoch: 0,
        }).map_err(|e| anyhow!("{e:?}"))?;
        s.set_account(addr(PAYOUT), Account {
            lamports: NATIVE_RENT_MIN + 17 * fix.unit,
            data: vec![], owner: addr(Pubkey::default()), executable: false, rent_epoch: 0,
        }).map_err(|e| anyhow!("{e:?}"))?;
        s.set_account(addr(DEST), Account {
            lamports: NATIVE_RENT_MIN + 23 * fix.unit,
            data: vec![], owner: addr(Pubkey::default()), executable: false, rent_epoch: 0,
        }).map_err(|e| anyhow!("{e:?}"))?;
    } else {
        let mut mint_data = vec![0u8; 82];
        mint_data[36..44].copy_from_slice(&10_000_000u64.to_le_bytes());
        mint_data[44] = 6;
        mint_data[45] = 1;
        put(&mut s, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, mint_data)?;
        put(&mut s, fix.vault_key, LEGACY_SPL_TOKEN_PROGRAM_ID, token_account_data(MINT, fix.auth_key, 1_000 * fix.unit))?;
        put(&mut s, PAYOUT, LEGACY_SPL_TOKEN_PROGRAM_ID, token_account_data(MINT, sim_payer(), 17 * fix.unit))?;
        put(&mut s, DEST, LEGACY_SPL_TOKEN_PROGRAM_ID, token_account_data(MINT, sim_payer(), 23 * fix.unit))?;
        put(&mut s, fix.auth_key, Pubkey::default(), vec![])?;
    }
    Ok(s)
}

fn meta(k: Pubkey, w: bool) -> AccountMeta {
    if w { AccountMeta::new(addr(k), false) } else { AccountMeta::new_readonly(addr(k), false) }
}

fn default_adapter_ix(fix: &Fixture, v1_reg: bool) -> Result<Instruction> {
    let (rk, ek) = if v1_reg { (fix.reg_v1_key, fix.ent_v1_key) } else { (fix.reg_v2_key, fix.ent_v2_key) };
    Ok(Instruction {
        program_id: addr(VERIFIER),
        accounts: vec![
            meta(PROOF_KEY, false),
            meta(fix.master_key, false),
            meta(fix.ckpt_key, false),
            meta(fix.lane_key, false),
            meta(rk, false),
            meta(ek, false),
            meta(VCHECK, false),
        ],
        data: fix.req.encode().map_err(|_| anyhow!("req"))?.to_vec(),
    })
}

fn default_pool_ixs(fix: &Fixture, rollover: bool) -> Result<Vec<Instruction>> {
    let mut accounts = vec![
        meta(fix.master_key, false),
        meta(fix.ckpt_key, false),
        meta(fix.lane_key, true),
        meta(fix.page0_key, !rollover),
    ];
    if rollover {
        accounts.push(meta(fix.page1_key, true));
    }
    accounts.extend([
        meta(fix.marker_key, true),
        AccountMeta::new(addr(sim_payer()), true),
        meta(Pubkey::default(), false),
        meta(fix.reg_v2_key, false),
        meta(fix.ent_v2_key, false),
        meta(VERIFIER, false),
        meta(PROOF_KEY, false),
    ]);
    if fix.native {
        accounts.extend([meta(fix.vault_key, true), meta(DEST, true)]);
        if fix.fee > 0 {
            accounts.push(meta(PAYOUT, true));
        }
    } else {
        accounts.extend([
            meta(MINT, false),
            meta(fix.vault_key, true),
            meta(DEST, true),
            meta(fix.auth_key, false),
            meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false),
        ]);
        if fix.fee > 0 {
            accounts.push(meta(PAYOUT, true));
        }
    }
    accounts.push(meta(VCHECK, false));
    accounts.push(meta(solana_program::sysvar::instructions::ID, false));

    let mut ix_data = fix.req.encode().map_err(|_| anyhow!("req"))?.to_vec();
    let next_pb = if rollover { fix.page1_bump } else { 0u8 };
    let v_auth_b = if !fix.native { fix.vault_auth_bump } else { 0u8 };
    ix_data.extend_from_slice(&[fix.page0_bump, next_pb, fix.marker_bump, v_auth_b, fix.vault_bump]);
    let pool_ix = Instruction { program_id: addr(POOL), accounts, data: ix_data };
    let carrier_ix = Instruction {
        program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
        accounts: vec![AccountMeta::new_readonly(addr(sim_payer()), true)],
        data: fix.carrier_data.clone(),
    };
    Ok(vec![carrier_ix, pool_ix])
}

fn send_signed(s: &mut LiteSVM, ixs: &[Instruction]) -> Result<u64, String> {
    let config = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(LIMIT)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let msg = VersionedMessage::V1(
        v1::Message::try_compile_with_config(&addr(sim_payer()), ixs, s.latest_blockhash(), config)
            .map_err(|e| format!("compile: {e:?}"))?,
    );
    let tx = VersionedTransaction::try_new(msg, &[signer()]).map_err(|e| format!("sign: {e:?}"))?;
    s.send_transaction(tx)
        .map(|m| m.compute_units_consumed)
        .map_err(|e| format!("{e:?}"))
}

fn protected_keys(fix: &Fixture) -> Vec<Pubkey> {
    vec![
        fix.master_key, fix.ckpt_key, fix.lane_key, fix.page0_key, fix.page1_key,
        fix.marker_key, fix.vault_key, PAYOUT, DEST,
    ]
}

fn snap(s: &LiteSVM, keys: &[Pubkey]) -> Vec<Option<Account>> {
    keys.iter().map(|k| s.get_account(&addr(*k))).collect()
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build required");
    let args: Vec<String> = std::env::args().collect();
    ensure!(args.len() >= 5, "usage: f5h_negative <pool.so> <verifier.so> <noop.so> <out.json>");
    let pool_elf = fs::read(&args[1])?;
    let verifier_elf = fs::read(&args[2])?;
    let noop_elf = fs::read(&args[3])?;
    let out_path = Path::new(&args[4]);
    let cache_dir = out_path.parent().unwrap_or(Path::new(".")).join("f5h-neg-cache");

    // 4 fixtures: SPL standard (5 leaves), SOL standard (5 leaves), SPL genesis (0 leaves), SPL rollover (127 leaves)
    let fix_spl = Fixture::build(&cache_dir, false, 37, 5, 0x24_00_01_37, "spl5")?;
    let fix_sol = Fixture::build(&cache_dir, true, 37, 5, 0x24_01_01_37, "sol5")?;
    let fix_gen = Fixture::build(&cache_dir, false, 37, 0, 0x24_00_02_00, "gen0")?;
    let fix_rol = Fixture::build(&cache_dir, false, 37, 127, 0x24_00_02_7f, "rol127")?;

    let mut records: Vec<serde_json::Value> = Vec::new();
    let mut record = |name: &str, expect_ok: bool, res: Result<u64, String>, unchanged: bool| -> Result<()> {
        if expect_ok {
            let cu = res.map_err(|e| anyhow!("{name}: expected Ok, got Err({e})"))?;
            println!("  PASS [positive] {name}: CU={cu}");
            records.push(serde_json::json!({"test": name, "expect": "accept", "passed": true, "cu": cu}));
        } else {
            match res {
                Ok(cu) => return Err(anyhow!("{name}: expected Err, unexpectedly accepted with CU={cu}")),
                Err(err) => {
                    ensure!(unchanged, "{name}: rejected tx mutated protected account!");
                    println!("  PASS [negative] {name}: rejected (state unchanged)");
                    records.push(serde_json::json!({"test": name, "expect": "reject", "passed": true, "state_unchanged": true, "error": err}));
                }
            }
        }
        Ok(())
    };

    // Helper for adapter negative tests
    let mut run_adapter = |name: &str, expect_ok: bool, v1_reg: bool, mutate_world: &dyn Fn(&mut LiteSVM, &Fixture) -> Result<()>, mutate_ix: &dyn Fn(&mut Instruction, &Fixture)| -> Result<()> {
        let mut s = new_world(&fix_spl, &pool_elf, &verifier_elf, &noop_elf, false)?;
        mutate_world(&mut s, &fix_spl)?;
        let mut ix = default_adapter_ix(&fix_spl, v1_reg)?;
        mutate_ix(&mut ix, &fix_spl);
        let keys = protected_keys(&fix_spl);
        let before = snap(&s, &keys);
        let res = send_signed(&mut s, &[ix]);
        let unchanged = snap(&s, &keys) == before;
        record(name, expect_ok, res, unchanged)
    };

    // ===== A. Direct Verifier Adapter (`r1_pool_adapter_w24.rs`) tests =====
    run_adapter("adapter_baseline_v2_ok", true, false, &|_, _| Ok(()), &|_, _| {})?;
    run_adapter("adapter_short_accounts", false, false, &|_, _| Ok(()), &|ix, _| { ix.accounts.pop(); })?;
    run_adapter("adapter_trailing_account", false, false, &|_, _| Ok(()), &|ix, _| { ix.accounts.push(meta(EXTRA_KEY, false)); })?;
    run_adapter("adapter_duplicate_accounts", false, false, &|_, _| Ok(()), &|ix, f| { ix.accounts[5] = meta(f.reg_v2_key, false); })?;
    run_adapter("adapter_master_writable", false, false, &|_, _| Ok(()), &|ix, _| { ix.accounts[1].is_writable = true; })?;
    run_adapter("adapter_vcheck_wrong_len", false, false, &|s, _| put(s, VCHECK, VERIFIER, vec![0u8; 1767]), &|_, _| {})?;
    run_adapter("adapter_wrong_asset_id", false, false, &|s, f| {
        let mut m = f.default_master();
        m.identity.asset_id = M31(78);
        put(s, f.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_wrong_deployment_domain", false, false, &|s, f| {
        let mut m = f.default_master();
        m.identity.deployment_domain = [0x66; 32];
        put(s, f.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_ckpt_wrong_deployment_domain", false, false, &|s, f| {
        let mut c = f.default_ckpt();
        c.deployment_domain = [0x66; 32];
        put(s, f.ckpt_key, POOL, c.encode().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_wrong_anchor_sequence", false, false, &|_, _| Ok(()), &|ix, f| {
        let mut r = f.req;
        r.checkpoint_sequence = 2;
        ix.data = r.encode().unwrap().to_vec();
    })?;
    run_adapter("adapter_wrong_master_identity_pool", false, false, &|s, f| {
        let mut m = f.default_master();
        m.identity.pool = EXTRA_KEY.to_bytes();
        put(s, f.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_incomplete_lane_mask", false, false, &|s, f| {
        let mut m = f.default_master();
        m.initialized_lane_mask = 0x7F;
        put(s, f.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_bad_master_pda_bump", false, false, &|s, f| {
        let mut m = f.default_master();
        m.bump = m.bump.wrapping_sub(1);
        put(s, f.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_bad_ckpt_pda_bump", false, false, &|s, f| {
        let mut c = f.default_ckpt();
        c.bump = c.bump.wrapping_sub(1);
        put(s, f.ckpt_key, POOL, c.encode().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_bad_lane_pda_bump", false, false, &|s, f| {
        let mut l = f.default_lane();
        l.bump = l.bump.wrapping_sub(1);
        put(s, f.lane_key, POOL, l.encode().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_registry_paused_v2", false, false, &|s, f| {
        let mut r = f.default_reg_v2();
        r.flags |= POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED;
        put(s, f.reg_v2_key, REGISTRY, encode_verifier_registry_v2(&r).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_registry_not_immutable_v2", false, false, &|s, f| {
        let mut r = f.default_reg_v2();
        r.flags &= !POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE;
        r.authority = EXTRA_KEY.to_bytes();
        put(s, f.reg_v2_key, REGISTRY, encode_verifier_registry_v2(&r).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_registry_wrong_pool_v2", false, false, &|s, f| {
        let mut r = f.default_reg_v2();
        r.pool = EXTRA_KEY.to_bytes();
        put(s, f.reg_v2_key, REGISTRY, encode_verifier_registry_v2(&r).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_entry_wrong_statement_version_v2", false, false, &|s, f| {
        let mut e = f.default_ent_v2();
        e.statement_version = 99;
        put(s, f.ent_v2_key, REGISTRY, encode_verifier_registry_entry_v2(&e).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_entry_wrong_policy_binding_v2", false, false, &|s, f| {
        let mut e = f.default_ent_v2();
        e.policy_binding = [0x99; 32];
        put(s, f.ent_v2_key, REGISTRY, encode_verifier_registry_entry_v2(&e).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_entry_not_active_slot_v2", false, false, &|s, f| {
        let mut e = f.default_ent_v2();
        e.activation_slot = 999;
        put(s, f.ent_v2_key, REGISTRY, encode_verifier_registry_entry_v2(&e).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_entry_retired_slot_v2", false, false, &|s, f| {
        let mut e = f.default_ent_v2();
        e.retirement_slot = 100;
        put(s, f.ent_v2_key, REGISTRY, encode_verifier_registry_entry_v2(&e).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_v1_flag_clear_paused_rejected", false, true, &|s, f| {
        let mut m = f.default_master();
        m.verifier_policy.flags = POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY;
        put(s, f.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec())?;
        let mut r = f.default_reg_v1();
        r.flags |= POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED;
        put(s, f.reg_v1_key, REGISTRY, encode_verifier_registry_v1(&r).unwrap().to_vec())
    }, &|_, _| {})?;
    run_adapter("adapter_v1_flag_clear_valid_ok", true, true, &|s, f| {
        let mut m = f.default_master();
        m.verifier_policy.flags = POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY;
        put(s, f.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec())
    }, &|_, _| {})?;

    // ===== A2. REVIEW-BINCU.md §5 items 1-3: opt5 adapter capacity/sequence, afterstate decode bijection, CanonicalPublicSlices & padding =====
    // Item 1a: live_seq >= PAIR_CAPACITY_24 (r1_pool_adapter_w24.rs:441)
    run_adapter("adapter_live_seq_at_capacity", false, false, &|s, f| {
        let mut l = f.default_lane();
        l.tree = IncrementalMerkleTree24 {
            next_leaf_index: PAIR_CAPACITY_24,
            root: PAIR_EMPTY_ROOTS_24[20],
            frontier: core::array::from_fn(|i| PAIR_EMPTY_ROOTS_24[i]),
        };
        assert!(l.tree.validate().is_ok());
        put(s, f.lane_key, POOL, l.encode().to_vec())
    }, &|_, _| {})?;
    // Item 1b: live_seq + 1 != afterstate.next_pair_index (+2 jump, r1_pool_adapter_w24.rs:441)
    run_adapter("adapter_afterstate_seq_mismatch_plus2", false, false, &|s, f| {
        let d1 = [M31(1); 10];
        let d2 = [M31(2); 10];
        let t6 = f.live_tree.append_one(d1).unwrap().0;
        let t7 = t6.append_one(d2).unwrap().0;
        assert_eq!(t7.next_leaf_index, f.live_tree.next_leaf_index + 2);
        let mut p = f.proof_acct_data.clone();
        p[..TREE_STATE_24_BYTES].copy_from_slice(&t7.encode());
        put(s, PROOF_KEY, Pubkey::default(), p)
    }, &|_, _| {})?;
    // Item 1c: live_seq + 1 != afterstate.next_pair_index (same index, r1_pool_adapter_w24.rs:441)
    run_adapter("adapter_afterstate_seq_mismatch_same", false, false, &|s, f| {
        let mut p = f.proof_acct_data.clone();
        p[..TREE_STATE_24_BYTES].copy_from_slice(&f.live_tree.encode());
        put(s, PROOF_KEY, Pubkey::default(), p)
    }, &|_, _| {})?;
    // Item 2a: bad proof_data.len() short (r1_pool_adapter_w24.rs:414)
    run_adapter("adapter_proof_data_short_len", false, false, &|s, f| {
        let mut p = f.proof_acct_data.clone();
        p.pop();
        put(s, PROOF_KEY, Pubkey::default(), p)
    }, &|_, _| {})?;
    // Item 2b: bad proof_data.len() long (r1_pool_adapter_w24.rs:414)
    run_adapter("adapter_proof_data_long_len", false, false, &|s, f| {
        let mut p = f.proof_acct_data.clone();
        p.push(0u8);
        put(s, PROOF_KEY, Pubkey::default(), p)
    }, &|_, _| {})?;
    // Item 2c: wrong variant byte proof_data[TREE_STATE_24_BYTES + 8] (r1_pool_adapter_w24.rs:415)
    run_adapter("adapter_proof_wrong_variant_byte", false, false, &|s, f| {
        let mut p = f.proof_acct_data.clone();
        p[TREE_STATE_24_BYTES + 8] ^= 1;
        put(s, PROOF_KEY, Pubkey::default(), p)
    }, &|_, _| {})?;
    // Item 2d: non-canonical >= p limb in afterstate root (r1_pool_adapter_w24.rs:421)
    run_adapter("adapter_afterstate_noncanonical_limb", false, false, &|s, f| {
        let mut p = f.proof_acct_data.clone();
        p[8..12].copy_from_slice(&P.to_le_bytes());
        put(s, PROOF_KEY, Pubkey::default(), p)
    }, &|_, _| {})?;
    // Item 2e: nonzero unused frontier slot in afterstate (next_pair_index=6=0b110 -> bit 0 clear, r1_pool_adapter_w24.rs:421)
    run_adapter("adapter_afterstate_nonzero_unused_frontier", false, false, &|s, f| {
        let mut p = f.proof_acct_data.clone();
        assert_eq!(u64::from_le_bytes(p[0..8].try_into().unwrap()) & 1, 0);
        p[48..52].copy_from_slice(&1u32.to_le_bytes());
        put(s, PROOF_KEY, Pubkey::default(), p)
    }, &|_, _| {})?;
    // Item 3a: CanonicalPublicSlices delivery_digest mismatch reaching verify_unobserved_with_slices (r1_pool_adapter_w24.rs:572-591)
    run_adapter("adapter_canonical_slices_delivery_digest_mismatch", false, false, &|_, _| Ok(()), &|ix, f| {
        let mut r = f.req;
        if let PaymentPublic24::Withdrawal(ref mut w) = r.payment {
            w.delivery_digest[0] ^= 1;
        }
        ix.data = r.encode().unwrap().to_vec();
    })?;
    // Item 3b: CanonicalPublicSlices change_commitment mismatch reaching verify_unobserved_with_slices (r1_pool_adapter_w24.rs:572-591)
    run_adapter("adapter_canonical_slices_change_commitment_mismatch", false, false, &|_, _| Ok(()), &|ix, f| {
        let mut r = f.req;
        if let PaymentPublic24::Withdrawal(ref mut w) = r.payment {
            let v = w.change_commitment[0].0;
            w.change_commitment[0] = M31(if v + 1 < P { v + 1 } else { 0 });
        }
        ix.data = r.encode().unwrap().to_vec();
    })?;
    // Item 3c: nonzero PaymentPublic24 withdrawal padding [200..204] (f5w24_types.rs:455, r1_pool_adapter_w24.rs:515)
    run_adapter("adapter_payment_nonzero_pad_200", false, false, &|_, _| Ok(()), &|ix, _| {
        ix.data[113 + 200] = 1;
    })?;
    // Item 3d: nonzero PaymentPublic24 trailing padding [312..316] (f5w24_types.rs:421, r1_pool_adapter_w24.rs:515)
    run_adapter("adapter_payment_nonzero_pad_312", false, false, &|_, _| Ok(()), &|ix, _| {
        ix.data[113 + 312] = 1;
    })?;

    // Helper for Pool settlement negative tests
    let mut run_pool = |name: &str, fix: &Fixture, expect_ok: bool, rollover: bool, noop_spl: bool, mutate_world: &dyn Fn(&mut LiteSVM, &Fixture) -> Result<()>, mutate_ixs: &dyn Fn(&mut Vec<Instruction>, &Fixture)| -> Result<LiteSVM> {
        let mut s = new_world(fix, &pool_elf, &verifier_elf, &noop_elf, noop_spl)?;
        mutate_world(&mut s, fix)?;
        let mut ixs = default_pool_ixs(fix, rollover)?;
        mutate_ixs(&mut ixs, fix);
        let keys = protected_keys(fix);
        let before = snap(&s, &keys);
        let res = send_signed(&mut s, &ixs);
        let unchanged = snap(&s, &keys) == before;
        record(name, expect_ok, res, unchanged)?;
        Ok(s)
    };

    // ===== B. Pool Settlement (`pair_forest_w24.rs`) tests =====
    run_pool("pool_spl_baseline_ok", &fix_spl, true, false, false, &|_, _| Ok(()), &|_, _| {})?;
    run_pool("pool_canonical_slices_change_commitment_mismatch", &fix_spl, false, false, false, &|_, _| Ok(()), &|ixs, f| {
        let mut r = f.req;
        if let PaymentPublic24::Withdrawal(ref mut w) = r.payment {
            let v = w.change_commitment[0].0;
            w.change_commitment[0] = M31(if v + 1 < P { v + 1 } else { 0 });
        }
        let tail = ixs[1].data[r.encode().unwrap().len()..].to_vec();
        let mut d = r.encode().unwrap().to_vec();
        d.extend_from_slice(&tail);
        ixs[1].data = d;
    })?;
    run_pool("pool_wrong_asset_id", &fix_spl, false, false, false, &|s, f| {
        let mut m = f.default_master();
        m.identity.asset_id = M31(78);
        put(s, f.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec())
    }, &|_, _| {})?;
    run_pool("pool_wrong_deployment_domain", &fix_spl, false, false, false, &|s, f| {
        let mut m = f.default_master();
        m.identity.deployment_domain = [0x66; 32];
        put(s, f.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec())
    }, &|_, _| {})?;
    run_pool("pool_wrong_anchor_sequence", &fix_spl, false, false, false, &|_, _| Ok(()), &|ixs, f| {
        let mut r = f.req;
        r.checkpoint_sequence = 2;
        let tail = ixs[1].data[r.encode().unwrap().len()..].to_vec();
        let mut d = r.encode().unwrap().to_vec();
        d.extend_from_slice(&tail);
        ixs[1].data = d;
    })?;
    run_pool("pool_wrong_master_identity_pool", &fix_spl, false, false, false, &|s, f| {
        let mut m = f.default_master();
        m.identity.pool = EXTRA_KEY.to_bytes();
        put(s, f.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec())
    }, &|_, _| {})?;
    run_pool("pool_uninitialized_lane_mask", &fix_spl, false, false, false, &|s, f| {
        let mut m = f.default_master();
        m.initialized_lane_mask &= !(1u8 << f.output_lane);
        put(s, f.master_key, POOL, encode_pool_v1_pair_forest_master_v1(&m).unwrap().to_vec())
    }, &|_, _| {})?;
    run_pool("pool_bad_system_program_id", &fix_spl, false, false, false, &|_, _| Ok(()), &|ixs, _| {
        ixs[1].accounts[6] = meta(OTHER_PROG, false);
    })?;
    run_pool("pool_bad_marker_owner", &fix_spl, false, false, false, &|s, f| {
        put(s, f.marker_key, OTHER_PROG, vec![])
    }, &|_, _| {})?;
    run_pool("pool_marker_malformed_program_owned", &fix_spl, false, false, false, &|s, f| {
        put(s, f.marker_key, POOL, vec![0xAB; 48])
    }, &|_, _| {})?;
    run_pool("pool_marker_prefunded_succeeds", &fix_spl, true, false, false, &|s, f| {
        s.set_account(addr(f.marker_key), Account {
            lamports: 5_000,
            data: vec![],
            owner: addr(Pubkey::default()),
            executable: false,
            rent_epoch: 0,
        }).map_err(|e| anyhow!("{e:?}"))
    }, &|_, _| {})?;
    run_pool("pool_short_accounts_no_panic", &fix_spl, false, false, false, &|_, _| Ok(()), &|ixs, _| {
        ixs[1].accounts.pop();
    })?;
    run_pool("pool_trailing_account_rejected", &fix_spl, false, false, false, &|_, _| Ok(()), &|ixs, _| {
        ixs[1].accounts.push(meta(EXTRA_KEY, false));
    })?;
    run_pool("pool_duplicate_account_rejected", &fix_spl, false, false, false, &|_, _| Ok(()), &|ixs, f| {
        // Duplicate PAYOUT into DEST slot (same account count, fails require_unique_accounts)
        ixs[1].accounts[16] = meta(DEST, true);
        let _ = f;
    })?;
    run_pool("pool_native_vault_below_rent", &fix_sol, false, false, false, &|s, f| {
        // Exact withdrawal + fee = (250 + 37) * 1_000_000; leave rent_min - 1 after debit!
        s.set_account(addr(f.vault_key), Account {
            lamports: NATIVE_RENT_MIN - 1 + (250 + 37) * f.unit,
            data: vec![], owner: addr(POOL), executable: false, rent_epoch: 0,
        }).map_err(|e| anyhow!("{e:?}"))
    }, &|_, _| {})?;
    run_pool("pool_spl_mint_wrong_owner", &fix_spl, false, false, false, &|s, _| {
        let mut mint_data = vec![0u8; 82];
        mint_data[36..44].copy_from_slice(&10_000_000u64.to_le_bytes());
        mint_data[44] = 6;
        mint_data[45] = 1;
        put(s, MINT, OTHER_PROG, mint_data)
    }, &|_, _| {})?;
    run_pool("pool_spl_mint_uninitialized", &fix_spl, false, false, false, &|s, _| {
        let mut mint_data = vec![0u8; 82];
        mint_data[36..44].copy_from_slice(&10_000_000u64.to_le_bytes());
        mint_data[44] = 6;
        mint_data[45] = 0; // uninitialized!
        put(s, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, mint_data)
    }, &|_, _| {})?;
    run_pool("pool_spl_post_cpi_delta_mismatch", &fix_spl, false, false, true, &|_, _| Ok(()), &|_, _| {})?;
    run_pool("pool_root_page_wrong_filled", &fix_spl, false, false, false, &|s, f| {
        let mut p = f.page0_data.clone();
        p[56..58].copy_from_slice(&5u16.to_le_bytes()); // should be 6
        put(s, f.page0_key, POOL, p)
    }, &|_, _| {})?;
    run_pool("pool_root_page_wrong_retained_root", &fix_spl, false, false, false, &|s, f| {
        let mut p = f.page0_data.clone();
        p[ROOT_PAGE_24_HEADER_BYTES + 5 * 40] ^= 1;
        put(s, f.page0_key, POOL, p)
    }, &|_, _| {})?;
    run_pool("pool_root_page_nonzero_unused_tail", &fix_spl, false, false, false, &|s, f| {
        let mut p = f.page0_data.clone();
        p[ROOT_PAGE_24_ACCOUNT_BYTES - 1] = 1;
        put(s, f.page0_key, POOL, p)
    }, &|_, _| {})?;

    // ===== C. Root-history Genesis (0 -> 1) and Rollover (127 -> 128, page 0 -> page 1) =====
    let s_gen = run_pool("pool_root_page_genesis_ok", &fix_gen, true, false, false, &|_, _| Ok(()), &|_, _| {})?;
    {
        let p0 = s_gen.get_account(&addr(fix_gen.page0_key)).unwrap().data;
        ensure!(&p0[..4] == &ROOT_PAGE_24_MAGIC);
        ensure!(u16::from_le_bytes(p0[56..58].try_into().unwrap()) == 2);
        ensure!(&p0[ROOT_PAGE_24_HEADER_BYTES..ROOT_PAGE_24_HEADER_BYTES + 40] == &encode_digest24_canonical(&PAIR_EMPTY_ROOTS_24[20]));
        ensure!(&p0[ROOT_PAGE_24_HEADER_BYTES + 40..ROOT_PAGE_24_HEADER_BYTES + 80] == &encode_digest24_canonical(&fix_gen.stmt.transition.candidate_afterstate.next_root));
    }

    run_pool("pool_rollover_missing_next_page", &fix_rol, false, false, false, &|_, _| Ok(()), &|_, _| {})?;
    run_pool("pool_rollover_nonzero_next_page", &fix_rol, false, true, false, &|s, f| {
        let mut p1 = vec![0u8; ROOT_PAGE_24_ACCOUNT_BYTES];
        p1[100] = 1;
        put(s, f.page1_key, POOL, p1)
    }, &|_, _| {})?;
    let s_rol = run_pool("pool_rollover_boundary_ok", &fix_rol, true, true, false, &|_, _| Ok(()), &|_, _| {})?;
    {
        let p0 = s_rol.get_account(&addr(fix_rol.page0_key)).unwrap().data;
        ensure!(u16::from_le_bytes(p0[56..58].try_into().unwrap()) == ROOT_PAGE_24_CAPACITY as u16);
        ensure!(p0 == fix_rol.page0_data, "rollover unexpectedly modified page 0!");
        let p1 = s_rol.get_account(&addr(fix_rol.page1_key)).unwrap().data;
        ensure!(&p1[..4] == &ROOT_PAGE_24_MAGIC);
        ensure!(u64::from_le_bytes(p1[40..48].try_into().unwrap()) == 1, "page1 page_number != 1");
        ensure!(u64::from_le_bytes(p1[48..56].try_into().unwrap()) == 128, "page1 first_sequence != 128");
        ensure!(u16::from_le_bytes(p1[56..58].try_into().unwrap()) == 1, "page1 filled != 1");
        ensure!(&p1[ROOT_PAGE_24_HEADER_BYTES..ROOT_PAGE_24_HEADER_BYTES + 40] == &encode_digest24_canonical(&fix_rol.stmt.transition.candidate_afterstate.next_root));
        ensure!(p1[ROOT_PAGE_24_HEADER_BYTES + 40..].iter().all(|&b| b == 0));
        let lane_after = PairForestLaneState24::decode(&s_rol.get_account(&addr(fix_rol.lane_key)).unwrap().data).map_err(|_| anyhow!("lane"))?;
        ensure!(lane_after.tree.next_leaf_index == 128);
    }

    let total = records.len();
    println!("ALL {total} NEGATIVE AND ROLLOVER LITESVM TESTS PASSED.");
    let out = serde_json::json!({
        "pool_elf_sha256": sha_hex(&pool_elf),
        "verifier_elf_sha256": sha_hex(&verifier_elf),
        "total_tests": total,
        "all_passed": true,
        "tests": records,
    });
    fs::write(out_path, serde_json::to_string_pretty(&out)? + "\n")?;
    Ok(())
}
