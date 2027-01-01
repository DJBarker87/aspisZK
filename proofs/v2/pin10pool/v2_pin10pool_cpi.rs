//! Signed LiteSVM CPI test suite for V2-PIN-10-POOL:
//! - `AS2L` via CPI (`invoke_signed` multisig PDA authority and `invoke` forwarded authority)
//! - `AS2L` negative tests via CPI (unsigned, wrong signer, revoked authority, fake ProgramData,
//!   wrong limits PDA, malformed data), checking exact error codes and zero state change
//! - Pool CPI-gate negative tests confirming every OTHER instruction (`AS2I`, `AS2D`, `AS2C`,
//!   `ASQ2` with a real proof, unknown/short/empty magic) is rejected via CPI with
//!   `PoolV1ProgramError::CpiInvocationForbidden` (`0x4153_2036`) while the exact same
//!   `AS2I`/`AS2D`/`AS2C`/`ASQ2` instructions succeed at top level.
//!
//! Usage:
//!   v2_pin10pool_cpi <aspis_pool.so> <aspis_cpi_caller.so> <verifier.so> <spl_noop.so> <out.json> [cache_dir]

use anyhow::{anyhow, ensure, Result};
use aspis_core::digest::LegacyHashFn;
use aspis_core::field::M31;
use aspis_pool::pair_forest_w24::{
    encode_pair_forest_checkpoint_w24_instruction, encode_pair_forest_deposit_w24_instruction,
    encode_pair_forest_initialize_w24_instruction,
    pool_v1_pair_forest_nullifier_marker_24_address,
};
use aspis_pool::*;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::{f5w24_one_tx, f5w24_prover, transport::Variant};
use aspis_statement::pool_v1::f5w24_trace::build_withdrawal_trace_24;
use aspis_statement::pool_v1::f5w24_types::{
    expiry_slot_after_24, pair_forest_output_lane_24, OutputNoteWitness24, PairForestCheckpoint24,
    PairForestLaneState24, PairForestTerminalRequest24, PairInputNoteWitness24, PairLeafWitness24,
    PairLiveSnapshot24, WithdrawalPublic24, DEFAULT_EXPIRY_WINDOW_SLOTS_24,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    derive_auth_key_24, derive_deposit_salt_24, derive_nullifier_24, derive_output_salts_24,
    encode_digest24_canonical, merkle_node_compress_24, note_commitment_24,
    pair_forest_global_root_24, split_owner, Digest24, PAIR_EMPTY_ROOTS_24,
};
use litesvm::LiteSVM;
use sha2::{Digest as _, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{v1, VersionedMessage};
use solana_program::pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::fs;
use std::path::Path;

const POOL: Pubkey = Pubkey::new_from_array([0x41; 32]);
const CPI_CALLER: Pubkey = Pubkey::new_from_array([0x43; 32]);
const REGISTRY: Pubkey = Pubkey::new_from_array([0x44; 32]);
const VERIFIER: Pubkey = Pubkey::new_from_array([0x46; 32]);
const VCHECK: Pubkey = Pubkey::new_from_array([0x47; 32]);
const PROOF_KEY: Pubkey = Pubkey::new_from_array([0x48; 32]);
const MINT_241: Pubkey = Pubkey::new_from_array([
    0x72, 0xfa, 0x00, 0x00, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42,
    0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42,
]);
const SRC_TOKEN: Pubkey = Pubkey::new_from_array([0x51; 32]);
const EXTRA_KEY: Pubkey = Pubkey::new_from_array([0x52; 32]);
const FAKE_PD_LOADER: Pubkey = Pubkey::new_from_array([0x53; 32]);
const FAKE_PD_SYSTEM: Pubkey = Pubkey::new_from_array([0x54; 32]);
const PAYOUT: Pubkey = Pubkey::new_from_array([9; 32]);
const DEST: Pubkey = Pubkey::new_from_array([6; 32]);
const DOMAIN: [u8; 32] = [0x55; 32];
const POLICY: [u8; 32] = [7; 32];
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);
const STRICT_LIMIT: u32 = 1_299_999;

const LIMITS_SEED: &[u8] = b"aspis-deposit-limits";
const MULTISIG_AUTH_SEED: &[u8] = b"multisig-auth";

const E_CPI_FORBIDDEN: u32 = 0x4153_2036;
const E_PAUSED: u32 = 0x4153_2040;
const E_ABOVE: u32 = 0x4153_2041;
const E_LIMITS_ACCT: u32 = 0x4153_2043;
const E_AUTH: u32 = 0x4153_2044;
const E_REVOKED: u32 = 0x4153_2045;

const PROFILE: [u8; 32] = [
    0xac, 0x15, 0x44, 0xc2, 0xba, 0x5e, 0x98, 0x3b, 0x8b, 0x99, 0x3f, 0x7e, 0x57, 0xb6, 0x2d, 0x09,
    0xf1, 0x27, 0x2d, 0x55, 0x6a, 0x2b, 0xd2, 0x93, 0x54, 0x66, 0x49, 0xc5, 0xa7, 0x6c, 0x8a, 0x6f,
];
const RELEASE: [u8; 32] = [
    0x9b, 0x22, 0xe0, 0xff, 0x66, 0x40, 0xd8, 0x78, 0x85, 0xa7, 0x1f, 0x93, 0x9e, 0xaa, 0x5e, 0xc0,
    0x42, 0x3a, 0x3d, 0x38, 0x9f, 0x8f, 0x8e, 0x51, 0x4a, 0xb8, 0xd5, 0x9c, 0xed, 0x62, 0xb6, 0xf7,
];
const SK: [M31; 10] = [
    M31(958301060),
    M31(1227920729),
    M31(1528314896),
    M31(574979679),
    M31(1635473808),
    M31(1176158893),
    M31(948850427),
    M31(900180982),
    M31(1903647589),
    M31(1258665564),
];

fn addr(p: Pubkey) -> Address {
    Address::new_from_array(p.to_bytes())
}

fn sha_hex(b: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(b).into();
    d.iter().map(|x| format!("{x:02x}")).collect()
}

fn sha_slices(slices: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for s in slices {
        h.update(s);
    }
    h.finalize().into()
}

fn meta(k: Pubkey, s: bool, w: bool) -> AccountMeta {
    if w {
        AccountMeta::new(addr(k), s)
    } else {
        AccountMeta::new_readonly(addr(k), s)
    }
}

fn limits_pda(master: &Pubkey) -> Pubkey {
    Pubkey::find_program_address(&[LIMITS_SEED, master.as_ref()], &POOL).0
}

fn programdata_for(prog: &Pubkey) -> Pubkey {
    Pubkey::find_program_address(&[prog.as_ref()], &solana_program::bpf_loader_upgradeable::id()).0
}

fn multisig_pda() -> (Pubkey, u8) {
    Pubkey::find_program_address(&[MULTISIG_AUTH_SEED], &CPI_CALLER)
}

fn set_programdata_authority(s: &mut LiteSVM, prog: &Pubkey, auth: Option<Pubkey>) {
    let k = addr(programdata_for(prog));
    let mut a = s.get_account(&k).expect("programdata");
    a.data[12] = auth.is_some() as u8;
    a.data[13..45].copy_from_slice(&auth.map(|p| p.to_bytes()).unwrap_or([0; 32]));
    s.set_account(k, a).unwrap();
}

fn put(s: &mut LiteSVM, k: Pubkey, owner: Pubkey, lamports: u64, data: Vec<u8>) {
    s.set_account(
        addr(k),
        Account {
            lamports,
            data,
            owner: addr(owner),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
}

fn mint_data(decimals: u8) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[36..44].copy_from_slice(&100_000_000_000u64.to_le_bytes());
    d[44] = decimals;
    d[45] = 1;
    d
}

fn token_acct_data(mint: Pubkey, auth: Pubkey, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(auth.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

fn as2l_data(paused: bool, max_dep: u64, max_tot: u64) -> Vec<u8> {
    let mut data = vec![0u8; 24];
    data[0..4].copy_from_slice(b"AS2L");
    data[4] = 1;
    data[5] = paused as u8;
    data[8..16].copy_from_slice(&max_dep.to_le_bytes());
    data[16..24].copy_from_slice(&max_tot.to_le_bytes());
    data
}

fn as2l_inner(
    master: Pubkey,
    auth: Pubkey,
    auth_signer: bool,
    paused: bool,
    max_dep: u64,
    max_tot: u64,
) -> Instruction {
    Instruction {
        program_id: addr(POOL),
        accounts: vec![
            meta(master, false, false),
            meta(limits_pda(&master), false, true),
            meta(auth, auth_signer, true),
            meta(programdata_for(&POOL), false, false),
            meta(SYSTEM, false, false),
        ],
        data: as2l_data(paused, max_dep, max_tot),
    }
}

/// Wrap any Pool instruction `inner` into a call to `CPI_CALLER`.
/// - `mode = 0`: `invoke` forwarding signer flags from outer tx
/// - `mode = 1`: `invoke_signed` signing for `multisig_pda()` (marking that PDA non-signer in outer tx)
/// - `mode = 2`: `invoke` stripping all signer flags inside caller
fn wrap_cpi(inner: &Instruction, mode: u8, bump: u8) -> Instruction {
    let mut data = Vec::with_capacity(2 + inner.data.len());
    data.push(mode);
    if mode == 1 {
        data.push(bump);
    }
    data.extend_from_slice(&inner.data);

    let (pda, _) = multisig_pda();
    let mut accounts = Vec::with_capacity(1 + inner.accounts.len());
    accounts.push(meta(POOL, false, false));
    for m in &inner.accounts {
        let pk = Pubkey::new_from_array(m.pubkey.to_bytes());
        let outer_signer = if mode == 1 && pk == pda { false } else { m.is_signer };
        accounts.push(meta(pk, outer_signer, m.is_writable));
    }
    Instruction {
        program_id: addr(CPI_CALLER),
        accounts,
        data,
    }
}

fn send_signed_multi(
    s: &mut LiteSVM,
    signers: &[&Keypair],
    ixs: &[Instruction],
) -> Result<u64, String> {
    s.expire_blockhash();
    let cfg = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(STRICT_LIMIT)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let msg = VersionedMessage::V1(
        v1::Message::try_compile_with_config(&signers[0].pubkey(), ixs, s.latest_blockhash(), cfg)
            .map_err(|e| format!("{e:?}"))?,
    );
    let tx = VersionedTransaction::try_new(msg, signers).map_err(|e| format!("{e:?}"))?;
    s.send_transaction(tx)
        .map(|r| r.compute_units_consumed)
        .map_err(|e| format!("{e:?}"))
}

fn snapshot(s: &LiteSVM, keys: &[Pubkey]) -> Vec<(Pubkey, Option<Account>)> {
    keys.iter().map(|&k| (k, s.get_account(&addr(k)))).collect()
}

struct Log {
    rows: Vec<serde_json::Value>,
}
impl Log {
    fn new() -> Self {
        Self { rows: Vec::new() }
    }
    fn pos(&mut self, name: &str, cu: u64) {
        println!("  PASS [pos] {name}: {cu} CU");
        self.rows.push(serde_json::json!({
            "name": name, "kind": "positive", "cu": cu, "passed": true
        }));
    }
    #[allow(clippy::too_many_arguments)]
    fn neg(
        &mut self,
        name: &str,
        s: &mut LiteSVM,
        signers: &[&Keypair],
        ixs: &[Instruction],
        prot: &[Pubkey],
        want_code: Option<u32>,
        want_substr: Option<&str>,
    ) -> Result<()> {
        let before = snapshot(s, prot);
        let err = match send_signed_multi(s, signers, ixs) {
            Ok(cu) => return Err(anyhow!("{name}: unexpectedly succeeded ({cu} CU)")),
            Err(e) => e,
        };
        let after = snapshot(s, prot);
        ensure!(before == after, "{name}: protected account state mutated on failure!");
        ensure!(
            !err.contains("AlreadyProcessed"),
            "{name}: got AlreadyProcessed instead of program error: {err}"
        );
        if let Some(c) = want_code {
            ensure!(
                err.contains(&format!("Custom({c})")),
                "{name}: expected Custom({c:#x}), got {err}"
            );
        }
        if let Some(sub) = want_substr {
            ensure!(
                err.contains(sub),
                "{name}: expected substring {sub:?}, got {err}"
            );
        }
        println!(
            "  PASS [neg] {name}: rejected ({:?}), state unchanged",
            want_code.map(|c| format!("{c:#x}")).or_else(|| want_substr.map(|s| s.to_string()))
        );
        self.rows.push(serde_json::json!({
            "name": name,
            "kind": "negative",
            "expected_code": want_code.map(|c| format!("{c:#x}")),
            "expected_substr": want_substr,
            "state_unchanged": true,
            "passed": true,
        }));
        Ok(())
    }
}

fn make_svm(
    pool_elf: &[u8],
    caller_elf: &[u8],
    verifier_elf: &[u8],
    noop_elf: &[u8],
    payer: &Keypair,
) -> Result<LiteSVM> {
    let mut s = LiteSVM::new().with_sigverify(true);
    let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    cb.compute_unit_limit = STRICT_LIMIT as u64;
    cb.heap_size = 256 * 1024;
    s = s.with_compute_budget(cb);
    s.warp_to_slot(150);
    s.add_program(addr(POOL), pool_elf).map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(CPI_CALLER), caller_elf).map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(addr(VERIFIER), verifier_elf).map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(
        addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
        noop_elf,
    )
    .map_err(|e| anyhow!("{e:?}"))?;
    put(&mut s, Pubkey::new_from_array(payer.pubkey().to_bytes()), SYSTEM, 500_000_000_000, vec![]);
    Ok(s)
}

fn init_ix(native: bool, payer: Pubkey) -> Result<(Instruction, Pubkey, [Pubkey; 8], Pubkey, u8)> {
    let asset_mint = if native { NATIVE_SOL_ASSET_MINT } else { MINT_241 };
    let token_prog = if native { NATIVE_SOL_TOKEN_PROGRAM_ID } else { LEGACY_SPL_TOKEN_PROGRAM_ID };
    let asset_id = if native { M31(1) } else { M31(77) };
    let (master, _) = pool_v1_pair_forest_master_address(&POOL, &asset_mint);
    let lanes: [Pubkey; 8] = core::array::from_fn(|l| {
        pool_v1_pair_forest_lane_address(&POOL, &master, l as u8)
            .unwrap()
            .0
    });
    let (vault, vault_bump) = if native {
        pool_v1_native_vault_address(&POOL, &master)
    } else {
        pool_v1_vault_token_account_address(&POOL, &master)
    };
    let init = PoolInitializationV1 {
        asset_mint: asset_mint.to_bytes(),
        token_program: token_prog.to_bytes(),
        deployment_domain: DOMAIN,
        asset_id,
        verifier_policy: VerifierPolicyV1 {
            registry_program: REGISTRY.to_bytes(),
            registry_authority: [0; 32],
            policy_binding: POLICY,
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
                | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
        },
    };
    let data = encode_pair_forest_initialize_w24_instruction(&init)
        .map_err(|e| anyhow!("{e:?}"))?
        .to_vec();
    let mut accounts = vec![meta(master, false, true)];
    for l in lanes {
        accounts.push(meta(l, false, true));
    }
    if native {
        accounts.push(meta(vault, false, true));
    } else {
        accounts.push(meta(MINT_241, false, false));
        accounts.push(meta(vault, false, true));
        accounts.push(meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false));
    }
    accounts.push(meta(payer, true, true));
    accounts.push(meta(SYSTEM, false, false));
    Ok((Instruction { program_id: addr(POOL), accounts, data }, master, lanes, vault, vault_bump))
}

#[allow(clippy::too_many_arguments)]
fn deposit_ix(
    native: bool,
    master: Pubkey,
    lane: Pubkey,
    lane_id: u8,
    expected_seq: u64,
    amount: u32,
    owner: Digest24,
    vault: Pubkey,
    payer: Pubkey,
    dep_auth: Pubkey,
) -> Result<Instruction> {
    let (page0, _) = pool_v1_root_page_address(&POOL, &lane, 0);
    let data = encode_pair_forest_deposit_w24_instruction(&owner, amount, lane_id, expected_seq)?
        .to_vec();
    let mut accounts = vec![
        meta(master, false, false),
        meta(lane, false, true),
        meta(page0, false, true),
    ];
    if native {
        accounts.push(meta(payer, true, true));
        accounts.push(meta(vault, false, true));
        accounts.push(meta(SYSTEM, false, false));
    } else {
        accounts.push(meta(MINT_241, false, false));
        accounts.push(meta(SRC_TOKEN, false, true));
        accounts.push(meta(dep_auth, true, false));
        accounts.push(meta(vault, false, true));
        accounts.push(meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false));
        if expected_seq == 0 {
            accounts.push(meta(payer, true, true));
            accounts.push(meta(SYSTEM, false, false));
        }
    }
    // POOLCAP: limits PDA last and read-only.
    accounts.push(meta(limits_pda(&master), false, false));
    Ok(Instruction { program_id: addr(POOL), accounts, data })
}

fn ckpt_ix(master: Pubkey, lanes: [Pubkey; 8], seq: u64, payer: Pubkey) -> (Instruction, Pubkey) {
    let (ckpt, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master, seq);
    let mut accounts = vec![meta(master, false, true)];
    for l in lanes {
        accounts.push(meta(l, false, false));
    }
    accounts.push(meta(ckpt, false, true));
    accounts.push(meta(payer, true, true));
    accounts.push(meta(SYSTEM, false, false));
    let data = encode_pair_forest_checkpoint_w24_instruction().to_vec();
    (Instruction { program_id: addr(POOL), accounts, data }, ckpt)
}

fn make_carrier_payload(withdrawal: bool) -> (Vec<u8>, [u8; 32]) {
    let mut data = vec![0x33u8; 400];
    data[..4].copy_from_slice(&POOL_V1_DELIVERY_CARRIER_MAGIC);
    data[4] = POOL_V2_DELIVERY_CARRIER_VERSION;
    data[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] = if withdrawal { 2 } else { 1 };
    data[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] = 1;
    let digest = sha_slices(&[POOL_V1_DELIVERY_DIGEST_DOMAIN, &data[POOL_V2_DELIVERY_RANGE_START..]]);
    (data, digest)
}

fn compute_lane_merkle_siblings(leaves: &[Digest24], leaf_index: usize) -> [Digest24; 20] {
    let mut sibs = [PAIR_EMPTY_ROOTS_24[0]; 20];
    let mut cur: Vec<Digest24> = leaves.to_vec();
    let mut idx = leaf_index;
    for level in 0..20 {
        let sib_idx = idx ^ 1;
        sibs[level] = if sib_idx < cur.len() { cur[sib_idx] } else { PAIR_EMPTY_ROOTS_24[level] };
        let mut next = Vec::with_capacity((cur.len() + 1) / 2);
        let mut i = 0;
        while i < cur.len() {
            let l = cur[i];
            let r = if i + 1 < cur.len() { cur[i + 1] } else { PAIR_EMPTY_ROOTS_24[level] };
            next.push(merkle_node_compress_24(&l, &r));
            i += 2;
        }
        cur = next;
        idx >>= 1;
    }
    sibs
}

fn compute_super_root_siblings(lane_roots: &[Digest24; 8], lane_id: usize) -> [Digest24; 3] {
    let mut cur: Vec<Digest24> = lane_roots.to_vec();
    let mut idx = lane_id;
    let mut out = [[M31::ZERO; 10]; 3];
    for level in 0..3 {
        out[level] = cur[idx ^ 1];
        let mut next = Vec::with_capacity(cur.len() / 2);
        for pair in cur.chunks_exact(2) {
            next.push(merkle_node_compress_24(&pair[0], &pair[1]));
        }
        cur = next;
        idx >>= 1;
    }
    out
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build required");
    let args: Vec<String> = std::env::args().collect();
    ensure!(
        args.len() >= 6,
        "usage: v2_pin10pool_cpi <aspis_pool.so> <aspis_cpi_caller.so> <verifier.so> <spl_noop.so> <out.json> [cache_dir]"
    );
    let pool_elf = fs::read(&args[1])?;
    let caller_elf = fs::read(&args[2])?;
    let verifier_elf = fs::read(&args[3])?;
    let noop_elf = fs::read(&args[4])?;
    let out_path = Path::new(&args[5]);
    let cache_dir = args.get(6).map(Path::new);

    let payer = Keypair::new_from_array([91; 32]);
    let payer_pk = Pubkey::new_from_array(payer.pubkey().to_bytes());
    let dep_auth = Keypair::new_from_array([92; 32]);
    let dep_auth_pk = Pubkey::new_from_array(dep_auth.pubkey().to_bytes());
    let admin = Keypair::new_from_array([93; 32]);
    let admin_pk = Pubkey::new_from_array(admin.pubkey().to_bytes());
    let mallory = Keypair::new_from_array([95; 32]);
    let mallory_pk = Pubkey::new_from_array(mallory.pubkey().to_bytes());
    let (msig_pk, msig_bump) = multisig_pda();

    let (sol_init, sol_master, sol_lanes, sol_vault, sol_vault_bump) = init_ix(true, payer_pk)?;
    let (spl_init, spl_master, spl_lanes, spl_vault, _) = init_ix(false, payer_pk)?;
    let lim_sol = limits_pda(&sol_master);
    let lim_spl = limits_pda(&spl_master);

    let nk0: Digest24 = [
        M31(11), M31(22), M31(33), M31(44), M31(55), M31(66), M31(77), M31(88), M31(99), M31(111),
    ];
    let owner0 = split_owner(&derive_auth_key_24(&SK), &nk0);
    let sol_dep_1000 = deposit_ix(true, sol_master, sol_lanes[0], 0, 0, 1000, owner0, sol_vault, payer_pk, dep_auth_pk)?;
    let sol_dep_1001 = deposit_ix(true, sol_master, sol_lanes[0], 0, 0, 1001, owner0, sol_vault, payer_pk, dep_auth_pk)?;
    let spl_dep_1000 = deposit_ix(false, spl_master, spl_lanes[0], 0, 0, 1000, owner0, spl_vault, payer_pk, dep_auth_pk)?;
    let (sol_ckpt0, sol_ckpt0_key) = ckpt_ix(sol_master, sol_lanes, 0, payer_pk);
    let (spl_ckpt0, _) = ckpt_ix(spl_master, spl_lanes, 0, payer_pk);

    let mut sol_prot = vec![lim_sol, sol_master, sol_vault, programdata_for(&POOL)];
    sol_prot.extend(sol_lanes);
    let mut spl_prot = vec![lim_spl, spl_master, spl_vault, SRC_TOKEN];
    spl_prot.extend(spl_lanes);

    let mut log = Log::new();

    // ==================== 1. AS2L via CPI: multisig PDA authority (invoke_signed) ====================
    {
        let mut s = make_svm(&pool_elf, &caller_elf, &verifier_elf, &noop_elf, &payer)?;
        put(&mut s, msig_pk, SYSTEM, 10_000_000_000, vec![]);
        send_signed_multi(&mut s, &[&payer], &[sol_init.clone()]).map_err(|e| anyhow!("{e}"))?;
        set_programdata_authority(&mut s, &POOL, Some(msig_pk));

        let master_before = s.get_account(&addr(sol_master));
        let vault_before = s.get_account(&addr(sol_vault));
        let lanes_before: Vec<_> = sol_lanes.iter().map(|k| s.get_account(&addr(*k))).collect();

        // 1a. Create ASDL via CPI (paused = true, max_dep = 1_000_000_000, max_tot = 2_000_000_000)
        let inner = as2l_inner(sol_master, msig_pk, true, true, 1_000_000_000, 2_000_000_000);
        let cpi = wrap_cpi(&inner, 1, msig_bump);
        let cu = send_signed_multi(&mut s, &[&payer], &[cpi]).map_err(|e| anyhow!("as2l cpi create: {e}"))?;
        log.pos("cpi_as2l_multisig_pda_create_ok", cu);

        let lim_acct = s.get_account(&addr(lim_sol)).expect("limits created");
        ensure!(lim_acct.owner == addr(POOL) && lim_acct.data.len() == 64);
        ensure!(&lim_acct.data[0..4] == b"ASDL" && lim_acct.data[4] == 1 && lim_acct.data[6] == 1);
        ensure!(&lim_acct.data[8..40] == sol_master.as_ref());
        ensure!(u64::from_le_bytes(lim_acct.data[40..48].try_into().unwrap()) == 1_000_000_000);
        ensure!(u64::from_le_bytes(lim_acct.data[48..56].try_into().unwrap()) == 2_000_000_000);
        ensure!(s.get_account(&addr(sol_master)) == master_before, "AS2L mutated master");
        ensure!(s.get_account(&addr(sol_vault)) == vault_before, "AS2L mutated vault");
        for (k, before) in sol_lanes.iter().zip(lanes_before.iter()) {
            ensure!(s.get_account(&addr(*k)) == *before, "AS2L mutated lane");
        }

        // Deposit is now paused
        log.neg("cpi_as2l_effect_deposit_paused", &mut s, &[&payer], &[sol_dep_1000.clone()], &sol_prot, Some(E_PAUSED), None)?;

        // 1b. Update existing ASDL via CPI (unpause, max_dep = 1_000_000_000, max_tot = 0)
        let inner2 = as2l_inner(sol_master, msig_pk, true, false, 1_000_000_000, 0);
        let cpi2 = wrap_cpi(&inner2, 1, msig_bump);
        let cu2 = send_signed_multi(&mut s, &[&payer], &[cpi2]).map_err(|e| anyhow!("as2l cpi update: {e}"))?;
        log.pos("cpi_as2l_multisig_pda_update_ok", cu2);

        // Over-limit deposit rejected; at-limit deposit succeeds
        log.neg("cpi_as2l_effect_deposit_above_limit", &mut s, &[&payer], &[sol_dep_1001.clone()], &sol_prot, Some(E_ABOVE), None)?;
        let cu_dep = send_signed_multi(&mut s, &[&payer], &[sol_dep_1000.clone()]).map_err(|e| anyhow!("{e}"))?;
        log.pos("cpi_as2l_effect_deposit_at_limit_ok", cu_dep);

        // 1c. Clear limits via CPI
        let inner3 = as2l_inner(sol_master, msig_pk, true, false, 0, 0);
        let cpi3 = wrap_cpi(&inner3, 1, msig_bump);
        let cu3 = send_signed_multi(&mut s, &[&payer], &[cpi3]).map_err(|e| anyhow!("as2l cpi clear: {e}"))?;
        log.pos("cpi_as2l_multisig_pda_clear_ok", cu3);
    }

    // ==================== 2. AS2L via CPI: forwarded external signer (invoke) ====================
    {
        let mut s = make_svm(&pool_elf, &caller_elf, &verifier_elf, &noop_elf, &payer)?;
        put(&mut s, admin_pk, SYSTEM, 10_000_000_000, vec![]);
        send_signed_multi(&mut s, &[&payer], &[sol_init.clone()]).map_err(|e| anyhow!("{e}"))?;
        set_programdata_authority(&mut s, &POOL, Some(admin_pk));

        let inner = as2l_inner(sol_master, admin_pk, true, true, 5_000_000, 10_000_000);
        let cu = send_signed_multi(&mut s, &[&payer, &admin], &[wrap_cpi(&inner, 0, 0)]).map_err(|e| anyhow!("{e}"))?;
        log.pos("cpi_as2l_forwarded_signer_create_ok", cu);

        let inner2 = as2l_inner(sol_master, admin_pk, true, false, 0, 0);
        let cu2 = send_signed_multi(&mut s, &[&payer, &admin], &[wrap_cpi(&inner2, 0, 0)]).map_err(|e| anyhow!("{e}"))?;
        log.pos("cpi_as2l_forwarded_signer_update_ok", cu2);
    }

    // ==================== 3. AS2L via CPI negative tests (single condition mutated) ====================
    {
        let mut s = make_svm(&pool_elf, &caller_elf, &verifier_elf, &noop_elf, &payer)?;
        put(&mut s, admin_pk, SYSTEM, 10_000_000_000, vec![]);
        put(&mut s, mallory_pk, SYSTEM, 10_000_000_000, vec![]);
        put(&mut s, msig_pk, SYSTEM, 10_000_000_000, vec![]);
        put(&mut s, MINT_241, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(6));
        send_signed_multi(&mut s, &[&payer], &[sol_init.clone()]).map_err(|e| anyhow!("{e}"))?;
        send_signed_multi(&mut s, &[&payer], &[spl_init.clone()]).map_err(|e| anyhow!("{e}"))?;

        set_programdata_authority(&mut s, &POOL, Some(admin_pk));
        let inner_admin = as2l_inner(sol_master, admin_pk, true, true, 1, 2);
        log.neg("cpi_as2l_stripped_signer", &mut s, &[&payer, &admin], &[wrap_cpi(&inner_admin, 2, 0)], &sol_prot, Some(E_AUTH), None)?;

        let inner_nosig = as2l_inner(sol_master, admin_pk, false, true, 1, 2);
        log.neg("cpi_as2l_outer_unsigned", &mut s, &[&payer], &[wrap_cpi(&inner_nosig, 0, 0)], &sol_prot, Some(E_AUTH), None)?;

        let inner_mallory = as2l_inner(sol_master, mallory_pk, true, true, 1, 2);
        log.neg("cpi_as2l_wrong_signer_mallory", &mut s, &[&payer, &mallory], &[wrap_cpi(&inner_mallory, 0, 0)], &sol_prot, Some(E_AUTH), None)?;

        let inner_msig = as2l_inner(sol_master, msig_pk, true, true, 1, 2);
        log.neg("cpi_as2l_wrong_pda_authority", &mut s, &[&payer], &[wrap_cpi(&inner_msig, 1, msig_bump)], &sol_prot, Some(E_AUTH), None)?;

        set_programdata_authority(&mut s, &POOL, Some(msig_pk));

        let inner_msig_nosig = as2l_inner(sol_master, msig_pk, false, true, 1, 2);
        log.neg("cpi_as2l_pda_not_invoke_signed", &mut s, &[&payer], &[wrap_cpi(&inner_msig_nosig, 0, 0)], &sol_prot, Some(E_AUTH), None)?;

        // Fake ProgramData tests
        let mut fake_pd_bytes = vec![0u8; 64];
        fake_pd_bytes[0..4].copy_from_slice(&3u32.to_le_bytes());
        fake_pd_bytes[12] = 1;
        fake_pd_bytes[13..45].copy_from_slice(msig_pk.as_ref());
        put(&mut s, FAKE_PD_LOADER, solana_program::bpf_loader_upgradeable::id(), 10_000_000, fake_pd_bytes.clone());
        let mut ix_fake_pd1 = inner_msig.clone();
        ix_fake_pd1.accounts[3] = meta(FAKE_PD_LOADER, false, false);
        log.neg("cpi_as2l_fake_programdata_non_pda", &mut s, &[&payer], &[wrap_cpi(&ix_fake_pd1, 1, msig_bump)], &sol_prot, Some(E_AUTH), None)?;

        put(&mut s, FAKE_PD_SYSTEM, SYSTEM, 10_000_000, fake_pd_bytes);
        let mut ix_fake_pd2 = inner_msig.clone();
        ix_fake_pd2.accounts[3] = meta(FAKE_PD_SYSTEM, false, false);
        log.neg("cpi_as2l_fake_programdata_system_owned", &mut s, &[&payer], &[wrap_cpi(&ix_fake_pd2, 1, msig_bump)], &sol_prot, Some(E_AUTH), None)?;

        set_programdata_authority(&mut s, &CPI_CALLER, Some(msig_pk));
        let mut ix_fake_pd3 = inner_msig.clone();
        ix_fake_pd3.accounts[3] = meta(programdata_for(&CPI_CALLER), false, false);
        log.neg("cpi_as2l_fake_programdata_other_program", &mut s, &[&payer], &[wrap_cpi(&ix_fake_pd3, 1, msig_bump)], &sol_prot, Some(E_AUTH), None)?;

        // Wrong limits PDA tests
        let mut ix_bad_lim1 = inner_msig.clone();
        ix_bad_lim1.accounts[1] = meta(EXTRA_KEY, false, true);
        log.neg("cpi_as2l_wrong_limits_pda_random", &mut s, &[&payer], &[wrap_cpi(&ix_bad_lim1, 1, msig_bump)], &sol_prot, Some(E_LIMITS_ACCT), None)?;

        let mut ix_bad_lim2 = inner_msig.clone();
        ix_bad_lim2.accounts[1] = meta(lim_spl, false, true);
        log.neg("cpi_as2l_wrong_limits_pda_other_pool", &mut s, &[&payer], &[wrap_cpi(&ix_bad_lim2, 1, msig_bump)], &sol_prot, Some(E_LIMITS_ACCT), None)?;

        let mut ix_bad_lim3 = inner_msig.clone();
        ix_bad_lim3.accounts[1] = meta(sol_vault, false, true);
        log.neg("cpi_as2l_wrong_limits_pda_vault", &mut s, &[&payer], &[wrap_cpi(&ix_bad_lim3, 1, msig_bump)], &sol_prot, Some(E_LIMITS_ACCT), None)?;

        let mut ix_bad_lim4 = inner_msig.clone();
        ix_bad_lim4.accounts[1] = meta(sol_lanes[0], false, true);
        log.neg("cpi_as2l_wrong_limits_pda_lane0", &mut s, &[&payer], &[wrap_cpi(&ix_bad_lim4, 1, msig_bump)], &sol_prot, Some(E_LIMITS_ACCT), None)?;

        let mut ix_bad_lim5 = inner_msig.clone();
        ix_bad_lim5.accounts[1] = meta(sol_master, false, true);
        log.neg("cpi_as2l_duplicate_master_as_limits", &mut s, &[&payer], &[wrap_cpi(&ix_bad_lim5, 1, msig_bump)], &sol_prot, None, Some("InvalidArgument"))?;

        let mut ix_short_as2l = inner_msig.clone();
        ix_short_as2l.data = b"AS2L".to_vec();
        log.neg("cpi_as2l_malformed_short_data", &mut s, &[&payer], &[wrap_cpi(&ix_short_as2l, 1, msig_bump)], &sol_prot, None, Some("InvalidInstructionData"))?;

        let mut ix_ver_as2l = inner_msig.clone();
        ix_ver_as2l.data[4] = 2;
        log.neg("cpi_as2l_malformed_bad_version", &mut s, &[&payer], &[wrap_cpi(&ix_ver_as2l, 1, msig_bump)], &sol_prot, None, Some("InvalidInstructionData"))?;

        set_programdata_authority(&mut s, &POOL, None);
        log.neg("cpi_as2l_authority_none_revoked", &mut s, &[&payer], &[wrap_cpi(&inner_msig, 1, msig_bump)], &sol_prot, Some(E_REVOKED), None)?;
    }

    // ==================== 4. Every OTHER Pool instruction via CPI rejected (0x41532036) ====================
    {
        let mut s = make_svm(&pool_elf, &caller_elf, &verifier_elf, &noop_elf, &payer)?;
        put(&mut s, MINT_241, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(6));
        put(&mut s, SRC_TOKEN, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, token_acct_data(MINT_241, dep_auth_pk, 100_000_000));
        put(&mut s, DEST, SYSTEM, 10_000_000, vec![]);
        put(&mut s, PAYOUT, SYSTEM, 10_000_000, vec![]);

        for (name, bytes) in [
            ("cpi_gate_rejects_unknown_magic", b"XXXX".to_vec()),
            ("cpi_gate_rejects_short_magic", b"AS2".to_vec()),
            ("cpi_gate_rejects_empty_data", vec![]),
        ] {
            let inner = Instruction { program_id: addr(POOL), accounts: vec![], data: bytes };
            log.neg(name, &mut s, &[&payer], &[wrap_cpi(&inner, 0, 0)], &sol_prot, Some(E_CPI_FORBIDDEN), None)?;
        }

        // AS2I (SOL & SPL)
        log.neg("cpi_gate_rejects_as2i_sol", &mut s, &[&payer], &[wrap_cpi(&sol_init, 0, 0)], &sol_prot, Some(E_CPI_FORBIDDEN), None)?;
        let cu = send_signed_multi(&mut s, &[&payer], &[sol_init.clone()]).map_err(|e| anyhow!("{e}"))?;
        log.pos("top_level_as2i_sol_ok", cu);

        log.neg("cpi_gate_rejects_as2i_spl", &mut s, &[&payer], &[wrap_cpi(&spl_init, 0, 0)], &spl_prot, Some(E_CPI_FORBIDDEN), None)?;
        let cu = send_signed_multi(&mut s, &[&payer], &[spl_init.clone()]).map_err(|e| anyhow!("{e}"))?;
        log.pos("top_level_as2i_spl_ok", cu);

        // AS2D (SOL & SPL)
        log.neg("cpi_gate_rejects_as2d_sol", &mut s, &[&payer], &[wrap_cpi(&sol_dep_1000, 0, 0)], &sol_prot, Some(E_CPI_FORBIDDEN), None)?;
        let cu = send_signed_multi(&mut s, &[&payer], &[sol_dep_1000.clone()]).map_err(|e| anyhow!("{e}"))?;
        log.pos("top_level_as2d_sol_ok", cu);

        log.neg("cpi_gate_rejects_as2d_spl", &mut s, &[&payer, &dep_auth], &[wrap_cpi(&spl_dep_1000, 0, 0)], &spl_prot, Some(E_CPI_FORBIDDEN), None)?;
        let cu = send_signed_multi(&mut s, &[&payer, &dep_auth], &[spl_dep_1000.clone()]).map_err(|e| anyhow!("{e}"))?;
        log.pos("top_level_as2d_spl_ok", cu);

        // AS2C (SOL & SPL)
        log.neg("cpi_gate_rejects_as2c_sol", &mut s, &[&payer], &[wrap_cpi(&sol_ckpt0, 0, 0)], &sol_prot, Some(E_CPI_FORBIDDEN), None)?;
        let cu = send_signed_multi(&mut s, &[&payer], &[sol_ckpt0.clone()]).map_err(|e| anyhow!("{e}"))?;
        log.pos("top_level_as2c_sol_ok", cu);

        log.neg("cpi_gate_rejects_as2c_spl", &mut s, &[&payer], &[wrap_cpi(&spl_ckpt0, 0, 0)], &spl_prot, Some(E_CPI_FORBIDDEN), None)?;
        let cu = send_signed_multi(&mut s, &[&payer], &[spl_ckpt0.clone()]).map_err(|e| anyhow!("{e}"))?;
        log.pos("top_level_as2c_spl_ok", cu);

        // ASQ2 (SOL real-proof withdrawal)
        let loader = solana_program::bpf_loader_upgradeable::id();
        let (reg_key, reg_bump) = aspis_pool::registry::pool_v1_verifier_registry_v2_address(&REGISTRY, &sol_master);
        let (ent_key, ent_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(&REGISTRY, &sol_master, &PROFILE, &RELEASE);
        let (reg_pd, reg_pd_bump) = Pubkey::find_program_address(&[REGISTRY.as_ref()], &loader);
        let (ver_pd, ver_pd_bump) = Pubkey::find_program_address(&[VERIFIER.as_ref()], &loader);
        let reg_bytes = encode_verifier_registry_v2(&VerifierRegistryV2 {
            bump: reg_bump,
            programdata_bump: reg_pd_bump,
            flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
            pool: sol_master.to_bytes(),
            authority: [0; 32],
            policy_binding: POLICY,
            generation: 1,
            minimum_activation_delay_slots: 1,
            registry_program: REGISTRY.to_bytes(),
            loader_program: loader.to_bytes(),
            programdata_address: reg_pd.to_bytes(),
            executable_hash: [0xa5; 32],
        }).map_err(|e| anyhow!("{e:?}"))?;
        let ent_bytes = encode_verifier_registry_entry_v2(&VerifierRegistryEntryV2 {
            bump: ent_bump,
            programdata_bump: ver_pd_bump,
            status: VerifierEntryStatusV1::Active,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
            pool: sol_master.to_bytes(),
            verifier_program: VERIFIER.to_bytes(),
            profile_binding: PROFILE,
            release_binding: RELEASE,
            loader_program: loader.to_bytes(),
            programdata_address: ver_pd.to_bytes(),
            executable_hash: [0x5a; 32],
            expected_upgrade_authority: [0; 32],
            activation_slot: 0,
            retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
            policy_binding: POLICY,
        }).map_err(|e| anyhow!("{e:?}"))?;
        put(&mut s, reg_key, REGISTRY, 10_000_000, reg_bytes.to_vec());
        put(&mut s, ent_key, REGISTRY, 10_000_000, ent_bytes.to_vec());
        put(&mut s, VCHECK, VERIFIER, 50_000_000, vec![0u8; 1768]);

        let lane0_state = PairForestLaneState24::decode(&s.get_account(&addr(sol_lanes[0])).unwrap().data)
            .map_err(|_| anyhow!("decode lane0"))?;
        let ckpt0_state = PairForestCheckpoint24::decode(&s.get_account(&addr(sol_ckpt0_key)).unwrap().data)
            .map_err(|_| anyhow!("decode ckpt0"))?;
        let salt0 = derive_deposit_salt_24(0, 0);
        let cm0 = note_commitment_24(&owner0, 1000, M31(1), &salt0);
        let pair_leaf0 = PairLeafWitness24::single_output(cm0).map_err(|_| anyhow!("pair_leaf"))?;
        let lane_sibs = compute_lane_merkle_siblings(&[pair_leaf0.leaf_digest()], 0);
        let mut lane_roots = [PAIR_EMPTY_ROOTS_24[20]; 8];
        lane_roots[0] = lane0_state.tree.root;
        ensure!(pair_forest_global_root_24(&lane_roots) == ckpt0_state.global_root);
        let super_sibs = compute_super_root_siblings(&lane_roots, 0);

        let nf = derive_nullifier_24(&nk0, &salt0);
        let (chg_salt, _) = derive_output_salts_24(&nk0, &salt0);
        let out_lane = pair_forest_output_lane_24(&nf).map_err(|_| anyhow!("out lane"))?;
        let chg_owner = split_owner(&derive_auth_key_24(&SK), &[M31(201); 10]);
        let chg_cm = note_commitment_24(&chg_owner, 563, M31(1), &chg_salt);
        let (carrier_data, delivery_digest) = make_carrier_payload(true);
        let carrier_ix = Instruction {
            program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
            accounts: vec![meta(payer_pk, true, false)],
            data: carrier_data,
        };

        let pub_w = WithdrawalPublic24 {
            expiry_slot: expiry_slot_after_24(150, DEFAULT_EXPIRY_WINDOW_SLOTS_24),
            pool: sol_master.to_bytes(),
            deployment_domain: DOMAIN,
            anchor_sequence: 0,
            anchor_root: ckpt0_state.global_root,
            nullifier: nf,
            asset_id: M31(1),
            amount: 400,
            destination_token_account: DEST.to_bytes(),
            change_commitment: chg_cm,
            fee_amount: 37,
            fee_payout_token_account: PAYOUT.to_bytes(),
            delivery_digest,
        };
        let input_w = PairInputNoteWitness24 {
            auth_secret: SK,
            nullifier_key: nk0,
            value: 1000,
            salt: salt0,
            pair_leaf: pair_leaf0,
            selected_second: false,
            membership_siblings: lane_sibs,
            membership_index: 0,
            input_lane: 0,
            super_root_siblings: super_sibs,
        };
        let chg_w = OutputNoteWitness24 { owner_key: chg_owner, value: 563 };
        let out_lane_key = sol_lanes[usize::from(out_lane)];
        let out_lane_state = PairForestLaneState24::decode(&s.get_account(&addr(out_lane_key)).unwrap().data)
            .map_err(|_| anyhow!("decode out_lane"))?;
        let snapshot = PairLiveSnapshot24 {
            pool: sol_master.to_bytes(),
            deployment_domain: DOMAIN,
            sequence: out_lane_state.tree.next_leaf_index,
            next_pair_index: out_lane_state.tree.next_leaf_index,
            current_root: out_lane_state.tree.root,
            frontier: out_lane_state.tree.frontier,
        };
        let (trace, stmt) = build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, out_lane, 0)
            .map_err(|e| anyhow!("build_withdrawal_trace_24: {e:?}"))?;
        let pub_sha = sha_hex(&stmt.encode_public_bytes().map_err(|_| anyhow!("enc pub"))?);
        let proof = if let Some(dir) = cache_dir {
            fs::create_dir_all(dir)?;
            let cp = dir.join(format!("cpi-sol-wd-{}.bin", &pub_sha[..16]));
            if cp.exists() {
                fs::read(&cp)?
            } else {
                let (p, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[0x61; 32])
                    .map_err(|e| anyhow!("prove: {e:?}"))?;
                fs::write(&cp, &p)?;
                p
            }
        } else {
            f5w24_prover::prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[0x61; 32])
                .map_err(|e| anyhow!("prove: {e:?}"))?.0
        };
        f5w24_one_tx::verify_unobserved(&stmt, &proof, LegacyHashFn(HOST_HASH))
            .map_err(|e| anyhow!("host verify: {e:?}"))?;
        let mut staged = Vec::with_capacity(848 + proof.len());
        staged.extend_from_slice(&stmt.transition.candidate_afterstate.encode());
        staged.extend_from_slice(&proof);
        put(&mut s, PROOF_KEY, SYSTEM, 500_000_000, staged);

        let nf_bytes = encode_digest24_canonical(&nf);
        let (marker_key, _) = pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &sol_master, &nf_bytes)
            .map_err(|e| anyhow!("marker: {e:?}"))?;
        let (out_page0, out_page0_bump) = pool_v1_root_page_address(&POOL, &out_lane_key, 0);
        let req = PairForestTerminalRequest24 {
            verifier_profile: PROFILE,
            verifier_release: RELEASE,
            pool: POOL.to_bytes(),
            output_lane: out_lane,
            checkpoint_sequence: 0,
            payment: stmt.payment,
        };
        let mut asq2_data = req.encode().map_err(|_| anyhow!("enc req"))?.to_vec();
        asq2_data.extend_from_slice(&[out_page0_bump, 0u8, 0u8, sol_vault_bump]);
        let asq2_ix = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(sol_master, false, false),
                meta(sol_ckpt0_key, false, false),
                meta(out_lane_key, false, true),
                meta(out_page0, false, true),
                meta(marker_key, false, true),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
                meta(reg_key, false, false),
                meta(ent_key, false, false),
                meta(VERIFIER, false, false),
                meta(PROOF_KEY, false, false),
                meta(sol_vault, false, true),
                meta(DEST, false, true),
                meta(PAYOUT, false, true),
                meta(VCHECK, false, false),
                meta(solana_program::sysvar::instructions::ID, false, false),
            ],
            data: asq2_data,
        };
        let mut asq2_prot = sol_prot.clone();
        asq2_prot.extend([marker_key, DEST, PAYOUT, out_page0]);

        // Valid ASQ2 withdrawal via CPI -> rejected by CPI gate (0x41532036), state unchanged!
        log.neg("cpi_gate_rejects_asq2_sol", &mut s, &[&payer], &[carrier_ix.clone(), wrap_cpi(&asq2_ix, 0, 0)], &asq2_prot, Some(E_CPI_FORBIDDEN), None)?;
        // Same valid ASQ2 withdrawal at top level -> SUCCEEDS!
        let cu = send_signed_multi(&mut s, &[&payer], &[carrier_ix, asq2_ix]).map_err(|e| anyhow!("top asq2: {e}"))?;
        ensure!(cu <= STRICT_LIMIT as u64, "top asq2 exceeded CU limit: {cu}");
        log.pos("top_level_asq2_sol_ok", cu);
    }

    let neg = log.rows.iter().filter(|r| r["kind"] == "negative").count();
    let pos = log.rows.iter().filter(|r| r["kind"] == "positive").count();
    println!(
        "ALL {}/{} V2-PIN-10-POOL CPI tests passed ({neg} negative, {pos} positive).",
        log.rows.len(),
        log.rows.len()
    );
    let summary = serde_json::json!({
        "pool_elf_sha256": sha_hex(&pool_elf),
        "cpi_caller_elf_sha256": sha_hex(&caller_elf),
        "total": log.rows.len(),
        "negative_passed": neg,
        "positive_passed": pos,
        "tests": log.rows,
    });
    fs::write(out_path, serde_json::to_string_pretty(&summary)? + "\n")?;
    Ok(())
}
