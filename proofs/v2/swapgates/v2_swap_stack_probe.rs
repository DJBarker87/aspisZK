//! Register-traced deposit (AS2D) and checkpoint (AS2C) probe for measuring dynamic stack depth
//! on both the PIN-9 Pool ELF and the solmath-fields swap Pool ELF under LiteSVM.
//!
//! Usage: SBF_TRACE_DIR=<trace_root>/live v2_swap_stack_probe <aspis_pool.so> <out.json> <trace_root>

use anyhow::{anyhow, ensure, Result};
use aspis_core::field::{M31, P};
use aspis_pool::pair_forest_w24::{
    encode_pair_forest_checkpoint_w24_instruction, encode_pair_forest_deposit_w24_instruction,
    encode_pair_forest_deposit_w24_instruction_with_payload,
    encode_pair_forest_initialize_w24_instruction,
};
use aspis_pool::*;
use aspis_statement::pool_v1::f5w24_types::{
    IncrementalMerkleTree24, PairForestLaneState24, ROOT_PAGE_24_ACCOUNT_BYTES,
    ROOT_PAGE_24_CAPACITY_LOG2, ROOT_PAGE_24_DIGEST_VER, ROOT_PAGE_24_HEADER_BYTES,
    ROOT_PAGE_24_MAGIC, ROOT_PAGE_24_VERSION,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    derive_auth_key_24, encode_digest24_canonical, note_commitment_24, split_owner, Digest24,
    PAIR_EMPTY_ROOTS_24,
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
const MINT_241: Pubkey = Pubkey::new_from_array([
    0x72, 0xfa, 0x00, 0x00, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42,
    0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42, 0x42,
]);
const REGISTRY: Pubkey = Pubkey::new_from_array([0x44; 32]);
const SRC_TOKEN: Pubkey = Pubkey::new_from_array([0x51; 32]);
const DOMAIN: [u8; 32] = [0x55; 32];
const POLICY: [u8; 32] = [7; 32];
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);
const STRICT_LIMIT: u32 = 1_299_999;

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

fn meta(k: Pubkey, s: bool, w: bool) -> AccountMeta {
    if w {
        AccountMeta::new(addr(k), s)
    } else {
        AccountMeta::new_readonly(addr(k), s)
    }
}

fn payer_kp() -> Keypair {
    Keypair::new_from_array([91; 32])
}

fn dep_auth_kp() -> Keypair {
    Keypair::new_from_array([92; 32])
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

fn put(s: &mut LiteSVM, k: Pubkey, owner: Pubkey, lamports: u64, data: Vec<u8>) -> Result<()> {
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
    .map_err(|e| anyhow!("{e:?}"))
}

fn send_traced(
    s: &mut LiteSVM,
    ixs: &[Instruction],
    signers: &[&Keypair],
    trace_root: &Path,
    case_name: Option<&str>,
) -> Result<u64> {
    let config = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(STRICT_LIMIT)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let msg = VersionedMessage::V1(v1::Message::try_compile_with_config(
        &signers[0].pubkey(),
        ixs,
        s.latest_blockhash(),
        config,
    )?);
    let tx = VersionedTransaction::try_new(msg, signers)?;
    let live_dir = trace_root.join("live");
    let _ = fs::remove_dir_all(&live_dir);
    fs::create_dir_all(&live_dir)?;
    let res = s
        .send_transaction(tx)
        .map_err(|e| anyhow!("tx {case_name:?} failed: {e:?}"))?;
    if let Some(name) = case_name {
        let dst = trace_root.join(name);
        let _ = fs::remove_dir_all(&dst);
        if live_dir.exists() {
            fs::rename(&live_dir, &dst)?;
        }
    } else {
        let _ = fs::remove_dir_all(&live_dir);
    }
    Ok(res.compute_units_consumed)
}

fn encode_root_page_full(lane_key: Pubkey, roots: &[Digest24]) -> Vec<u8> {
    let mut d = vec![0u8; ROOT_PAGE_24_ACCOUNT_BYTES];
    d[0..4].copy_from_slice(&ROOT_PAGE_24_MAGIC);
    d[4] = ROOT_PAGE_24_VERSION;
    d[5] = ROOT_PAGE_24_CAPACITY_LOG2;
    d[6] = ROOT_PAGE_24_DIGEST_VER;
    d[8..40].copy_from_slice(lane_key.as_ref());
    d[40..48].copy_from_slice(&0u64.to_le_bytes()); // page_number = 0
    d[48..56].copy_from_slice(&0u64.to_le_bytes()); // first_seq = 0
    d[56..58].copy_from_slice(&(roots.len() as u16).to_le_bytes());
    for (i, r) in roots.iter().enumerate() {
        let off = ROOT_PAGE_24_HEADER_BYTES + i * 40;
        d[off..off + 40].copy_from_slice(&encode_digest24_canonical(r));
    }
    d
}

fn setup_pool(pool_elf: &[u8], native: bool, trace_root: &Path) -> Result<(LiteSVM, Pubkey, [Pubkey; 8], Pubkey)> {
    let payer = payer_kp();
    let payer_pk = Pubkey::new_from_array(payer.pubkey().to_bytes());
    let dep_auth = dep_auth_kp();
    let dep_auth_pk = Pubkey::new_from_array(dep_auth.pubkey().to_bytes());
    let asset_mint = if native { NATIVE_SOL_ASSET_MINT } else { MINT_241 };
    let token_prog = if native {
        NATIVE_SOL_TOKEN_PROGRAM_ID
    } else {
        LEGACY_SPL_TOKEN_PROGRAM_ID
    };
    let asset_id = if native { M31(1) } else { M31(77) };
    let (master_key, _) = pool_v1_pair_forest_master_address(&POOL, &asset_mint);
    let lanes: [Pubkey; 8] = core::array::from_fn(|i| {
        pool_v1_pair_forest_lane_address(&POOL, &master_key, i as u8)
            .unwrap()
            .0
    });
    let (vault_key, _) = if native {
        pool_v1_native_vault_address(&POOL, &master_key)
    } else {
        pool_v1_vault_token_account_address(&POOL, &master_key)
    };

    let mut s = LiteSVM::new().with_sigverify(true);
    let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    cb.compute_unit_limit = STRICT_LIMIT as u64;
    cb.heap_size = 256 * 1024;
    s = s.with_compute_budget(cb);
    s.warp_to_slot(150);
    s.add_program(addr(POOL), pool_elf).map_err(|e| anyhow!("{e:?}"))?;
    put(&mut s, payer_pk, SYSTEM, 500_000_000_000, vec![])?;
    if !native {
        put(&mut s, MINT_241, LEGACY_SPL_TOKEN_PROGRAM_ID, 10_000_000, mint_data(6))?;
        put(
            &mut s,
            SRC_TOKEN,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            10_000_000,
            token_acct_data(MINT_241, dep_auth_pk, 50_000_000_000),
        )?;
    }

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
    let mut accs = vec![meta(master_key, false, true)];
    for l in lanes {
        accs.push(meta(l, false, true));
    }
    if native {
        accs.push(meta(vault_key, false, true));
    } else {
        accs.push(meta(MINT_241, false, false));
        accs.push(meta(vault_key, false, true));
        accs.push(meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false));
    }
    accs.push(meta(payer_pk, true, true));
    accs.push(meta(SYSTEM, false, false));
    let init_ix = Instruction {
        program_id: addr(POOL),
        accounts: accs,
        data: encode_pair_forest_initialize_w24_instruction(&init)
            .map_err(|e| anyhow!("{e:?}"))?
            .to_vec(),
    };
    send_traced(&mut s, &[init_ix], &[&payer], trace_root, None)?;
    Ok((s, master_key, lanes, vault_key))
}

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().collect();
    ensure!(
        args.len() >= 4,
        "usage: v2_swap_stack_probe <aspis_pool.so> <out.json> <trace_root>"
    );
    let pool_elf = fs::read(&args[1])?;
    let out_path = &args[2];
    let trace_root = Path::new(&args[3]);
    fs::create_dir_all(trace_root)?;

    let payer = payer_kp();
    let payer_pk = Pubkey::new_from_array(payer.pubkey().to_bytes());
    let dep_auth = dep_auth_kp();
    let dep_auth_pk = Pubkey::new_from_array(dep_auth.pubkey().to_bytes());
    let nk: Digest24 = core::array::from_fn(|i| M31(((i as u32 + 1) * 1234567) % P));
    let owner = split_owner(&derive_auth_key_24(&SK), &nk);

    let mut cases = Vec::new();

    // 1. SOL genesis deposit, same-page deposit, and checkpoint
    {
        let (mut s, master_key, lanes, vault_key) = setup_pool(&pool_elf, true, trace_root)?;
        let lane0 = lanes[0];
        let page0 = pool_v1_root_page_address(&POOL, &lane0, 0).0;

        // SOL genesis deposit (leaf 0)
        s.expire_blockhash();
        let ix0 = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(master_key, false, false),
                meta(lane0, false, true),
                meta(page0, false, true),
                meta(payer_pk, true, true),
                meta(vault_key, false, true),
                meta(SYSTEM, false, false),
            ],
            data: encode_pair_forest_deposit_w24_instruction(&owner, 1000, 0, 0)?.to_vec(),
        };
        let cu = send_traced(&mut s, &[ix0], &[&payer], trace_root, Some("as2d_sol_genesis"))?;
        cases.push(serde_json::json!({"case": "as2d_sol_genesis", "cu": cu}));

        // SOL same-page deposit (leaf 1)
        s.expire_blockhash();
        let ix1 = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(master_key, false, false),
                meta(lane0, false, true),
                meta(page0, false, true),
                meta(payer_pk, true, true),
                meta(vault_key, false, true),
                meta(SYSTEM, false, false),
            ],
            data: encode_pair_forest_deposit_w24_instruction(&owner, 1000, 0, 1)?.to_vec(),
        };
        let cu = send_traced(&mut s, &[ix1], &[&payer], trace_root, Some("as2d_sol_same_page"))?;
        cases.push(serde_json::json!({"case": "as2d_sol_same_page", "cu": cu}));

        // SOL checkpoint
        s.expire_blockhash();
        let (ckpt0, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 0);
        let mut c_accs = vec![meta(master_key, false, true)];
        for l in lanes {
            c_accs.push(meta(l, false, false));
        }
        c_accs.push(meta(ckpt0, false, true));
        c_accs.push(meta(payer_pk, true, true));
        c_accs.push(meta(SYSTEM, false, false));
        let ckpt_ix = Instruction {
            program_id: addr(POOL),
            accounts: c_accs,
            data: encode_pair_forest_checkpoint_w24_instruction().to_vec(),
        };
        let cu = send_traced(&mut s, &[ckpt_ix], &[&payer], trace_root, Some("as2c_sol_checkpoint"))?;
        cases.push(serde_json::json!({"case": "as2c_sol_checkpoint", "cu": cu}));
    }

    // 2. SPL genesis deposit, rollover 127->128 prefunded + 512B payload deposit, and checkpoint
    {
        let (mut s, master_key, lanes, vault_key) = setup_pool(&pool_elf, false, trace_root)?;
        let lane0 = lanes[0];
        let (page0, page0_bump) = pool_v1_root_page_address(&POOL, &lane0, 0);
        let (page1, _) = pool_v1_root_page_address(&POOL, &lane0, 1);

        // SPL genesis deposit (leaf 0)
        s.expire_blockhash();
        let ix0 = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(master_key, false, false),
                meta(lane0, false, true),
                meta(page0, false, true),
                meta(MINT_241, false, false),
                meta(SRC_TOKEN, false, true),
                meta(dep_auth_pk, true, false),
                meta(vault_key, false, true),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
            ],
            data: encode_pair_forest_deposit_w24_instruction(&owner, 1000, 0, 0)?.to_vec(),
        };
        let cu = send_traced(&mut s, &[ix0], &[&payer, &dep_auth], trace_root, Some("as2d_spl_genesis_b241"))?;
        cases.push(serde_json::json!({"case": "as2d_spl_genesis_b241", "cu": cu}));

        // SPL checkpoint
        s.expire_blockhash();
        let (ckpt0, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 0);
        let mut c_accs = vec![meta(master_key, false, true)];
        for l in lanes {
            c_accs.push(meta(l, false, false));
        }
        c_accs.push(meta(ckpt0, false, true));
        c_accs.push(meta(payer_pk, true, true));
        c_accs.push(meta(SYSTEM, false, false));
        let ckpt_ix = Instruction {
            program_id: addr(POOL),
            accounts: c_accs,
            data: encode_pair_forest_checkpoint_w24_instruction().to_vec(),
        };
        let cu = send_traced(&mut s, &[ckpt_ix], &[&payer], trace_root, Some("as2c_spl_checkpoint"))?;
        cases.push(serde_json::json!({"case": "as2c_spl_checkpoint", "cu": cu}));

        // Advance lane0 state to 127 leaves and pre-fund page1 with 1 lamport for worst-case rollover deposit + 512B payload
        let mut tree = IncrementalMerkleTree24::empty();
        let mut roots = Vec::with_capacity(128);
        roots.push(tree.root);
        for i in 0..127u64 {
            let salt = aspis_statement::poseidon24::derive_deposit_salt_24(0, i);
            let cm = note_commitment_24(&owner, 10, M31(77), &salt);
            let leaf = aspis_statement::pool_v1::f5w24_types::PairLeafWitness24::single_output(cm)
                .map_err(|_| anyhow!("leaf"))?
                .leaf_digest();
            tree = tree.append_one(leaf).map_err(|_| anyhow!("append"))?.0;
            roots.push(tree.root);
        }
        let mut lane_state = PairForestLaneState24::decode(&s.get_account(&addr(lane0)).unwrap().data)
            .map_err(|_| anyhow!("lane decode"))?;
        lane_state.tree = tree;
        let lane_bytes = lane_state.encode();
        let mut lane_acct = s.get_account(&addr(lane0)).unwrap();
        lane_acct.data = lane_bytes.to_vec();
        s.set_account(addr(lane0), lane_acct).map_err(|e| anyhow!("{e:?}"))?;
        let p0_data = encode_root_page_full(lane0, &roots);
        put(&mut s, page0, POOL, 50_000_000, p0_data)?;
        put(&mut s, page1, SYSTEM, 1, vec![])?; // prefunded 1-lamport deficit

        s.expire_blockhash();
        let dep_data = encode_pair_forest_deposit_w24_instruction_with_payload(
            &owner,
            1000,
            0,
            127,
            &[0xABu8; 512],
        )?;
        let ix_rol = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(master_key, false, false),
                meta(lane0, false, true),
                meta(page0, false, false),
                meta(page1, false, true),
                meta(MINT_241, false, false),
                meta(SRC_TOKEN, false, true),
                meta(dep_auth_pk, true, false),
                meta(vault_key, false, true),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
                meta(payer_pk, true, true),
                meta(SYSTEM, false, false),
            ],
            data: dep_data,
        };
        let cu = send_traced(
            &mut s,
            &[ix_rol],
            &[&payer, &dep_auth],
            trace_root,
            Some("as2d_spl_rollover_127_prefunded_512b"),
        )?;
        cases.push(serde_json::json!({"case": "as2d_spl_rollover_127_prefunded_512b", "cu": cu}));
    }

    let out = serde_json::json!({
        "pool_elf_sha256": sha_hex(&pool_elf),
        "cases": cases,
    });
    fs::write(out_path, serde_json::to_string_pretty(&out)? + "\n")?;
    println!("STACK PROBE COMPLETE -> {out_path}");
    Ok(())
}
