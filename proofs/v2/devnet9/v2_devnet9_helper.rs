//! Host-side Rust helper for Aspis V2-PIN-8 deployment, lifecycle, split-key negatives, and recovery tooling.
//! (V2-PIN-7: stored SPL vault authority bump at master byte 50, master version 5, payment `expiry_slot`.)
//!
//! Reads one JSON request from stdin, performs PDA/B1-marker derivation, Registry V2
//! instruction construction (immutable registry + immutable verifier executable hash),
//! V2-PIN-5R width-24 Pool instructions (`AS2I`, `AS2D` v2 with Pool-derived deposit salt
//! and optional encrypted-note payload, `AS2C`, `ASQ2` with 4-byte bump hints and
//! deterministic B1 `create_with_seed` marker), Option B3 pair-leaf witnesses, Faerie Gold
//! D1 parallel output-salt squeezes, proof generation and verification (`65,372`-byte
//! proof / `66,220`-byte staging account), seeded close instructions (upload `0x02`,
//! verifier `close_checkpoint` tag `7`), or TxV1 signing from runtime keypair paths.
//! No program ids, RPC URLs, or key paths are hardcoded.

use anyhow::{anyhow, ensure, Result};
use aspis_core::digest::LegacyHashFn;
use aspis_core::field::{M31, P};
use aspis_pool::pair_forest_w24::{
    encode_pair_forest_checkpoint_w24_instruction,
    encode_pair_forest_deposit_w24_instruction_with_payload,
    encode_pair_forest_initialize_w24_instruction,
    pool_v1_pair_forest_nullifier_marker_24_address, NULLIFIER_MARKER_24_MAGIC,
};
use aspis_pool::*;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::{f5w24_one_tx, f5w24_prover, transport::Variant};
use aspis_registry::instruction::{
    encode_initialize_registry_v1, encode_initialize_registry_v2, encode_schedule_profile_v1,
    encode_schedule_profile_v2, encode_simple_mutation_v1, encode_simple_mutation_v2,
    RegistryMutationOpcodeV1,
};
use aspis_registry::{
    pool_v1_verifier_entry_address, pool_v1_verifier_entry_v2_address,
    pool_v1_verifier_registry_address, pool_v1_verifier_registry_v2_address,
};
use aspis_statement::pool_v1::f5w24_trace::{
    build_transfer_trace_24, build_withdrawal_trace_24, set_fvk_real_ak, test_owner, Trace24, TEST,
};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, root_history_location_24, terminal_result_binding_hash_24,
    OutputNoteWitness24, PairForestCheckpoint24, PairForestLaneState24,
    PairForestTerminalRequest24, PairForestTerminalResult24, PairInputNoteWitness24,
    PairLeafWitness24, PairLiveSnapshot24, PrivateTransferPublic24, WithdrawalPublic24,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    decode_digest24_canonical, derive_deposit_salt_24, derive_nullifier_24,
    derive_auth_key_24, derive_output_salts_24, encode_digest24_canonical, split_owner,
    merkle_node_compress_24, note_commitment_24, pair_forest_global_root_24, Digest24,
    PAIR_EMPTY_ROOTS_24,
};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{
    v1::{Message, TransactionConfig},
    VersionedMessage,
};
use solana_program::pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::fs;
use std::io::{self, Read};
use std::path::Path;
use std::str::FromStr;

// V2-PIN-9 branchless modular-reduction deployment bindings (matching programs/r1-cost-probe/src/r1_pool_adapter_w24.rs).
const PROFILE: [u8; 32] = [
    0xac, 0x15, 0x44, 0xc2, 0xba, 0x5e, 0x98, 0x3b, 0x8b, 0x99, 0x3f, 0x7e, 0x57, 0xb6, 0x2d, 0x09,
    0xf1, 0x27, 0x2d, 0x55, 0x6a, 0x2b, 0xd2, 0x93, 0x54, 0x66, 0x49, 0xc5, 0xa7, 0x6c, 0x8a, 0x6f,
];
const RELEASE: [u8; 32] = [
    0x9b, 0x22, 0xe0, 0xff, 0x66, 0x40, 0xd8, 0x78, 0x85, 0xa7, 0x1f, 0x93, 0x9e, 0xaa, 0x5e, 0xc0,
    0x42, 0x3a, 0x3d, 0x38, 0x9f, 0x8f, 0x8e, 0x51, 0x4a, 0xb8, 0xd5, 0x9c, 0xed, 0x62, 0xb6, 0xf7,
];
const POLICY_BINDING: [u8; 32] = [7; 32];
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);
const UPLOAD_CHUNK: usize = 3763;
const VCHECK_BYTES: u64 = 1768;
const VERIFIER_CLOSE_TAG: u8 = 7;

fn hex_enc(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    for x in b {
        s.push_str(&format!("{x:02x}"));
    }
    s
}

fn hex_dec(s: &str) -> Result<Vec<u8>> {
    ensure!(s.len() % 2 == 0, "odd hex length");
    let mut out = Vec::with_capacity(s.len() / 2);
    for i in (0..s.len()).step_by(2) {
        out.push(u8::from_str_radix(&s[i..i + 2], 16)?);
    }
    Ok(out)
}

fn sha_hex(b: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(b).into();
    hex_enc(&d)
}

fn sha_slices(slices: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for s in slices {
        h.update(s);
    }
    h.finalize().into()
}

fn pk_field(q: &Value, k: &str) -> Result<Pubkey> {
    let s = q[k].as_str().ok_or_else(|| anyhow!("missing {k}"))?;
    Pubkey::from_str(s).map_err(|e| anyhow!("invalid pubkey {k}={s}: {e}"))
}

fn bytes32_field(q: &Value, k: &str) -> Result<[u8; 32]> {
    let s = q[k].as_str().ok_or_else(|| anyhow!("missing {k}"))?;
    let v = hex_dec(s)?;
    v.try_into().map_err(|_| anyhow!("{k} must be 32 bytes"))
}

fn digest24_from_hex(s: &str) -> Result<Digest24> {
    let b = hex_dec(s)?;
    let arr: [u8; 40] = b.try_into().map_err(|_| anyhow!("digest24 must be 40 bytes"))?;
    decode_digest24_canonical(&arr).map_err(|_| anyhow!("non-canonical digest24"))
}

fn meta_json(key: Pubkey, is_signer: bool, is_writable: bool) -> Value {
    json!([key.to_string(), is_signer, is_writable])
}

fn ix_json(program: Pubkey, accounts: Vec<Value>, data: &[u8]) -> Value {
    json!({
        "program": program.to_string(),
        "accounts": accounts,
        "data_hex": hex_enc(data),
    })
}

fn create_account_with_seed_ix(
    from: Pubkey,
    base: Pubkey,
    seed: &str,
    lamports: u64,
    space: u64,
    owner: Pubkey,
) -> Result<Value> {
    let target = Pubkey::create_with_seed(&base, seed, &owner).map_err(|e| anyhow!("{e:?}"))?;
    let mut data = Vec::with_capacity(4 + 32 + 8 + seed.len() + 8 + 8 + 32);
    data.extend_from_slice(&3u32.to_le_bytes()); // CreateAccountWithSeed
    data.extend_from_slice(base.as_ref());
    data.extend_from_slice(&(seed.len() as u64).to_le_bytes());
    data.extend_from_slice(seed.as_bytes());
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(owner.as_ref());
    Ok(ix_json(
        SYSTEM,
        vec![
            meta_json(from, true, true),
            meta_json(target, false, true),
        ],
        &data,
    ))
}

fn seeded_data(tag: u8, seed: &str, tail: &[u8]) -> Vec<u8> {
    let mut d = Vec::with_capacity(2 + seed.len() + tail.len());
    d.push(tag);
    d.push(seed.len() as u8);
    d.extend_from_slice(seed.as_bytes());
    d.extend_from_slice(tail);
    d
}

fn upload_write_ix(
    upload: Pubkey,
    base: Pubkey,
    seed: &str,
    offset: u32,
    bytes: &[u8],
) -> Result<Value> {
    let target = Pubkey::create_with_seed(&base, seed, &upload).map_err(|e| anyhow!("{e:?}"))?;
    let mut tail = offset.to_le_bytes().to_vec();
    tail.extend_from_slice(bytes);
    Ok(ix_json(
        upload,
        vec![meta_json(target, false, true), meta_json(base, true, false)],
        &seeded_data(aspis_upload::WRITE_TAG, seed, &tail),
    ))
}

fn close_seeded_ix(program: Pubkey, tag: u8, base: Pubkey, seed: &str) -> Result<(Pubkey, Value)> {
    let target = Pubkey::create_with_seed(&base, seed, &program).map_err(|e| anyhow!("{e:?}"))?;
    let ix = ix_json(
        program,
        vec![meta_json(target, false, true), meta_json(base, true, true)],
        &seeded_data(tag, seed, &[]),
    );
    Ok((target, ix))
}

struct Rng(u64);
impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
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

fn action_derive_addresses(q: &Value) -> Result<Value> {
    let pool = pk_field(q, "pool_program")?;
    let verifier = pk_field(q, "verifier_program")?;
    let registry = pk_field(q, "registry_program")?;
    let spl_mint = pk_field(q, "spl_mint")?;

    let derive_pool = |asset_mint: Pubkey, native: bool| -> Result<Value> {
        let (master, master_bump) = pool_v1_pair_forest_master_address(&pool, &asset_mint);
        let mut lanes = Vec::with_capacity(8);
        let mut pages0 = Vec::with_capacity(8);
        for i in 0..8u8 {
            let (l, lb) = pool_v1_pair_forest_lane_address(&pool, &master, i)
                .map_err(|e| anyhow!("{e:?}"))?;
            let (p0, p0b) = pool_v1_root_page_address(&pool, &l, 0);
            lanes.push(json!({"address": l.to_string(), "bump": lb}));
            pages0.push(json!({"address": p0.to_string(), "bump": p0b}));
        }
        let (vault, vault_bump) = if native {
            pool_v1_native_vault_address(&pool, &master)
        } else {
            pool_v1_vault_token_account_address(&pool, &master)
        };
        let (vault_auth, vault_auth_bump) = pool_v1_vault_authority_address(&pool, &master);
        let (reg_v1, reg_v1_bump) = pool_v1_verifier_registry_address(&registry, &master);
        let (ent_v1, ent_v1_bump) =
            pool_v1_verifier_entry_address(&registry, &master, &PROFILE, &RELEASE);
        let (reg_v2, reg_v2_bump) = pool_v1_verifier_registry_v2_address(&registry, &master);
        let (ent_v2, ent_v2_bump) =
            pool_v1_verifier_entry_v2_address(&registry, &master, &PROFILE, &RELEASE);
        let (ckpt0, ckpt0_bump) = pool_v1_pair_forest_checkpoint_address(&pool, &master, 0);
        let (ckpt1, ckpt1_bump) = pool_v1_pair_forest_checkpoint_address(&pool, &master, 1);
        Ok(json!({
            "master": master.to_string(),
            "master_bump": master_bump,
            "lanes": lanes,
            "pages0": pages0,
            "vault": vault.to_string(),
            "vault_bump": vault_bump,
            "vault_authority": vault_auth.to_string(),
            "vault_authority_bump": vault_auth_bump,
            "registry_v1": reg_v1.to_string(),
            "registry_v1_bump": reg_v1_bump,
            "entry_v1": ent_v1.to_string(),
            "entry_v1_bump": ent_v1_bump,
            "registry_v2": reg_v2.to_string(),
            "registry_v2_bump": reg_v2_bump,
            "entry_v2": ent_v2.to_string(),
            "entry_v2_bump": ent_v2_bump,
            "checkpoint_0": ckpt0.to_string(),
            "checkpoint_0_bump": ckpt0_bump,
            "checkpoint_1": ckpt1.to_string(),
            "checkpoint_1_bump": ckpt1_bump,
        }))
    };

    Ok(json!({
        "pool_program": pool.to_string(),
        "verifier_program": verifier.to_string(),
        "registry_program": registry.to_string(),
        "noop_program": Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM).to_string(),
        "token_program": LEGACY_SPL_TOKEN_PROGRAM_ID.to_string(),
        "profile_hex": hex_enc(&PROFILE),
        "release_hex": hex_enc(&RELEASE),
        "policy_hex": hex_enc(&POLICY_BINDING),
        "sol": derive_pool(NATIVE_SOL_ASSET_MINT, true)?,
        "spl": derive_pool(spl_mint, false)?,
    }))
}

fn action_build_registry_v1(q: &Value) -> Result<Value> {
    let registry = pk_field(q, "registry_program")?;
    let verifier = pk_field(q, "verifier_program")?;
    let master = pk_field(q, "master")?;
    let authority = pk_field(q, "authority")?;
    let payer = pk_field(q, "payer")?;
    let activation_slot = q["activation_slot"]
        .as_u64()
        .ok_or_else(|| anyhow!("missing activation_slot"))?;
    let min_delay = q["min_delay_slots"].as_u64().unwrap_or(1);

    let (reg_pda, _) = pool_v1_verifier_registry_address(&registry, &master);
    let (ent_pda, _) = pool_v1_verifier_entry_address(&registry, &master, &PROFILE, &RELEASE);

    let init_data = encode_initialize_registry_v1(master.to_bytes(), POLICY_BINDING, min_delay);
    let init_ix = ix_json(
        registry,
        vec![
            meta_json(reg_pda, false, true),
            meta_json(authority, true, false),
            meta_json(payer, true, true),
            meta_json(SYSTEM, false, false),
        ],
        &init_data,
    );

    let sched_data = encode_schedule_profile_v1(
        0,
        verifier.to_bytes(),
        PROFILE,
        RELEASE,
        POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        activation_slot,
    );
    let sched_ix = ix_json(
        registry,
        vec![
            meta_json(reg_pda, false, true),
            meta_json(ent_pda, false, true),
            meta_json(authority, true, false),
            meta_json(payer, true, true),
            meta_json(SYSTEM, false, false),
        ],
        &sched_data,
    );

    let act_data = encode_simple_mutation_v1(RegistryMutationOpcodeV1::Activate, 1)
        .map_err(|e| anyhow!("{e:?}"))?;
    let act_ix = ix_json(
        registry,
        vec![
            meta_json(reg_pda, false, true),
            meta_json(ent_pda, false, true),
            meta_json(authority, true, false),
        ],
        &act_data,
    );

    let freeze_data = encode_simple_mutation_v1(RegistryMutationOpcodeV1::Freeze, 2)
        .map_err(|e| anyhow!("{e:?}"))?;
    let freeze_ix = ix_json(
        registry,
        vec![
            meta_json(reg_pda, false, true),
            meta_json(authority, true, false),
        ],
        &freeze_data,
    );

    Ok(json!({
        "registry_pda": reg_pda.to_string(),
        "entry_pda": ent_pda.to_string(),
        "init_ix": init_ix,
        "schedule_ix": sched_ix,
        "activate_ix": act_ix,
        "freeze_ix": freeze_ix,
    }))
}

fn action_build_registry_v2(q: &Value) -> Result<Value> {
    let registry = pk_field(q, "registry_program")?;
    let verifier = pk_field(q, "verifier_program")?;
    let master = pk_field(q, "master")?;
    let authority = pk_field(q, "authority")?;
    let payer = pk_field(q, "payer")?;
    let activation_slot = q["activation_slot"]
        .as_u64()
        .ok_or_else(|| anyhow!("missing activation_slot"))?;
    let min_delay = q["min_delay_slots"].as_u64().unwrap_or(1);
    let registry_exec_hash = bytes32_field(q, "registry_executable_hash_hex")?;
    let verifier_exec_hash = bytes32_field(q, "verifier_executable_hash_hex")?;

    let loader = solana_program::bpf_loader_upgradeable::id();
    let (reg_pd, _) = Pubkey::find_program_address(&[registry.as_ref()], &loader);
    let (ver_pd, _) = Pubkey::find_program_address(&[verifier.as_ref()], &loader);
    let (reg_pda, _) = pool_v1_verifier_registry_v2_address(&registry, &master);
    let (ent_pda, _) = pool_v1_verifier_entry_v2_address(&registry, &master, &PROFILE, &RELEASE);

    let init_data = encode_initialize_registry_v2(
        master.to_bytes(),
        POLICY_BINDING,
        min_delay,
        registry_exec_hash,
    );
    let init_ix = ix_json(
        registry,
        vec![
            meta_json(reg_pda, false, true),
            meta_json(authority, true, false),
            meta_json(payer, true, true),
            meta_json(SYSTEM, false, false),
            meta_json(registry, false, false),
            meta_json(reg_pd, false, false),
        ],
        &init_data,
    );

    let sched_data = encode_schedule_profile_v2(
        0,
        verifier.to_bytes(),
        PROFILE,
        RELEASE,
        POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        activation_slot,
        verifier_exec_hash,
    );
    let sched_ix = ix_json(
        registry,
        vec![
            meta_json(reg_pda, false, true),
            meta_json(ent_pda, false, true),
            meta_json(authority, true, false),
            meta_json(payer, true, true),
            meta_json(SYSTEM, false, false),
            meta_json(verifier, false, false),
            meta_json(ver_pd, false, false),
        ],
        &sched_data,
    );

    let act_data = encode_simple_mutation_v2(RegistryMutationOpcodeV1::Activate, 1)
        .map_err(|e| anyhow!("{e:?}"))?;
    let act_ix = ix_json(
        registry,
        vec![
            meta_json(reg_pda, false, true),
            meta_json(ent_pda, false, true),
            meta_json(authority, true, false),
        ],
        &act_data,
    );

    let freeze_data = encode_simple_mutation_v2(RegistryMutationOpcodeV1::Freeze, 2)
        .map_err(|e| anyhow!("{e:?}"))?;
    let freeze_ix = ix_json(
        registry,
        vec![
            meta_json(reg_pda, false, true),
            meta_json(authority, true, false),
        ],
        &freeze_data,
    );

    Ok(json!({
        "registry_pda": reg_pda.to_string(),
        "entry_pda": ent_pda.to_string(),
        "registry_programdata": reg_pd.to_string(),
        "verifier_programdata": ver_pd.to_string(),
        "init_ix": init_ix,
        "schedule_ix": sched_ix,
        "activate_ix": act_ix,
        "freeze_ix": freeze_ix,
    }))
}

fn action_build_init_w24(q: &Value) -> Result<Value> {
    let pool = pk_field(q, "pool_program")?;
    let registry = pk_field(q, "registry_program")?;
    let payer = pk_field(q, "payer")?;
    let native = q["native"].as_bool().ok_or_else(|| anyhow!("missing native"))?;
    let domain = bytes32_field(q, "domain_hex")?;
    let asset_id = M31(q["asset_id"].as_u64().ok_or_else(|| anyhow!("missing asset_id"))? as u32);

    let asset_mint = if native {
        NATIVE_SOL_ASSET_MINT
    } else {
        pk_field(q, "spl_mint")?
    };
    let token_prog = if native {
        NATIVE_SOL_TOKEN_PROGRAM_ID
    } else {
        LEGACY_SPL_TOKEN_PROGRAM_ID
    };
    let (master, _) = pool_v1_pair_forest_master_address(&pool, &asset_mint);
    let lanes: Vec<Pubkey> = (0..8u8)
        .map(|i| pool_v1_pair_forest_lane_address(&pool, &master, i).unwrap().0)
        .collect();
    let vault = if native {
        pool_v1_native_vault_address(&pool, &master).0
    } else {
        pool_v1_vault_token_account_address(&pool, &master).0
    };

    // When immutable_deployment is false, select Registry V1 (program stays upgradeable;
    // only the Registry V1 PDA is frozen).
    let immutable_deployment = q["immutable_deployment"].as_bool().unwrap_or(true);
    let flags = if immutable_deployment {
        POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
            | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
    } else {
        POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
    };
    let init = PoolInitializationV1 {
        asset_mint: asset_mint.to_bytes(),
        token_program: token_prog.to_bytes(),
        deployment_domain: domain,
        asset_id,
        verifier_policy: VerifierPolicyV1 {
            registry_program: registry.to_bytes(),
            registry_authority: [0; 32],
            policy_binding: POLICY_BINDING,
            flags,
        },
    };
    let data = encode_pair_forest_initialize_w24_instruction(&init).map_err(|e| anyhow!("{e:?}"))?;
    let mut accounts = vec![meta_json(master, false, true)];
    for l in &lanes {
        accounts.push(meta_json(*l, false, true));
    }
    if native {
        accounts.push(meta_json(vault, false, true));
    } else {
        accounts.push(meta_json(asset_mint, false, false));
        accounts.push(meta_json(vault, false, true));
        accounts.push(meta_json(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false));
    }
    accounts.push(meta_json(payer, true, true));
    accounts.push(meta_json(SYSTEM, false, false));

    Ok(json!({
        "master": master.to_string(),
        "lanes": lanes.iter().map(|k| k.to_string()).collect::<Vec<_>>(),
        "vault": vault.to_string(),
        "instruction": ix_json(pool, accounts, &data),
    }))
}

fn action_build_deposit_w24(q: &Value) -> Result<Value> {
    let pool = pk_field(q, "pool_program")?;
    let payer = pk_field(q, "payer")?;
    let native = q["native"].as_bool().ok_or_else(|| anyhow!("missing native"))?;
    let asset_id = M31(q["asset_id"].as_u64().ok_or_else(|| anyhow!("missing asset_id"))? as u32);
    let seed = q["note_seed"].as_u64().ok_or_else(|| anyhow!("missing note_seed"))?;
    let amount = q["amount"].as_u64().ok_or_else(|| anyhow!("missing amount"))? as u32;
    let payload_hex = q["encrypted_payload_hex"].as_str().unwrap_or("");
    let payload = if payload_hex.is_empty() {
        Vec::new()
    } else {
        hex_dec(payload_hex)?
    };
    let lane_counts: Vec<u64> = q["lane_leaf_counts"]
        .as_array()
        .ok_or_else(|| anyhow!("missing lane_leaf_counts"))?
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    ensure!(lane_counts.len() == 8, "need 8 lane counts");

    let asset_mint = if native {
        NATIVE_SOL_ASSET_MINT
    } else {
        pk_field(q, "spl_mint")?
    };
    let (master, _) = pool_v1_pair_forest_master_address(&pool, &asset_mint);
    let vault = if native {
        pool_v1_native_vault_address(&pool, &master).0
    } else {
        pool_v1_vault_token_account_address(&pool, &master).0
    };

    let mut rng = Rng(seed);
    let sk = rng.digest24();
    let nk = rng.digest24();
    let ak = derive_auth_key_24(&sk);
    let neg_mode = q.get("neg_mode").and_then(|v| v.as_u64()).unwrap_or(0) as usize;
    TEST.store(neg_mode, std::sync::atomic::Ordering::SeqCst);
    let owner_key = if neg_mode == 0 {
        split_owner(&ak, &nk)
    } else {
        test_owner(&mut Trace24::zero(), &sk, &nk)
    };
    TEST.store(0, std::sync::atomic::Ordering::SeqCst);
    // V2-PIN-5R AS2D v2: depositor selects lane_id (< 8) and expected_leaf_index (< 2^20);
    // the Pool derives the deposit salt deterministically from (lane_id, expected_leaf_index).
    let lane_id = match q.get("lane_id").and_then(|v| v.as_u64()) {
        Some(l) => {
            ensure!(l < 8, "lane_id must be < 8");
            l as u8
        }
        None => (seed % 8) as u8,
    };
    let leaf_index = lane_counts[usize::from(lane_id)];
    let salt = derive_deposit_salt_24(lane_id, leaf_index);
    let commitment = note_commitment_24(&owner_key, amount, asset_id, &salt);
    let (lane_pk, _) =
        pool_v1_pair_forest_lane_address(&pool, &master, lane_id).map_err(|e| anyhow!("{e:?}"))?;
    let (page0_pk, _) = pool_v1_root_page_address(&pool, &lane_pk, 0);
    let is_genesis = leaf_index == 0;

    let data = encode_pair_forest_deposit_w24_instruction_with_payload(
        &owner_key,
        amount,
        lane_id,
        leaf_index,
        &payload,
    )?;
    let accounts = if native {
        vec![
            meta_json(master, false, false),
            meta_json(lane_pk, false, true),
            meta_json(page0_pk, false, true),
            meta_json(payer, true, true),
            meta_json(vault, false, true),
            meta_json(SYSTEM, false, false),
        ]
    } else {
        let src_token = pk_field(q, "source_token_account")?;
        let dep_auth = pk_field(q, "depositor_authority")?;
        let mut accs = vec![
            meta_json(master, false, false),
            meta_json(lane_pk, false, true),
            meta_json(page0_pk, false, true),
            meta_json(asset_mint, false, false),
            meta_json(src_token, false, true),
            meta_json(dep_auth, true, false),
            meta_json(vault, false, true),
            meta_json(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
        ];
        if is_genesis {
            accs.push(meta_json(payer, true, true));
            accs.push(meta_json(SYSTEM, false, false));
        }
        accs
    };

    Ok(json!({
        "instruction": ix_json(pool, accounts, &data),
        "lane_id": lane_id,
        "lane_address": lane_pk.to_string(),
        "page0_address": page0_pk.to_string(),
        "is_genesis": is_genesis,
        "leaf_index": leaf_index,
        "note": {
            "auth_secret_hex": hex_enc(&encode_digest24_canonical(&sk)),
            "auth_key_hex": hex_enc(&encode_digest24_canonical(&ak)),
            "nullifier_key_hex": hex_enc(&encode_digest24_canonical(&nk)),
            "owner_key_hex": hex_enc(&encode_digest24_canonical(&owner_key)),
            "neg_mode": neg_mode,
            "salt_hex": hex_enc(&encode_digest24_canonical(&salt)),
            "commitment_hex": hex_enc(&encode_digest24_canonical(&commitment)),
            "value": amount,
            "asset_id": asset_id.0,
            "input_lane": lane_id,
            "membership_index": leaf_index,
        }
    }))
}

fn action_build_checkpoint_w24(q: &Value) -> Result<Value> {
    let pool = pk_field(q, "pool_program")?;
    let master = pk_field(q, "master")?;
    let payer = pk_field(q, "payer")?;
    let seq = q["next_checkpoint_sequence"]
        .as_u64()
        .ok_or_else(|| anyhow!("missing next_checkpoint_sequence"))?;
    let (ckpt_pk, _) = pool_v1_pair_forest_checkpoint_address(&pool, &master, seq);
    let mut accounts = vec![meta_json(master, false, true)];
    for i in 0..8u8 {
        let (l, _) =
            pool_v1_pair_forest_lane_address(&pool, &master, i).map_err(|e| anyhow!("{e:?}"))?;
        accounts.push(meta_json(l, false, false));
    }
    accounts.push(meta_json(ckpt_pk, false, true));
    accounts.push(meta_json(payer, true, true));
    accounts.push(meta_json(SYSTEM, false, false));
    let data = encode_pair_forest_checkpoint_w24_instruction();
    Ok(json!({
        "checkpoint": ckpt_pk.to_string(),
        "sequence": seq,
        "instruction": ix_json(pool, accounts, &data),
    }))
}

fn build_lane_membership_path(
    leaves: &[Digest24],
    target_idx: usize,
) -> Result<(Digest24, [Digest24; 20])> {
    ensure!(target_idx < leaves.len(), "target_idx out of bounds");
    let mut layer = leaves.to_vec();
    let mut sibs = [PAIR_EMPTY_ROOTS_24[0]; 20];
    let mut idx = target_idx;
    for level in 0..20 {
        let sib_idx = idx ^ 1;
        sibs[level] = if sib_idx < layer.len() {
            layer[sib_idx]
        } else {
            PAIR_EMPTY_ROOTS_24[level]
        };
        let next_len = (layer.len() + 1) / 2;
        let mut next = Vec::with_capacity(next_len);
        for pair in 0..next_len {
            let left = layer[2 * pair];
            let right = if 2 * pair + 1 < layer.len() {
                layer[2 * pair + 1]
            } else {
                PAIR_EMPTY_ROOTS_24[level]
            };
            next.push(merkle_node_compress_24(&left, &right));
        }
        layer = next;
        idx >>= 1;
    }
    Ok((layer[0], sibs))
}

fn super_root_siblings(lane_roots: &[Digest24; 8], input_lane: u8) -> [Digest24; 3] {
    let l = usize::from(input_lane);
    let s0 = lane_roots[l ^ 1];
    let pair = [
        merkle_node_compress_24(&lane_roots[0], &lane_roots[1]),
        merkle_node_compress_24(&lane_roots[2], &lane_roots[3]),
        merkle_node_compress_24(&lane_roots[4], &lane_roots[5]),
        merkle_node_compress_24(&lane_roots[6], &lane_roots[7]),
    ];
    let s1 = pair[(l >> 1) ^ 1];
    let quad = [
        merkle_node_compress_24(&pair[0], &pair[1]),
        merkle_node_compress_24(&pair[2], &pair[3]),
    ];
    let s2 = quad[(l >> 2) ^ 1];
    [s0, s1, s2]
}

fn build_pool_asq2_ix(
    pool: Pubkey,
    verifier: Pubkey,
    registry: Pubkey,
    master: Pubkey,
    ckpt_pk: Pubkey,
    lane_pk: Pubkey,
    page0_pk: Pubkey,
    page0_bump: u8,
    marker_pk: Pubkey,
    payer: Pubkey,
    proof_pk: Pubkey,
    vcheck_pk: Pubkey,
    native: bool,
    withdrawal: bool,
    fee: u32,
    spl_mint: Option<Pubkey>,
    dest: Pubkey,
    payout: Pubkey,
    req: &PairForestTerminalRequest24,
    immutable_deployment: bool,
) -> Result<Value> {
    let (reg_pk, _) = if immutable_deployment {
        pool_v1_verifier_registry_v2_address(&registry, &master)
    } else {
        pool_v1_verifier_registry_address(&registry, &master)
    };
    let (ent_pk, _) = if immutable_deployment {
        pool_v1_verifier_entry_v2_address(&registry, &master, &PROFILE, &RELEASE)
    } else {
        pool_v1_verifier_entry_address(&registry, &master, &PROFILE, &RELEASE)
    };
    let (vault_pk, vault_bump) = if native {
        pool_v1_native_vault_address(&pool, &master)
    } else {
        pool_v1_vault_token_account_address(&pool, &master)
    };
    let (auth_pk, vault_auth_bump) = pool_v1_vault_authority_address(&pool, &master);
    let has_custody = withdrawal || fee > 0;
    let hint_vault_auth = if !native && has_custody {
        vault_auth_bump
    } else {
        0
    };
    let hint_vault = if has_custody { vault_bump } else { 0 };

    let mut accounts = vec![
        meta_json(master, false, false),
        meta_json(ckpt_pk, false, false),
        meta_json(lane_pk, false, true),
        meta_json(page0_pk, false, true),
        meta_json(marker_pk, false, true),
        meta_json(payer, true, true),
        meta_json(SYSTEM, false, false),
        meta_json(reg_pk, false, false),
        meta_json(ent_pk, false, false),
        meta_json(verifier, false, false),
        meta_json(proof_pk, false, false),
    ];
    if native {
        if withdrawal {
            accounts.push(meta_json(vault_pk, false, true));
            accounts.push(meta_json(dest, false, true));
        } else if fee > 0 {
            accounts.push(meta_json(vault_pk, false, true));
        }
        if fee > 0 {
            accounts.push(meta_json(payout, false, true));
        }
    } else {
        let mint = spl_mint.ok_or_else(|| anyhow!("missing spl_mint"))?;
        if withdrawal {
            accounts.push(meta_json(mint, false, false));
            accounts.push(meta_json(vault_pk, false, true));
            accounts.push(meta_json(dest, false, true));
            accounts.push(meta_json(auth_pk, false, false));
            accounts.push(meta_json(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false));
            if fee > 0 {
                accounts.push(meta_json(payout, false, true));
            }
        } else if fee > 0 {
            accounts.push(meta_json(mint, false, false));
            accounts.push(meta_json(vault_pk, false, true));
            accounts.push(meta_json(auth_pk, false, false));
            accounts.push(meta_json(LEGACY_SPL_TOKEN_PROGRAM_ID, false, false));
            accounts.push(meta_json(payout, false, true));
        }
    }
    accounts.push(meta_json(vcheck_pk, false, false));
    accounts.push(meta_json(solana_program::sysvar::instructions::ID, false, false));

    // V2-PIN-5R: 4-byte bump hints (deterministic B1 create_with_seed marker has no bump hint).
    let mut ix_data = req.encode().map_err(|_| anyhow!("req encode"))?.to_vec();
    ix_data.extend_from_slice(&[page0_bump, 0u8, hint_vault_auth, hint_vault]);
    Ok(ix_json(pool, accounts, &ix_data))
}

fn action_prove_payment(q: &Value) -> Result<Value> {
    let pool = pk_field(q, "pool_program")?;
    let verifier = pk_field(q, "verifier_program")?;
    let registry = pk_field(q, "registry_program")?;
    let upload = pk_field(q, "upload_program")?;
    let payer = pk_field(q, "payer")?;
    let native = q["native"].as_bool().ok_or_else(|| anyhow!("missing native"))?;
    let withdrawal = q["withdrawal"]
        .as_bool()
        .ok_or_else(|| anyhow!("missing withdrawal"))?;
    let fee = q["fee"].as_u64().ok_or_else(|| anyhow!("missing fee"))? as u32;
    let pay_amount = q["amount"].as_u64().ok_or_else(|| anyhow!("missing amount"))? as u32;
    let expiry_slot: u32 = u32::try_from(q["expiry_slot"].as_u64().ok_or_else(|| anyhow!("missing expiry_slot"))?)
        .map_err(|_| anyhow!("expiry_slot above u32::MAX"))?;
    let asset_id = M31(q["asset_id"].as_u64().ok_or_else(|| anyhow!("missing asset_id"))? as u32);
    let spl_mint = if native {
        None
    } else {
        Some(pk_field(q, "spl_mint")?)
    };
    let domain = bytes32_field(q, "domain_hex")?;
    let dest = pk_field(q, "destination")?;
    let wrong_dest = pk_field(q, "wrong_destination")?;
    let payout = pk_field(q, "fee_payout")?;
    let out_seed = q["output_seed"].as_u64().unwrap_or(0x9999);
    let stage_tag = q["stage_tag"]
        .as_str()
        .ok_or_else(|| anyhow!("missing stage_tag"))?;
    let proof_rent = q["proof_rent"]
        .as_u64()
        .ok_or_else(|| anyhow!("missing proof_rent"))?;
    let vcheck_rent = q["vcheck_rent"]
        .as_u64()
        .ok_or_else(|| anyhow!("missing vcheck_rent"))?;
    let cache_dir = Path::new(
        q["proof_cache_dir"]
            .as_str()
            .ok_or_else(|| anyhow!("missing proof_cache_dir"))?,
    );

    let asset_mint = if native {
        NATIVE_SOL_ASSET_MINT
    } else {
        spl_mint.unwrap()
    };
    let (master, _) = pool_v1_pair_forest_master_address(&pool, &asset_mint);

    let ckpt_raw = hex_dec(
        q["checkpoint_data_hex"]
            .as_str()
            .ok_or_else(|| anyhow!("missing checkpoint_data_hex"))?,
    )?;
    let ckpt = PairForestCheckpoint24::decode(&ckpt_raw).map_err(|_| anyhow!("decode checkpoint"))?;
    let (ckpt_pk, _) = pool_v1_pair_forest_checkpoint_address(&pool, &master, ckpt.sequence);

    let lanes_commitments = q["all_lanes_at_ckpt_commitments"]
        .as_array()
        .ok_or_else(|| anyhow!("missing all_lanes_at_ckpt_commitments"))?;
    ensure!(lanes_commitments.len() == 8, "need 8 lanes");

    let note = &q["note"];
    let sk_real = digest24_from_hex(note["auth_secret_hex"].as_str().unwrap())?;
    let ak_real = derive_auth_key_24(&sk_real);
    let nk = digest24_from_hex(note["nullifier_key_hex"].as_str().unwrap())?;
    let in_salt = digest24_from_hex(note["salt_hex"].as_str().unwrap())?;
    let in_val = note["value"].as_u64().unwrap() as u32;
    let input_lane = note["input_lane"].as_u64().unwrap() as u8;
    let membership_index = note["membership_index"].as_u64().unwrap();
    let neg_mode = q.get("neg_mode").and_then(|v| v.as_u64()).unwrap_or(0) as usize;
    let sk_used = if neg_mode == 12 {
        // Viewing-key-only spend attempt: attacker knows (nk, ak_real) from aspisfvk2:
        // but does NOT know sk_real, and tries a guessed sk' != sk_real while placing
        // ak_real in block 0 (breaking copy link 139).
        let mut wrong_sk = sk_real;
        wrong_sk[0] = wrong_sk[0].add(M31::ONE);
        set_fvk_real_ak(&ak_real);
        wrong_sk
    } else {
        sk_real
    };
    TEST.store(neg_mode, std::sync::atomic::Ordering::SeqCst);
    let owner = if neg_mode == 0 || neg_mode == 12 {
        split_owner(&ak_real, &nk)
    } else {
        test_owner(&mut Trace24::zero(), &sk_used, &nk)
    };
    let in_cm = note_commitment_24(&owner, in_val, asset_id, &in_salt);
    let pair_leaf = PairLeafWitness24::single_output(in_cm).map_err(|_| anyhow!("pair_leaf"))?;

    let mut lane_roots = [PAIR_EMPTY_ROOTS_24[20]; 8];
    let mut mem_sibs_opt = None;
    for l in 0..8usize {
        let cms: Vec<Digest24> = lanes_commitments[l]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| digest24_from_hex(v.as_str().unwrap()))
            .collect::<Result<_>>()?;
        let leaves: Vec<Digest24> = cms
            .iter()
            .map(|c| PairLeafWitness24::single_output(*c).unwrap().leaf_digest())
            .collect();
        if leaves.is_empty() {
            lane_roots[l] = PAIR_EMPTY_ROOTS_24[20];
        } else if l == usize::from(input_lane) {
            let (root, sibs) = build_lane_membership_path(&leaves, membership_index as usize)?;
            lane_roots[l] = root;
            mem_sibs_opt = Some(sibs);
        } else {
            let (root, _) = build_lane_membership_path(&leaves, 0)?;
            lane_roots[l] = root;
        }
    }
    let calc_global = pair_forest_global_root_24(&lane_roots);
    ensure!(
        calc_global == ckpt.global_root,
        "computed global root does not match live on-chain checkpoint global_root"
    );
    let super_sibs = super_root_siblings(&lane_roots, input_lane);
    let mem_sibs = mem_sibs_opt.ok_or_else(|| anyhow!("missing input lane leaves"))?;

    let input_w = PairInputNoteWitness24 {
        auth_secret: sk_used,
        nullifier_key: nk,
        value: in_val,
        salt: in_salt,
        pair_leaf,
        selected_second: false,
        membership_siblings: mem_sibs,
        membership_index: membership_index as u32,
        input_lane,
        super_root_siblings: super_sibs,
    };

    let nullifier = derive_nullifier_24(&nk, &in_salt);
    let nf_bytes = encode_digest24_canonical(&nullifier);
    let output_lane = pair_forest_output_lane_24(&nullifier).map_err(|_| anyhow!("out lane"))?;
    let (lane_pk, _) = pool_v1_pair_forest_lane_address(&pool, &master, output_lane)
        .map_err(|e| anyhow!("{e:?}"))?;
    let (page0_pk, page0_bump) = pool_v1_root_page_address(&pool, &lane_pk, 0);
    let (marker_pk, marker_seed) =
        pool_v1_pair_forest_nullifier_marker_24_address(&pool, &master, &nf_bytes)
            .map_err(|e| anyhow!("marker address: {e:?}"))?;

    let live_lane_raw = if let Some(arr) = q.get("all_lanes_data_hex").and_then(|v| v.as_array()) {
        ensure!(arr.len() == 8, "all_lanes_data_hex must have 8 entries");
        hex_dec(
            arr[usize::from(output_lane)]
                .as_str()
                .ok_or_else(|| anyhow!("all_lanes_data_hex entry must be hex string"))?,
        )?
    } else {
        hex_dec(
            q["output_lane_data_hex"]
                .as_str()
                .ok_or_else(|| anyhow!("missing output_lane_data_hex"))?,
        )?
    };
    let live_lane = PairForestLaneState24::decode(&live_lane_raw).map_err(|_| anyhow!("lane dec"))?;
    let snapshot = PairLiveSnapshot24 {
        pool: master.to_bytes(),
        deployment_domain: domain,
        sequence: live_lane.tree.next_leaf_index,
        next_pair_index: live_lane.tree.next_leaf_index,
        current_root: live_lane.tree.root,
        frontier: live_lane.tree.frontier,
    };
    let loc = root_history_location_24(live_lane.tree.next_leaf_index + 1);
    ensure!(loc.page_number == 0, "demo expects page 0");

    let (carrier_data, delivery_digest) = make_carrier_payload(withdrawal);
    let fee_payout = if fee > 0 {
        payout.to_bytes()
    } else {
        [0u8; 32]
    };

    // V2-PIN-5R Faerie Gold D1: parallel domain-separated output-salt squeezes.
    let (d1_change_salt, d1_recipient_salt) = derive_output_salts_24(&nk, &in_salt);
    let mut out_rng = Rng(out_seed);
    let (trace, stmt) = if withdrawal {
        let chg_val = in_val
            .checked_sub(pay_amount)
            .and_then(|v| v.checked_sub(fee))
            .ok_or_else(|| anyhow!("insufficient input value"))?;
        let chg_w = OutputNoteWitness24 {
            owner_key: { let s = out_rng.digest24(); let k = out_rng.digest24(); split_owner(&derive_auth_key_24(&s), &k) },
            value: chg_val,
        };
        let pub_w = WithdrawalPublic24 {
            expiry_slot,
            pool: master.to_bytes(),
            deployment_domain: domain,
            anchor_sequence: ckpt.sequence,
            anchor_root: ckpt.global_root,
            asset_id,
            nullifier,
            amount: pay_amount,
            destination_token_account: dest.to_bytes(),
            change_commitment: note_commitment_24(
                &chg_w.owner_key,
                chg_w.value,
                asset_id,
                &d1_change_salt,
            ),
            fee_amount: fee,
            fee_payout_token_account: fee_payout,
            delivery_digest,
        };
        build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, output_lane, 0)
            .map_err(|_| anyhow!("wtrace"))?
    } else {
        let chg_val = in_val
            .checked_sub(pay_amount)
            .and_then(|v| v.checked_sub(fee))
            .ok_or_else(|| anyhow!("insufficient input value"))?;
        let rec_w = OutputNoteWitness24 {
            owner_key: { let s = out_rng.digest24(); let k = out_rng.digest24(); split_owner(&derive_auth_key_24(&s), &k) },
            value: pay_amount,
        };
        let chg_w = OutputNoteWitness24 {
            owner_key: { let s = out_rng.digest24(); let k = out_rng.digest24(); split_owner(&derive_auth_key_24(&s), &k) },
            value: chg_val,
        };
        let pub_t = PrivateTransferPublic24 {
            expiry_slot,
            pool: master.to_bytes(),
            deployment_domain: domain,
            anchor_sequence: ckpt.sequence,
            anchor_root: ckpt.global_root,
            asset_id,
            nullifier,
            recipient_commitment: note_commitment_24(
                &rec_w.owner_key,
                rec_w.value,
                asset_id,
                &d1_recipient_salt,
            ),
            change_commitment: note_commitment_24(
                &chg_w.owner_key,
                chg_w.value,
                asset_id,
                &d1_change_salt,
            ),
            fee_amount: fee,
            fee_payout_token_account: fee_payout,
            delivery_digest,
        };
        build_transfer_trace_24(&pub_t, &input_w, &rec_w, &chg_w, snapshot, output_lane, 0)
            .map_err(|_| anyhow!("ttrace"))?
    };

    fs::create_dir_all(cache_dir)?;
    let stmt_sha = sha_hex(&stmt.encode_public_bytes().map_err(|_| anyhow!("stmt enc"))?);
    let cache_path = cache_dir.join(format!("v2pin9-ops-m{}-{}.bin", neg_mode, &stmt_sha[..16]));
    let t0 = std::time::Instant::now();
    let (proof, attempt, cached) = if cache_path.exists() {
        (fs::read(&cache_path)?, 0u32, true)
    } else {
        let prove_seed: [u8; 32] = if let Some(h) = q.get("prove_seed_hex").and_then(|v| v.as_str()) {
            hex_dec(h)?
                .try_into()
                .map_err(|_| anyhow!("prove_seed_hex must be 32 bytes"))?
        } else {
            [1u8; 32]
        };
        let (p, _ranks, att) = f5w24_prover::prove_f5w24_fixture_with_ranks(
            &stmt,
            &trace,
            Variant::S2,
            HOST_HASH,
            &prove_seed,
        )
        .map_err(|e| anyhow!("prove failed: {e:?}"))?;
        fs::write(&cache_path, &p)?;
        (p, att as u32, false)
    };
    let prove_ms = t0.elapsed().as_millis() as u64;
    f5w24_one_tx::verify_unobserved(&stmt, &proof, LegacyHashFn(HOST_HASH))
        .map_err(|e| anyhow!("host verify failed: {e:?}"))?;
    TEST.store(0, std::sync::atomic::Ordering::SeqCst);

    let mut staged = Vec::with_capacity(848 + proof.len());
    staged.extend_from_slice(&stmt.transition.candidate_afterstate.encode());
    staged.extend_from_slice(&proof);

    let proof_seed = format!("p-{stage_tag}");
    let vcheck_seed = format!("v-{stage_tag}");
    let proof_pk = Pubkey::create_with_seed(&payer, &proof_seed, &upload).map_err(|e| anyhow!("{e:?}"))?;
    let vcheck_pk =
        Pubkey::create_with_seed(&payer, &vcheck_seed, &verifier).map_err(|e| anyhow!("{e:?}"))?;

    let create_proof_ix = create_account_with_seed_ix(
        payer,
        payer,
        &proof_seed,
        proof_rent,
        staged.len() as u64,
        upload,
    )?;
    let create_vcheck_ix = create_account_with_seed_ix(
        payer,
        payer,
        &vcheck_seed,
        vcheck_rent,
        VCHECK_BYTES,
        verifier,
    )?;

    let mut write_ixs = Vec::new();
    let mut off = 0usize;
    while off < staged.len() {
        let end = (off + UPLOAD_CHUNK).min(staged.len());
        write_ixs.push(upload_write_ix(
            upload,
            payer,
            &proof_seed,
            off as u32,
            &staged[off..end],
        )?);
        off = end;
    }

    let req = PairForestTerminalRequest24 {
        verifier_profile: PROFILE,
        verifier_release: RELEASE,
        pool: pool.to_bytes(),
        output_lane,
        checkpoint_sequence: ckpt.sequence,
        payment: stmt.payment,
    };
    let immutable_deployment = q["immutable_deployment"].as_bool().unwrap_or(true);
    let pool_ix = build_pool_asq2_ix(
        pool,
        verifier,
        registry,
        master,
        ckpt_pk,
        lane_pk,
        page0_pk,
        page0_bump,
        marker_pk,
        payer,
        proof_pk,
        vcheck_pk,
        native,
        withdrawal,
        fee,
        spl_mint,
        dest,
        payout,
        &req,
        immutable_deployment,
    )?;
    let carrier_ix = ix_json(
        Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM),
        vec![meta_json(payer, true, false)],
        &carrier_data,
    );

    let wrong_dest_ixs = if withdrawal {
        let wrong_pool_ix = build_pool_asq2_ix(
            pool,
            verifier,
            registry,
            master,
            ckpt_pk,
            lane_pk,
            page0_pk,
            page0_bump,
            marker_pk,
            payer,
            proof_pk,
            vcheck_pk,
            native,
            withdrawal,
            fee,
            spl_mint,
            wrong_dest,
            payout,
            &req,
            immutable_deployment,
        )?;
        vec![carrier_ix.clone(), wrong_pool_ix]
    } else {
        vec![]
    };

    let flip_pos = 848 + proof.len() / 2;
    let orig_byte = staged[flip_pos];
    let flip_proof_ix = upload_write_ix(
        upload,
        payer,
        &proof_seed,
        flip_pos as u32,
        &[orig_byte ^ 0x01],
    )?;
    let restore_proof_ix = upload_write_ix(
        upload,
        payer,
        &proof_seed,
        flip_pos as u32,
        &[orig_byte],
    )?;

    let (_, close_proof_ix) = close_seeded_ix(upload, aspis_upload::CLOSE_TAG, payer, &proof_seed)?;
    let (_, close_vcheck_ix) = close_seeded_ix(verifier, VERIFIER_CLOSE_TAG, payer, &vcheck_seed)?;

    let pay_bytes = stmt.payment.encode().map_err(|_| anyhow!("pay enc"))?;
    let expected_binding = terminal_result_binding_hash_24(
        sha_slices,
        &PROFILE,
        &RELEASE,
        &pool.to_bytes(),
        &domain,
        output_lane,
        ckpt.sequence,
        live_lane.tree.next_leaf_index,
        &pay_bytes,
    );
    let expected_ret = PairForestTerminalResult24 {
        binding_hash: expected_binding,
        afterstate: stmt.transition.candidate_afterstate,
    }
    .encode();

    Ok(json!({
        "proof_bytes": proof.len(),
        "staged_bytes": staged.len(),
        "proof_sha256": sha_hex(&proof),
        "statement_sha256": stmt_sha,
        "prove_ms": prove_ms,
        "prove_attempt": attempt,
        "prove_cached": cached,
        "output_lane": output_lane,
        "lane_address": lane_pk.to_string(),
        "page_address": page0_pk.to_string(),
        "marker_address": marker_pk.to_string(),
        "marker_seed": String::from_utf8_lossy(&marker_seed).to_string(),
        "proof_address": proof_pk.to_string(),
        "proof_seed": proof_seed,
        "vcheck_address": vcheck_pk.to_string(),
        "vcheck_seed": vcheck_seed,
        "expected_next_leaf_index": stmt.transition.candidate_afterstate.next_pair_index,
        "expected_next_root_hex": hex_enc(&encode_digest24_canonical(&stmt.transition.candidate_afterstate.next_root)),
        "expected_return_data_sha256": sha_hex(&expected_ret),
        "expected_return_data_bytes": expected_ret.len(),
        "create_staging_ixs": [create_proof_ix, create_vcheck_ix],
        "upload_write_ixs": write_ixs,
        "upload_chunk_bytes": UPLOAD_CHUNK,
        "settle_ixs": [carrier_ix, pool_ix],
        "flip_proof_ix": flip_proof_ix,
        "restore_proof_ix": restore_proof_ix,
        "wrong_dest_ixs": wrong_dest_ixs,
        "close_staging_ixs": [close_proof_ix, close_vcheck_ix],
    }))
}

fn action_build_close_seeded(q: &Value) -> Result<Value> {
    let payer = pk_field(q, "payer")?;
    let program = pk_field(q, "program")?;
    let seed = q["seed"].as_str().ok_or_else(|| anyhow!("missing seed"))?;
    let tag = match q["kind"].as_str() {
        Some("upload") => aspis_upload::CLOSE_TAG,
        Some("checkpoint") => VERIFIER_CLOSE_TAG,
        other => return Err(anyhow!("invalid kind: {other:?}")),
    };
    let (target, ix) = close_seeded_ix(program, tag, payer, seed)?;
    Ok(json!({
        "target": target.to_string(),
        "instruction": ix,
    }))
}

fn action_sign_tx_v1(q: &Value) -> Result<Value> {
    let key_paths = q["keypair_paths"]
        .as_array()
        .ok_or_else(|| anyhow!("missing keypair_paths"))?;
    let mut keys = Vec::with_capacity(key_paths.len());
    for kp in key_paths {
        let p = kp.as_str().ok_or_else(|| anyhow!("keypair path not string"))?;
        let raw: Vec<u8> = serde_json::from_slice(&fs::read(p)?)?;
        keys.push(Keypair::try_from(raw.as_slice()).map_err(|e| anyhow!("keypair {p}: {e:?}"))?);
    }
    ensure!(!keys.is_empty(), "at least one signer required");

    let ixs_json = q["instructions"]
        .as_array()
        .ok_or_else(|| anyhow!("missing instructions"))?;
    let mut ixs = Vec::with_capacity(ixs_json.len());
    for ix in ixs_json {
        let program_id = Address::from_str(ix["program"].as_str().unwrap())?;
        let accounts: Vec<AccountMeta> = ix["accounts"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| AccountMeta {
                pubkey: Address::from_str(a[0].as_str().unwrap()).unwrap(),
                is_signer: a[1].as_bool().unwrap(),
                is_writable: a[2].as_bool().unwrap(),
            })
            .collect();
        let data = hex_dec(ix["data_hex"].as_str().unwrap())?;
        ixs.push(Instruction {
            program_id,
            accounts,
            data,
        });
    }

    let cu_limit = q["cu_limit"].as_u64().unwrap_or(400_000) as u32;
    let priority_fee = q["priority_fee"].as_u64().unwrap_or(0);
    let heap_size = q["heap_bytes"].as_u64().unwrap_or(256 * 1024) as u32;
    let loaded_limit = q["loaded_data_limit"].as_u64().unwrap_or(8 * 1024 * 1024) as u32;
    let blockhash = q["blockhash"]
        .as_str()
        .ok_or_else(|| anyhow!("missing blockhash"))?
        .parse()?;

    let cfg = TransactionConfig::empty()
        .with_priority_fee(priority_fee)
        .with_compute_unit_limit(cu_limit)
        .with_loaded_accounts_data_size_limit(loaded_limit)
        .with_heap_size(heap_size);
    let msg = Message::try_compile_with_config(&keys[0].pubkey(), &ixs, blockhash, cfg)?;
    let refs: Vec<&Keypair> = keys.iter().collect();
    let tx = VersionedTransaction::try_new(VersionedMessage::V1(msg), &refs)?;
    let wire = wincode::serialize(&tx)?;
    ensure!(wire.len() <= 4096, "TxV1 exceeds 4096 bytes: {}", wire.len());
    Ok(json!({
        "wire_hex": hex_enc(&wire),
        "signature": tx.signatures[0].to_string(),
        "bytes": wire.len(),
    }))
}

fn action_decode_account(q: &Value) -> Result<Value> {
    let kind = q["kind"].as_str().ok_or_else(|| anyhow!("missing kind"))?;
    let raw = hex_dec(
        q["data_hex"]
            .as_str()
            .ok_or_else(|| anyhow!("missing data_hex"))?,
    )?;
    match kind {
        "master" => {
            let m = decode_pool_v1_pair_forest_master_v1(&raw).map_err(|e| anyhow!("{e:?}"))?;
            Ok(json!({
                "initialized_lane_mask": m.initialized_lane_mask,
                "has_checkpoint": m.has_checkpoint,
                "next_checkpoint_sequence": m.next_checkpoint_sequence,
                "last_checkpoint_lane_sequences": m.last_checkpoint_lane_sequences,
            }))
        }
        "lane" => {
            let l = PairForestLaneState24::decode(&raw).map_err(|_| anyhow!("lane decode"))?;
            Ok(json!({
                "lane_id": l.lane_id,
                "next_leaf_index": l.tree.next_leaf_index,
                "root_hex": hex_enc(&encode_digest24_canonical(&l.tree.root)),
            }))
        }
        "checkpoint" => {
            let c = PairForestCheckpoint24::decode(&raw).map_err(|_| anyhow!("ckpt decode"))?;
            Ok(json!({
                "sequence": c.sequence,
                "global_root_hex": hex_enc(&encode_digest24_canonical(&c.global_root)),
                "lane_sequences": c.lane_sequences,
            }))
        }
        "marker" => {
            ensure!(
                raw.len() == 48 && &raw[..8] == NULLIFIER_MARKER_24_MAGIC,
                "invalid ASNF24V1 marker"
            );
            Ok(json!({
                "magic": String::from_utf8_lossy(&raw[..8]).to_string(),
                "nullifier_hex": hex_enc(&raw[8..48]),
            }))
        }
        other => Err(anyhow!("unknown decode kind: {other}")),
    }
}

fn main() -> Result<()> {
    let mut s = String::new();
    io::stdin().read_to_string(&mut s)?;
    let q: Value = serde_json::from_str(&s)?;
    let out = match q["action"].as_str() {
        Some("derive_addresses") => action_derive_addresses(&q)?,
        Some("build_registry_v1") => action_build_registry_v1(&q)?,
        Some("build_registry_v2") => action_build_registry_v2(&q)?,
        Some("build_init_w24") => action_build_init_w24(&q)?,
        Some("build_deposit_w24") => action_build_deposit_w24(&q)?,
        Some("build_checkpoint_w24") => action_build_checkpoint_w24(&q)?,
        Some("prove_payment") => action_prove_payment(&q)?,
        Some("build_close_seeded") => action_build_close_seeded(&q)?,
        Some("sign_tx_v1") => action_sign_tx_v1(&q)?,
        Some("decode_account") => action_decode_account(&q)?,
        other => return Err(anyhow!("unknown action: {other:?}")),
    };
    println!("{}", serde_json::to_string(&out)?);
    Ok(())
}
