//! Referee forged-proof & weakened-verifier test for V2-PIN-5-CANDIDATE (Option B3).
//!
//! Generates REAL 65,372-byte ASPIS5F5 Circle STARK proofs for three invalid Option B3
//! statements (using a host prover compiled with the matching weakened AIR mutant):
//!   - forge1 (REF_M01): spend empty slot 1 of an occ=0 pair leaf (occ=0, selected_second=1)
//!   - forge2 (REF_M02): spend slot 0 of a non-boolean occ=2 pair leaf (occ=2, selected_second=0)
//!   - forge3 (REF_M03): withdrawal writing a non-zero second commitment into Block 33 lanes 10..20 with occ=0
//!
//! Submits each forged proof in a signed LiteSVM ASQ2 transaction to:
//!   1. The unmutated candidate verifier ELF (72256713...): MUST REJECT inside verifier CPI, state unchanged.
//!   2. The mutated verifier ELF (REF_M01/M02/M03): MUST ACCEPT and settle on-chain (confirming the forged proof kills the mutant).
//!
//! Usage: v2_pin5_forged <forge1|forge2|forge3> <pool.so> <noop.so> <unmutated_ver.so> <mutated_ver.so> <out.json>

use anyhow::{anyhow, ensure, Result};
use aspis_core::field::{M31, P};
use aspis_pool::pair_forest_w24::{
    encode_pair_forest_checkpoint_w24_instruction, encode_pair_forest_deposit_w24_instruction,
    encode_pair_forest_initialize_w24_instruction, pool_v1_pair_forest_nullifier_marker_24_address,
};
use aspis_pool::*;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::{f5w24_prover, transport::Variant};
use aspis_statement::pool_v1::f5w24_trace::{
    apply_hiding_noise_24, build_withdrawal_trace_24, path_base_row_24, Trace24,
    INPUT_OCCUPANCY_ROW_24,
};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, IncrementalMerkleTree24, OutputNoteWitness24,
    PairForestCheckpoint24, PairForestLaneState24, PairForestTerminalRequest24,
    PairInputNoteWitness24, PairLeafWitness24, PairLiveSnapshot24,
    PairVerifiedAfterstate24, PaymentPublic24, WithdrawalPublic24,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon2::MERKLE_NODE_COMPRESSION_V3_TWEAK;
use aspis_statement::poseidon24::{
    derive_deposit_salt_24, derive_nullifier_24, derive_output_salts_24, derive_owner_key_24,
    encode_digest24_canonical, merkle_node_compress_24, note_commitment_24,
    pair_forest_global_root_24, permute24_with_quad_trace, Digest24, PAIR_EMPTY_ROOTS_24,
    PAIR_LEAF_COMPRESSION_TWEAK, POSEIDON24_RATE,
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

const POOL: Pubkey = Pubkey::new_from_array([0x41; 32]);
const REGISTRY: Pubkey = Pubkey::new_from_array([0x44; 32]);
const VERIFIER: Pubkey = Pubkey::new_from_array([0x46; 32]);
const VCHECK: Pubkey = Pubkey::new_from_array([0x47; 32]);
const PROOF_KEY: Pubkey = Pubkey::new_from_array([0x48; 32]);
const PAYOUT: Pubkey = Pubkey::new_from_array([9; 32]);
const DEST: Pubkey = Pubkey::new_from_array([6; 32]);
const DOMAIN: [u8; 32] = [0x55; 32];
const POLICY: [u8; 32] = [7; 32];
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);
const STRICT_LIMIT: u32 = 1_299_999;

const PROFILE: [u8; 32] = [
    0xdb, 0x47, 0xc8, 0xa2, 0x3d, 0x29, 0x1b, 0x4f, 0x0e, 0x32, 0x1a, 0xf8, 0x2f, 0xe5, 0x66, 0xee,
    0xe7, 0x98, 0x68, 0xe5, 0x79, 0x13, 0x55, 0xe6, 0x53, 0x78, 0x79, 0x52, 0x97, 0x05, 0x19, 0xef,
];
const RELEASE: [u8; 32] = [
    0x84, 0x7c, 0x81, 0xe2, 0xb6, 0xaa, 0xc3, 0xb1, 0x4f, 0x50, 0x58, 0xb7, 0xb9, 0x77, 0xf4, 0x44,
    0x43, 0x14, 0x62, 0xa4, 0xc2, 0xae, 0x07, 0xc5, 0x87, 0x62, 0xe8, 0x53, 0x76, 0xf1, 0x3b, 0x14,
];

fn addr(p: Pubkey) -> Address {
    Address::new_from_array(p.to_bytes())
}

fn meta(k: Pubkey, s: bool, w: bool) -> AccountMeta {
    if w {
        AccountMeta::new(addr(k), s)
    } else {
        AccountMeta::new_readonly(addr(k), s)
    }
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

fn digest(seed: u32) -> Digest24 {
    core::array::from_fn(|i| {
        M31(((seed.wrapping_mul(17).wrapping_add(i as u32 + 3)) % (P - 1)) + 1)
    })
}

fn make_carrier_payload(withdrawal: bool) -> (Vec<u8>, [u8; 32]) {
    let mut data = vec![0x33u8; 400];
    data[..4].copy_from_slice(&POOL_V1_DELIVERY_CARRIER_MAGIC);
    data[4] = POOL_V2_DELIVERY_CARRIER_VERSION;
    data[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] = if withdrawal { 2 } else { 1 };
    data[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] = 1;
    let d = sha_slices(&[
        POOL_V1_DELIVERY_DIGEST_DOMAIN,
        &data[POOL_V2_DELIVERY_RANGE_START..],
    ]);
    (data, d)
}

fn make_svm(pool_elf: &[u8], payer: &Keypair) -> Result<LiteSVM> {
    let mut s = LiteSVM::new().with_sigverify(true);
    let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    cb.compute_unit_limit = STRICT_LIMIT as u64;
    cb.heap_size = 256 * 1024;
    s = s.with_compute_budget(cb);
    s.warp_to_slot(150);
    s.add_program(addr(POOL), pool_elf)
        .map_err(|e| anyhow!("{e:?}"))?;
    s.set_account(
        payer.pubkey(),
        Account {
            lamports: 100_000_000_000,
            data: vec![],
            owner: addr(SYSTEM),
            executable: false,
            rent_epoch: 0,
        },
    )
    .map_err(|e| anyhow!("{e:?}"))?;
    Ok(s)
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

fn write_perm(
    trace: &mut Trace24,
    block: usize,
    pre: [M31; 24],
    absorb: [M31; POSEIDON24_RATE],
) -> [M31; 24] {
    let base = block * 16;
    let mut rows = [[M31::ZERO; 24]; 12];
    let mut aux = [[M31::ZERO; 3]; 4];
    rows[0] = pre;
    let mut st = pre;
    for lane in 0..POSEIDON24_RATE {
        st[lane] = st[lane].add(absorb[lane]);
        trace.state[lane][base + 12] = absorb[lane];
    }
    permute24_with_quad_trace(&mut st, &mut rows, &mut aux);
    for r in 0..12 {
        for l in 0..24 {
            trace.state[l][base + r] = rows[r][l];
        }
    }
    for q in 0..4 {
        trace.aux[0][base + 2 + q] = aux[q][0];
        trace.aux[1][base + 2 + q] = aux[q][1];
        trace.aux[2][base + 2 + q] = aux[q][2];
    }
    st
}

fn write_node(trace: &mut Trace24, block: usize, left: Digest24, right: Digest24) -> Digest24 {
    let mut pre = [M31::ZERO; 24];
    pre[10..20].copy_from_slice(&right);
    pre[23] = MERKLE_NODE_COMPRESSION_V3_TWEAK;
    let mut absorb = [M31::ZERO; POSEIDON24_RATE];
    absorb[..10].copy_from_slice(&left);
    let out = write_perm(trace, block, pre, absorb);
    core::array::from_fn(|i| out[i])
}

fn write_pair_leaf_raw(
    trace: &mut Trace24,
    block: usize,
    left: Digest24,
    right: Digest24,
    occ: M31,
) -> Digest24 {
    let mut pre = [M31::ZERO; 24];
    pre[10..20].copy_from_slice(&right);
    pre[22] = occ;
    pre[23] = PAIR_LEAF_COMPRESSION_TWEAK;
    let mut absorb = [M31::ZERO; POSEIDON24_RATE];
    absorb[..10].copy_from_slice(&left);
    let out = write_perm(trace, block, pre, absorb);
    core::array::from_fn(|i| out[i])
}

fn ordered(current: Digest24, sibling: Digest24, bit: M31) -> (Digest24, Digest24) {
    if bit == M31::ZERO {
        (current, sibling)
    } else {
        (sibling, current)
    }
}

fn write_path_aux(
    trace: &mut Trace24,
    level: usize,
    bit: M31,
    current: Digest24,
    left: Digest24,
    right: Digest24,
) {
    let base = path_base_row_24(level);
    trace.state[0][base] = bit;
    for l in 0..10 {
        trace.state[1 + l][base] = current[l];
        trace.state[l][base + 1] = left[l];
        trace.state[10 + l][base + 1] = right[l];
    }
}

fn compute_lane_merkle_siblings(
    leaves: &[Digest24],
    leaf_index: usize,
    expected_root: Digest24,
) -> Result<[Digest24; 20]> {
    let mut sibs = [PAIR_EMPTY_ROOTS_24[0]; 20];
    let mut cur: Vec<Digest24> = leaves.to_vec();
    let mut idx = leaf_index;
    for level in 0..20 {
        let sib_idx = idx ^ 1;
        sibs[level] = if sib_idx < cur.len() {
            cur[sib_idx]
        } else {
            PAIR_EMPTY_ROOTS_24[level]
        };
        let parent_count = (cur.len() + 1) / 2;
        let mut next = Vec::with_capacity(parent_count);
        for p in 0..parent_count {
            let left = cur[2 * p];
            let right = if 2 * p + 1 < cur.len() {
                cur[2 * p + 1]
            } else {
                PAIR_EMPTY_ROOTS_24[level]
            };
            next.push(merkle_node_compress_24(&left, &right));
        }
        cur = next;
        idx >>= 1;
    }
    ensure!(cur.len() == 1 && cur[0] == expected_root, "lane root mismatch");
    Ok(sibs)
}

fn compute_super_root_siblings(lane_roots: &[Digest24; 8], lane: usize) -> [Digest24; 3] {
    let s0 = lane_roots[lane ^ 1];
    let l1: [Digest24; 4] =
        core::array::from_fn(|i| merkle_node_compress_24(&lane_roots[2 * i], &lane_roots[2 * i + 1]));
    let s1 = l1[(lane >> 1) ^ 1];
    let l2: [Digest24; 2] =
        core::array::from_fn(|i| merkle_node_compress_24(&l1[2 * i], &l1[2 * i + 1]));
    let s2 = l2[(lane >> 2) ^ 1];
    [s0, s1, s2]
}

fn build_late_append_forged(
    trace: &mut Trace24,
    snapshot: PairLiveSnapshot24,
    output_pair: Digest24,
) -> PairVerifiedAfterstate24 {
    let source = IncrementalMerkleTree24 {
        next_leaf_index: snapshot.next_pair_index,
        root: snapshot.current_root,
        frontier: snapshot.frontier,
    };
    let (next, _) = source.append_one(output_pair).unwrap();
    let mut current = output_pair;
    for level in 0..20 {
        let bit = M31(((snapshot.next_pair_index >> (level as u32)) & 1) as u32);
        let sib = if bit == M31::ZERO {
            PAIR_EMPTY_ROOTS_24[level]
        } else {
            snapshot.frontier[level]
        };
        let (l, r) = ordered(current, sib, bit);
        current = write_node(trace, 34 + level, l, r);
    }
    assert_eq!(current, next.root);
    PairVerifiedAfterstate24 {
        next_pair_index: next.next_leaf_index,
        next_root: next.root,
        next_frontier: next.frontier,
    }
}

fn pair_leaf_raw_digest(left: &Digest24, right: &Digest24, occ: M31) -> Digest24 {
    let mut st = [M31::ZERO; 24];
    st[..10].copy_from_slice(left);
    st[10..20].copy_from_slice(right);
    st[22] = occ;
    st[23] = PAIR_LEAF_COMPRESSION_TWEAK;
    let mut rows = [[M31::ZERO; 24]; 12];
    let mut aux = [[M31::ZERO; 3]; 4];
    permute24_with_quad_trace(&mut st, &mut rows, &mut aux);
    core::array::from_fn(|i| st[i])
}

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().collect();
    ensure!(
        args.len() == 7,
        "usage: v2_pin5_forged <forge1|forge2|forge3> <pool.so> <noop.so> <unmutated_ver.so> <mutated_ver.so> <out.json>"
    );
    let mode = args[1].as_str();
    let pool_elf = fs::read(&args[2])?;
    let noop_elf = fs::read(&args[3])?;
    let unmut_ver_elf = fs::read(&args[4])?;
    let mut_ver_elf = fs::read(&args[5])?;
    let out_path = &args[6];

    let payer = Keypair::new();
    let payer_pk = Pubkey::new_from_array(payer.pubkey().to_bytes());
    let mut s = make_svm(&pool_elf, &payer)?;
    s.add_program(
        addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
        &noop_elf,
    )
    .map_err(|e| anyhow!("{e:?}"))?;

    // Initialize native SOL pool
    let (sol_master, _) = pool_v1_pair_forest_master_address(&POOL, &NATIVE_SOL_ASSET_MINT);
    let sol_lanes: [Pubkey; 8] = core::array::from_fn(|i| {
        pool_v1_pair_forest_lane_address(&POOL, &sol_master, i as u8)
            .unwrap()
            .0
    });
    let (sol_vault, vault_bump) = pool_v1_native_vault_address(&POOL, &sol_master);
    let init = PoolInitializationV1 {
        asset_mint: NATIVE_SOL_ASSET_MINT.to_bytes(),
        token_program: NATIVE_SOL_TOKEN_PROGRAM_ID.to_bytes(),
        deployment_domain: DOMAIN,
        asset_id: M31(1),
        verifier_policy: VerifierPolicyV1 {
            registry_program: REGISTRY.to_bytes(),
            registry_authority: [0; 32],
            policy_binding: POLICY,
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
                | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
        },
    };
    let mut init_accounts = vec![meta(sol_master, false, true)];
    for l in sol_lanes {
        init_accounts.push(meta(l, false, true));
    }
    init_accounts.push(meta(sol_vault, false, true));
    init_accounts.push(meta(payer_pk, true, true));
    init_accounts.push(meta(SYSTEM, false, false));
    let init_ix = Instruction {
        program_id: addr(POOL),
        accounts: init_accounts,
        data: encode_pair_forest_initialize_w24_instruction(&init).unwrap().to_vec(),
    };
    send_signed_multi(&mut s, &[&payer], &[init_ix]).map_err(|e| anyhow!("init: {e}"))?;

    // Set up registry + entry + vcheck + dest + payout
    let loader = solana_program::bpf_loader_upgradeable::id();
    let (reg_key, reg_bump) =
        aspis_pool::registry::pool_v1_verifier_registry_v2_address(&REGISTRY, &sol_master);
    let (ent_key, ent_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(
        &REGISTRY,
        &sol_master,
        &PROFILE,
        &RELEASE,
    );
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
    })
    .unwrap();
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
    })
    .unwrap();
    s.set_account(
        addr(reg_key),
        Account {
            lamports: 10_000_000,
            data: reg_bytes.to_vec(),
            owner: addr(REGISTRY),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    s.set_account(
        addr(ent_key),
        Account {
            lamports: 10_000_000,
            data: ent_bytes.to_vec(),
            owner: addr(REGISTRY),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    s.set_account(
        addr(VCHECK),
        Account {
            lamports: 50_000_000,
            data: vec![0u8; 1768],
            owner: addr(VERIFIER),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    s.set_account(
        addr(DEST),
        Account {
            lamports: 10_000_000,
            data: vec![],
            owner: addr(SYSTEM),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    s.set_account(
        addr(PAYOUT),
        Account {
            lamports: 10_000_000,
            data: vec![],
            owner: addr(SYSTEM),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();

    // 8 deposits + checkpoint 0
    let mut lane_leaves: [Vec<Digest24>; 8] = Default::default();
    let fg_nk = digest(7100);
    let fg_ok = derive_owner_key_24(&fg_nk);
    let fg_salt = derive_deposit_salt_24(0, 0);
    let fg_cm = note_commitment_24(&fg_ok, 1_000, M31(1), &fg_salt);
    for lid in 0..8u8 {
        let ok = if lid == 0 {
            fg_ok
        } else {
            derive_owner_key_24(&digest(7200 + u32::from(lid)))
        };
        let val = if lid == 0 { 1_000u32 } else { 1u32 };
        let lpk = sol_lanes[usize::from(lid)];
        let p0 = pool_v1_root_page_address(&POOL, &lpk, 0).0;
        let ix = Instruction {
            program_id: addr(POOL),
            accounts: vec![
                meta(sol_master, false, false),
                meta(lpk, false, true),
                meta(p0, false, true),
                meta(payer_pk, true, true),
                meta(sol_vault, false, true),
                meta(SYSTEM, false, false),
            ],
            data: encode_pair_forest_deposit_w24_instruction(&ok, val, lid, 0).unwrap().to_vec(),
        };
        send_signed_multi(&mut s, &[&payer], &[ix]).map_err(|e| anyhow!("dep {lid}: {e}"))?;
        let sl = derive_deposit_salt_24(lid, 0);
        let cm = note_commitment_24(&ok, val, M31(1), &sl);
        lane_leaves[usize::from(lid)]
            .push(PairLeafWitness24::single_output(cm).unwrap().leaf_digest());
    }
    let (ckpt0, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &sol_master, 0);
    let mut ckpt_accts = vec![meta(sol_master, false, true)];
    for l in sol_lanes {
        ckpt_accts.push(meta(l, false, false));
    }
    ckpt_accts.push(meta(ckpt0, false, true));
    ckpt_accts.push(meta(payer_pk, true, true));
    ckpt_accts.push(meta(SYSTEM, false, false));
    let ckpt_ix = Instruction {
        program_id: addr(POOL),
        accounts: ckpt_accts,
        data: encode_pair_forest_checkpoint_w24_instruction().to_vec(),
    };
    send_signed_multi(&mut s, &[&payer], &[ckpt_ix]).map_err(|e| anyhow!("ckpt0: {e}"))?;

    let mut ckpt0_state =
        PairForestCheckpoint24::decode(&s.get_account(&addr(ckpt0)).unwrap().data).unwrap();
    let mut ckpt0_roots: [Digest24; 8] = core::array::from_fn(|i| {
        PairForestLaneState24::decode(&s.get_account(&addr(sol_lanes[i])).unwrap().data)
            .unwrap()
            .tree
            .root
    });

    let fg_nf = derive_nullifier_24(&fg_nk, &fg_salt);
    let (fg_chg_salt, _) = derive_output_salts_24(&fg_nk, &fg_salt);
    let nf_bytes = encode_digest24_canonical(&fg_nf);
    let (b1_marker, _) =
        pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &sol_master, &nf_bytes)
            .map_err(|e| anyhow!("{e:?}"))?;
    let out_lane = pair_forest_output_lane_24(&fg_nf).unwrap();
    let lane_key = sol_lanes[usize::from(out_lane)];
    let (page_key, page_bump) = pool_v1_root_page_address(&POOL, &lane_key, 0);
    let live_lane =
        PairForestLaneState24::decode(&s.get_account(&addr(lane_key)).unwrap().data).unwrap();
    let snapshot = PairLiveSnapshot24 {
        pool: sol_master.to_bytes(),
        deployment_domain: DOMAIN,
        sequence: live_lane.tree.next_leaf_index,
        next_pair_index: live_lane.tree.next_leaf_index,
        current_root: live_lane.tree.root,
        frontier: live_lane.tree.frontier,
    };

    let chg_ok = digest(7301);
    let (w_carrier, w_dd) = make_carrier_payload(true);
    let w_chg = OutputNoteWitness24 {
        owner_key: chg_ok,
        value: 563,
    };

    let (ftrace, fstmt, pub_w) = match mode {
        "forge1" => {
            // Spend empty slot 1 of an occ=0 pair leaf: left = other_cm, right = fg_cm, occ = 0, selected_second = 1.
            let other_cm = note_commitment_24(&digest(8888), 500, M31(1), &digest(8889));
            // Start from valid two_outputs (occ=1, selected_second=true) to get clean surrounding trace
            let pl_occ1 = PairLeafWitness24::two_outputs(other_cm, fg_cm).unwrap();
            let (tree_occ1, _) = IncrementalMerkleTree24::empty()
                .append_one(pl_occ1.leaf_digest())
                .unwrap();
            let mut roots_occ1 = ckpt0_roots;
            roots_occ1[0] = tree_occ1.root;
            let mem_sibs_occ1 =
                compute_lane_merkle_siblings(&[pl_occ1.leaf_digest()], 0, tree_occ1.root)?;
            let super_sibs = compute_super_root_siblings(&roots_occ1, 0);
            let input_w = PairInputNoteWitness24 {
                nullifier_key: fg_nk,
                value: 1_000,
                salt: fg_salt,
                pair_leaf: pl_occ1,
                selected_second: true,
                membership_siblings: mem_sibs_occ1,
                membership_index: 0,
                input_lane: 0,
                super_root_siblings: super_sibs,
            };
            let base_pub_w = WithdrawalPublic24 {
                pool: sol_master.to_bytes(),
                deployment_domain: DOMAIN,
                anchor_sequence: 0,
                anchor_root: pair_forest_global_root_24(&roots_occ1),
                nullifier: fg_nf,
                asset_id: M31(1),
                amount: 400,
                destination_token_account: DEST.to_bytes(),
                change_commitment: note_commitment_24(&chg_ok, 563, M31(1), &fg_chg_salt),
                fee_amount: 37,
                fee_payout_token_account: PAYOUT.to_bytes(),
                delivery_digest: w_dd,
            };
            let (mut tr, mut st) = build_withdrawal_trace_24(
                &base_pub_w,
                &input_w,
                &w_chg,
                snapshot,
                out_lane,
                0,
            )
            .map_err(|_| anyhow!("base forge1 trace"))?;

            // Now patch Block 4 to occ = 0 (with same left = other_cm, right = fg_cm), recompute Merkle path & anchor root
            let forged_leaf = write_pair_leaf_raw(&mut tr, 4, other_cm, fg_cm, M31::ZERO);
            ensure!(forged_leaf == pair_leaf_raw_digest(&other_cm, &fg_cm, M31::ZERO));
            let mut cur = forged_leaf;
            for level in 0..20 {
                let sib = PAIR_EMPTY_ROOTS_24[level];
                write_path_aux(&mut tr, 1 + level, M31::ZERO, cur, cur, sib);
                cur = write_node(&mut tr, 5 + level, cur, sib);
            }
            ckpt0_roots[0] = cur;
            for level in 0..3 {
                let sib = super_sibs[level];
                write_path_aux(&mut tr, 21 + level, M31::ZERO, cur, cur, sib);
                cur = write_node(&mut tr, 54 + level, cur, sib);
            }
            ensure!(cur == pair_forest_global_root_24(&ckpt0_roots));
            // Row 1017: occ = 0, selected_second = 1
            tr.state[0][INPUT_OCCUPANCY_ROW_24] = M31::ZERO;
            tr.state[1][INPUT_OCCUPANCY_ROW_24] = M31::ONE;
            apply_hiding_noise_24(&mut tr, HOST_HASH, &[0xa1; 32]);

            // Update synthetic ckpt0 on-chain and statement anchor_root
            ckpt0_state.global_root = cur;
            let mut ck_acct = s.get_account(&addr(ckpt0)).unwrap();
            ck_acct.data = ckpt0_state.encode().to_vec();
            s.set_account(addr(ckpt0), ck_acct).unwrap();

            let mut pub_w = base_pub_w;
            pub_w.anchor_root = cur;
            st.payment = PaymentPublic24::Withdrawal(pub_w);
            (tr, st, pub_w)
        }
        "forge2" => {
            // Spend slot 0 of a non-boolean occ = M31(2) pair leaf: left = fg_cm, right = 0^10, occ = 2, selected_second = 0.
            let mem_sibs = compute_lane_merkle_siblings(&lane_leaves[0], 0, ckpt0_roots[0])?;
            let super_sibs = compute_super_root_siblings(&ckpt0_roots, 0);
            let input_w = PairInputNoteWitness24 {
                nullifier_key: fg_nk,
                value: 1_000,
                salt: fg_salt,
                pair_leaf: PairLeafWitness24::single_output(fg_cm).unwrap(),
                selected_second: false,
                membership_siblings: mem_sibs,
                membership_index: 0,
                input_lane: 0,
                super_root_siblings: super_sibs,
            };
            let base_pub_w = WithdrawalPublic24 {
                pool: sol_master.to_bytes(),
                deployment_domain: DOMAIN,
                anchor_sequence: 0,
                anchor_root: ckpt0_state.global_root,
                nullifier: fg_nf,
                asset_id: M31(1),
                amount: 400,
                destination_token_account: DEST.to_bytes(),
                change_commitment: note_commitment_24(&chg_ok, 563, M31(1), &fg_chg_salt),
                fee_amount: 37,
                fee_payout_token_account: PAYOUT.to_bytes(),
                delivery_digest: w_dd,
            };
            let (mut tr, mut st) = build_withdrawal_trace_24(
                &base_pub_w,
                &input_w,
                &w_chg,
                snapshot,
                out_lane,
                0,
            )
            .map_err(|_| anyhow!("base forge2 trace"))?;

            // Patch Block 4 to occ = M31(2), recompute Merkle path & anchor root
            let forged_leaf = write_pair_leaf_raw(&mut tr, 4, fg_cm, [M31::ZERO; 10], M31(2));
            let mut cur = forged_leaf;
            for level in 0..20 {
                let sib = PAIR_EMPTY_ROOTS_24[level];
                write_path_aux(&mut tr, 1 + level, M31::ZERO, cur, cur, sib);
                cur = write_node(&mut tr, 5 + level, cur, sib);
            }
            ckpt0_roots[0] = cur;
            for level in 0..3 {
                let sib = super_sibs[level];
                write_path_aux(&mut tr, 21 + level, M31::ZERO, cur, cur, sib);
                cur = write_node(&mut tr, 54 + level, cur, sib);
            }
            ensure!(cur == pair_forest_global_root_24(&ckpt0_roots));
            // Row 1017: occ = 2, selected_second = 0
            tr.state[0][INPUT_OCCUPANCY_ROW_24] = M31(2);
            tr.state[1][INPUT_OCCUPANCY_ROW_24] = M31::ZERO;
            apply_hiding_noise_24(&mut tr, HOST_HASH, &[0xa2; 32]);

            // Update synthetic ckpt0 on-chain and statement anchor_root
            ckpt0_state.global_root = cur;
            let mut ck_acct = s.get_account(&addr(ckpt0)).unwrap();
            ck_acct.data = ckpt0_state.encode().to_vec();
            s.set_account(addr(ckpt0), ck_acct).unwrap();

            let mut pub_w = base_pub_w;
            pub_w.anchor_root = cur;
            st.payment = PaymentPublic24::Withdrawal(pub_w);
            (tr, st, pub_w)
        }
        "forge3" => {
            // Genuine on-chain ckpt0 (no synthetic checkpoint!): Withdrawal writing non-zero evil_cm into Block 33 lanes 10..20 with occ = 0.
            let mem_sibs = compute_lane_merkle_siblings(&lane_leaves[0], 0, ckpt0_roots[0])?;
            let super_sibs = compute_super_root_siblings(&ckpt0_roots, 0);
            let input_w = PairInputNoteWitness24 {
                nullifier_key: fg_nk,
                value: 1_000,
                salt: fg_salt,
                pair_leaf: PairLeafWitness24::single_output(fg_cm).unwrap(),
                selected_second: false,
                membership_siblings: mem_sibs,
                membership_index: 0,
                input_lane: 0,
                super_root_siblings: super_sibs,
            };
            let pub_w = WithdrawalPublic24 {
                pool: sol_master.to_bytes(),
                deployment_domain: DOMAIN,
                anchor_sequence: 0,
                anchor_root: ckpt0_state.global_root,
                nullifier: fg_nf,
                asset_id: M31(1),
                amount: 400,
                destination_token_account: DEST.to_bytes(),
                change_commitment: note_commitment_24(&chg_ok, 563, M31(1), &fg_chg_salt),
                fee_amount: 37,
                fee_payout_token_account: PAYOUT.to_bytes(),
                delivery_digest: w_dd,
            };
            let (mut tr, mut st) = build_withdrawal_trace_24(
                &pub_w,
                &input_w,
                &w_chg,
                snapshot,
                out_lane,
                0,
            )
            .map_err(|_| anyhow!("base forge3 trace"))?;

            let evil_cm = note_commitment_24(&digest(9991), 999_999, M31(1), &digest(9992));
            let forged_out_leaf =
                write_pair_leaf_raw(&mut tr, 33, pub_w.change_commitment, evil_cm, M31::ZERO);
            let aft = build_late_append_forged(&mut tr, snapshot, forged_out_leaf);
            apply_hiding_noise_24(&mut tr, HOST_HASH, &[0xa3; 32]);
            st.transition.candidate_afterstate = aft;
            (tr, st, pub_w)
        }
        other => return Err(anyhow!("unknown mode: {other}")),
    };

    // Prove the forged trace using this binary's weakened AIR prover!
    let (forged_proof, _, _) = f5w24_prover::prove_f5w24_fixture_with_ranks(
        &fstmt,
        &ftrace,
        Variant::S2,
        HOST_HASH,
        &[0xb7u8; 32],
    )
    .map_err(|e| anyhow!("forged prover failed for {mode}: {e:?}"))?;
    ensure!(
        forged_proof.len() == 65_372 && &forged_proof[..8] == b"ASPIS5F5",
        "unexpected forged proof len={} magic={:?}",
        forged_proof.len(),
        &forged_proof[..8]
    );
    let proof_sha = sha_hex(&forged_proof);

    let mut proof_acct = Vec::with_capacity(848 + forged_proof.len());
    proof_acct.extend_from_slice(&fstmt.transition.candidate_afterstate.encode());
    proof_acct.extend_from_slice(&forged_proof);
    s.set_account(
        addr(PROOF_KEY),
        Account {
            lamports: 500_000_000,
            data: proof_acct,
            owner: addr(SYSTEM),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();

    let w_carrier_ix = Instruction {
        program_id: addr(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
        accounts: vec![meta(payer_pk, true, false)],
        data: w_carrier,
    };
    let req = PairForestTerminalRequest24 {
        verifier_profile: PROFILE,
        verifier_release: RELEASE,
        pool: POOL.to_bytes(),
        output_lane: out_lane,
        checkpoint_sequence: 0,
        payment: PaymentPublic24::Withdrawal(pub_w),
    };
    let mut ix_data = req.encode().unwrap().to_vec();
    ix_data.extend_from_slice(&[page_bump, 0u8, 0u8, vault_bump]);
    let wd_ix = Instruction {
        program_id: addr(POOL),
        accounts: vec![
            meta(sol_master, false, false),
            meta(ckpt0, false, false),
            meta(lane_key, false, true),
            meta(page_key, false, true),
            meta(b1_marker, false, true),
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
        data: ix_data,
    };
    let protected = [
        sol_master, ckpt0, lane_key, page_key, b1_marker, sol_vault, DEST, PAYOUT,
    ];

    // 1. Test against UNMUTATED candidate verifier ELF: MUST REJECT inside verifier CPI, state unchanged!
    let mut s_unmut = s.clone();
    s_unmut
        .add_program(addr(VERIFIER), &unmut_ver_elf)
        .map_err(|e| anyhow!("{e:?}"))?;
    let before: Vec<_> = protected
        .iter()
        .map(|k| s_unmut.get_account(&addr(*k)))
        .collect();
    let unmut_res = send_signed_multi(&mut s_unmut, &[&payer], &[w_carrier_ix.clone(), wd_ix.clone()]);
    ensure!(
        unmut_res.is_err(),
        "{mode}: UNMUTATED candidate verifier ACCEPTED forged proof!"
    );
    let unmut_err = unmut_res.unwrap_err();
    ensure!(
        unmut_err.contains(&format!("{} invoke [2]", VERIFIER)),
        "{mode}: unmutated rejection did not occur inside verifier CPI: {unmut_err}"
    );
    let after: Vec<_> = protected
        .iter()
        .map(|k| s_unmut.get_account(&addr(*k)))
        .collect();
    ensure!(
        before == after,
        "{mode}: unmutated rejection mutated protected account!"
    );

    // 2. Test against MUTATED verifier ELF: MUST ACCEPT and settle on-chain!
    let mut s_mut = s.clone();
    s_mut
        .add_program(addr(VERIFIER), &mut_ver_elf)
        .map_err(|e| anyhow!("{e:?}"))?;
    let dest_before = s_mut.get_account(&addr(DEST)).unwrap().lamports;
    let mut_cu = send_signed_multi(&mut s_mut, &[&payer], &[w_carrier_ix, wd_ix])
        .map_err(|e| anyhow!("{mode}: MUTATED verifier unexpectedly rejected forged proof: {e}"))?;
    let dest_after = s_mut.get_account(&addr(DEST)).unwrap().lamports;
    ensure!(
        dest_after == dest_before + 400_000_000,
        "{mode}: mutated verifier accepted without settling 400_000_000 lamports (delta={})",
        dest_after.saturating_sub(dest_before)
    );

    let report = serde_json::json!({
        "mode": mode,
        "forged_proof_bytes": forged_proof.len(),
        "forged_proof_sha256": proof_sha,
        "unmutated_verifier_sha256": sha_hex(&unmut_ver_elf),
        "mutated_verifier_sha256": sha_hex(&mut_ver_elf),
        "unmutated_rejected": true,
        "unmutated_verifier_cpi_reached": true,
        "unmutated_state_unchanged": true,
        "unmutated_error_head": unmut_err.lines().take(2).collect::<Vec<_>>().join(" | "),
        "mutated_accepted": true,
        "mutated_cu": mut_cu,
        "mutated_dest_delta_lamports": dest_after - dest_before,
    });
    fs::write(out_path, serde_json::to_string_pretty(&report)? + "\n")?;
    println!(
        "FORGED_OK {mode}: proof={} ({}B) | unmutated=REJECTED(cpi,unchanged) | mutated=ACCEPTED(CU={mut_cu}, +{} lamports)",
        &proof_sha[..16],
        forged_proof.len(),
        dest_after - dest_before
    );
    Ok(())
}
