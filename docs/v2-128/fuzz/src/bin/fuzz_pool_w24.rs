//! Mutation and structure-aware fuzzer for Aspis V2-PIN-5R Pool instruction-data
//! parsing (`AS2I`, `AS2D` v2 derived-salt, `AS2C`, `ASQ2`) and top-level
//! `process_instruction` dispatch with adversarial account vectors.
//!
//! Covers:
//!   - `decode_pair_forest_initialize_w24_instruction` (+ encode round-trip)
//!   - `decode_pair_forest_deposit_w24_instruction` (`AS2D` v2: 64-byte header,
//!     `lane_id < 8`, `expected_leaf_index < 2^20`, payload lengths 0..=512, 513+)
//!   - `decode_pair_forest_checkpoint_w24_instruction`
//!   - `PairForestTerminalRequest24::decode` + `ASQ2` length/hint/F4 validation
//!   - `PaymentPublic24::decode` (`ASP24PT1` / `ASP24WD1`, incl. zero change value)
//!   - `PairForestLaneState24::decode` (v3) and `PairForestCheckpoint24::decode` (v3, `ASPF24C3`)
//!   - `aspis_pool::processor::process_instruction` across all magics and account layouts

use aspis_core::field::{M31, P};
use aspis_pool::pair_forest_w24::{
    decode_pair_forest_checkpoint_w24_instruction, decode_pair_forest_deposit_w24_instruction,
    decode_pair_forest_initialize_w24_instruction, encode_pair_forest_checkpoint_w24_instruction,
    encode_pair_forest_deposit_w24_instruction_with_payload,
    encode_pair_forest_initialize_w24_instruction, POOL_V24_CHECKPOINT_INSTRUCTION_BYTES,
    POOL_V24_CHECKPOINT_MAGIC, POOL_V24_DEPOSIT_HEADER_BYTES,
    POOL_V24_DEPOSIT_INSTRUCTION_VERSION, POOL_V24_DEPOSIT_MAGIC, POOL_V24_INITIALIZE_MAGIC,
    W24_BUMP_HINTS_BYTES,
};
use aspis_pool::processor::process_instruction;
use aspis_pool::state::PoolInitializationV1;
use aspis_statement::pool_v1::f5w24_types::{
    PairForestCheckpoint24, PairForestLaneState24, PairForestTerminalRequest24, PaymentPublic24,
    PrivateTransferPublic24, WithdrawalPublic24, CHECKPOINT_ACCOUNT_24_VERSION,
    LANE_ACCOUNT_24_VERSION, PAIR_CAPACITY_24, PAYMENT_STATEMENT_24_BYTES,
    TERMINAL_REQUEST_24_BYTES,
};
use aspis_statement::pool_v1::{
    VerifierPolicyV1, POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
    POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
};
use aspis_statement::poseidon24::{digest24_canonical, Digest24, PAIR_EMPTY_ROOTS_24};
use aspis_statement::VALUE_LIMIT;
use aspis_v2_fuzz::rng::{load_corpus, minimize_bytes, mutate_bytes, save_crash, Coverage, FuzzConfig, Rng};
use solana_program::account_info::AccountInfo;
use solana_program::clock::Epoch;
use solana_program::pubkey::Pubkey;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::time::Instant;

const ASQ2_MAGIC: [u8; 4] = *b"ASQ2";
const ASQ2_BYTES: usize = TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES; // 433
const MAX_PAYLOAD: usize = 512;

fn sample_init_bytes() -> Vec<u8> {
    let init = PoolInitializationV1 {
        asset_mint: [0x33; 32],
        token_program: aspis_pool::vault::LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes(),
        asset_id: M31(1),
        deployment_domain: [0x11; 32],
        verifier_policy: VerifierPolicyV1 {
            registry_program: [0x55; 32],
            registry_authority: [0; 32],
            policy_binding: [0x66; 32],
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
                | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
        },
    };
    encode_pair_forest_initialize_w24_instruction(&init)
        .expect("encode AS2I")
        .to_vec()
}

fn sample_init_sol_bytes() -> Vec<u8> {
    let init = PoolInitializationV1 {
        asset_mint: aspis_pool::vault::NATIVE_SOL_ASSET_MINT.to_bytes(),
        token_program: aspis_pool::vault::NATIVE_SOL_TOKEN_PROGRAM_ID.to_bytes(),
        asset_id: M31(0),
        deployment_domain: [0x11; 32],
        verifier_policy: VerifierPolicyV1 {
            registry_program: [0x55; 32],
            registry_authority: [0; 32],
            policy_binding: [0x66; 32],
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
                | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
        },
    };
    encode_pair_forest_initialize_w24_instruction(&init)
        .expect("encode AS2I SOL")
        .to_vec()
}

fn sample_digest(tag: u32) -> Digest24 {
    core::array::from_fn(|i| M31((tag + i as u32) % P))
}

fn sample_asq2_transfer(fee_amount: u32, hints: [u8; 4]) -> Vec<u8> {
    let req = PairForestTerminalRequest24 {
        verifier_profile: [0x11; 32],
        verifier_release: [0x22; 32],
        pool: [0x33; 32],
        output_lane: 2,
        checkpoint_sequence: 5,
        payment: PaymentPublic24::PrivateTransfer(PrivateTransferPublic24 {
            pool: [0x33; 32],
            deployment_domain: [0x44; 32],
            anchor_sequence: 5,
            asset_id: M31(1),
            anchor_root: PAIR_EMPTY_ROOTS_24[20],
            nullifier: sample_digest(100),
            recipient_commitment: sample_digest(200),
            change_commitment: sample_digest(300),
            fee_amount,
            fee_payout_token_account: if fee_amount > 0 { [0x55; 32] } else { [0u8; 32] },
            delivery_digest: [0x66; 32],
        }),
    };
    let mut out = req.encode().expect("encode ASQ2 transfer").to_vec();
    out.extend_from_slice(&hints);
    out
}

fn sample_asq2_withdrawal(fee_amount: u32, hints: [u8; 4]) -> Vec<u8> {
    let req = PairForestTerminalRequest24 {
        verifier_profile: [0x11; 32],
        verifier_release: [0x22; 32],
        pool: [0x33; 32],
        output_lane: 1,
        checkpoint_sequence: 7,
        payment: PaymentPublic24::Withdrawal(WithdrawalPublic24 {
            pool: [0x33; 32],
            deployment_domain: [0x44; 32],
            anchor_sequence: 7,
            asset_id: M31(1),
            anchor_root: PAIR_EMPTY_ROOTS_24[20],
            nullifier: sample_digest(400),
            amount: 500_000,
            destination_token_account: [0x77; 32],
            change_commitment: sample_digest(500),
            fee_amount,
            fee_payout_token_account: if fee_amount > 0 { [0x88; 32] } else { [0u8; 32] },
            delivery_digest: [0x99; 32],
        }),
    };
    let mut out = req.encode().expect("encode ASQ2 withdrawal").to_vec();
    out.extend_from_slice(&hints);
    out
}

fn build_seed_corpus() -> Vec<Vec<u8>> {
    let owner = sample_digest(10);
    let mut seeds = Vec::new();
    // Valid AS2I (SPL and native SOL)
    seeds.push(sample_init_bytes());
    seeds.push(sample_init_sol_bytes());
    // Valid AS2D v2 with 0, 32, and 512 byte payloads across lanes and leaf indices
    seeds.push(
        encode_pair_forest_deposit_w24_instruction_with_payload(&owner, 1, 0, 0, &[]).unwrap(),
    );
    seeds.push(
        encode_pair_forest_deposit_w24_instruction_with_payload(
            &owner,
            1_000_000,
            3,
            42,
            &[0xab; 32],
        )
        .unwrap(),
    );
    seeds.push(
        encode_pair_forest_deposit_w24_instruction_with_payload(
            &owner,
            VALUE_LIMIT - 1,
            7,
            PAIR_CAPACITY_24 - 1,
            &[0xcd; MAX_PAYLOAD],
        )
        .unwrap(),
    );
    // Zero-commitment owner key probe (B3 allows cm[9] == 0 and zero limbs)
    let zero_owner = [M31::ZERO; 10];
    seeds.push(
        encode_pair_forest_deposit_w24_instruction_with_payload(&zero_owner, 10, 1, 0, &[])
            .unwrap(),
    );
    // Legacy AS2D v1 96-byte header shape (must be rejected)
    let mut legacy_v1 = vec![0u8; 96];
    legacy_v1[0..4].copy_from_slice(&POOL_V24_DEPOSIT_MAGIC);
    legacy_v1[4] = 1;
    legacy_v1[6] = 24;
    seeds.push(legacy_v1);
    // Out-of-range lane_id == 8 and expected_leaf_index == PAIR_CAPACITY_24
    let mut bad_lane =
        encode_pair_forest_deposit_w24_instruction_with_payload(&owner, 100, 0, 0, &[]).unwrap();
    bad_lane[52] = 8;
    seeds.push(bad_lane);
    let mut bad_idx =
        encode_pair_forest_deposit_w24_instruction_with_payload(&owner, 100, 0, 0, &[]).unwrap();
    bad_idx[56..64].copy_from_slice(&PAIR_CAPACITY_24.to_le_bytes());
    seeds.push(bad_idx);
    // Valid AS2C
    seeds.push(encode_pair_forest_checkpoint_w24_instruction().to_vec());
    // Valid ASQ2 transfer/withdrawal fee 0 & 37
    seeds.push(sample_asq2_transfer(0, [255, 254, 0, 0]));
    seeds.push(sample_asq2_transfer(37, [255, 254, 253, 252]));
    seeds.push(sample_asq2_withdrawal(0, [255, 254, 253, 252]));
    seeds.push(sample_asq2_withdrawal(37, [255, 254, 253, 252]));
    // Legacy 5-byte marker_bump layout (must be rejected)
    let mut legacy5 = sample_asq2_withdrawal(37, [255, 254, 253, 252]);
    legacy5.push(251);
    seeds.push(legacy5);
    // F4: zero-fee transfer with nonzero vault hints
    seeds.push(sample_asq2_transfer(0, [255, 254, 1, 0]));
    // Empty & short
    seeds.push(Vec::new());
    seeds.push(b"AS2".to_vec());
    // Bad AS2D v2 payload length 513
    let mut bad_dep = encode_pair_forest_deposit_w24_instruction_with_payload(
        &owner,
        100,
        2,
        0,
        &[0u8; MAX_PAYLOAD],
    )
    .unwrap();
    bad_dep[54..56].copy_from_slice(&513u16.to_le_bytes());
    bad_dep.push(0);
    seeds.push(bad_dep);
    seeds
}

fn check_codecs(bytes: &[u8], cov: &mut Coverage) {
    // 1. AS2I
    match decode_pair_forest_initialize_w24_instruction(bytes) {
        Ok(init) => {
            cov.mark(0);
            assert!(init.asset_id.0 < P, "accepted non-canonical AS2I asset_id");
            let re = encode_pair_forest_initialize_w24_instruction(&init)
                .expect("accepted AS2I failed re-encode");
            assert_eq!(&re[..], bytes, "AS2I round-trip mismatch");
        }
        Err(_) => {
            cov.mark(1);
        }
    }

    // 2. AS2D v2 (64-byte header, derived salt, explicit lane and expected leaf index)
    match decode_pair_forest_deposit_w24_instruction(bytes) {
        Ok(req) => {
            cov.mark(2);
            assert!(bytes.len() >= POOL_V24_DEPOSIT_HEADER_BYTES);
            assert_eq!(bytes[4], POOL_V24_DEPOSIT_INSTRUCTION_VERSION);
            assert_eq!(bytes[5], 0);
            assert_eq!(bytes[6], 24);
            assert_eq!(bytes[7], 0);
            assert_eq!(bytes[53], 0);
            let plen = usize::from(req.encrypted_note_payload_len);
            assert!(plen <= MAX_PAYLOAD, "accepted AS2D payload > 512");
            assert_eq!(bytes.len(), POOL_V24_DEPOSIT_HEADER_BYTES + plen);
            assert!(
                req.amount > 0 && req.amount < VALUE_LIMIT,
                "accepted invalid AS2D amount"
            );
            assert!(digest24_canonical(&req.owner_key));
            assert!(usize::from(req.lane_id) < 8, "accepted AS2D lane_id >= 8");
            assert!(
                req.expected_leaf_index < PAIR_CAPACITY_24,
                "accepted AS2D expected_leaf_index >= capacity"
            );
            let re = encode_pair_forest_deposit_w24_instruction_with_payload(
                &req.owner_key,
                req.amount,
                req.lane_id,
                req.expected_leaf_index,
                &bytes[POOL_V24_DEPOSIT_HEADER_BYTES..],
            )
            .expect("accepted AS2D v2 failed re-encode");
            assert_eq!(re.as_slice(), bytes, "AS2D v2 round-trip mismatch");
        }
        Err(_) => {
            cov.mark(3);
        }
    }

    // 3. AS2C
    match decode_pair_forest_checkpoint_w24_instruction(bytes) {
        Ok(()) => {
            cov.mark(4);
            assert_eq!(bytes.len(), POOL_V24_CHECKPOINT_INSTRUCTION_BYTES);
            assert_eq!(bytes, &encode_pair_forest_checkpoint_w24_instruction());
        }
        Err(_) => {
            cov.mark(5);
        }
    }

    // 4. ASQ2 request + payment statement + length check
    if bytes.len() == ASQ2_BYTES {
        match PairForestTerminalRequest24::decode(&bytes[..TERMINAL_REQUEST_24_BYTES]) {
            Ok(req) => {
                cov.mark(6);
                let re = req.encode().expect("accepted ASQ2 request failed re-encode");
                assert_eq!(&re[..], &bytes[..TERMINAL_REQUEST_24_BYTES], "ASQ2 request round-trip mismatch");
            }
            Err(()) => {
                cov.mark(7);
            }
        }
    } else if bytes.len() == TERMINAL_REQUEST_24_BYTES {
        if PairForestTerminalRequest24::decode(bytes).is_ok() {
            cov.mark(8);
        }
    } else if bytes.len() == PAYMENT_STATEMENT_24_BYTES {
        if PaymentPublic24::decode(bytes).is_ok() {
            cov.mark(9);
        }
    } else {
        cov.mark(10);
    }

    // 5. Account decoders (lane v3 & checkpoint v3)
    if let Ok(lane) = PairForestLaneState24::decode(bytes) {
        assert_eq!(bytes[8], LANE_ACCOUNT_24_VERSION);
        assert_eq!(&lane.encode()[..], bytes);
        cov.mark(11);
    }
    if let Ok(ckpt) = PairForestCheckpoint24::decode(bytes) {
        assert_eq!(bytes[8], CHECKPOINT_ACCOUNT_24_VERSION);
        assert_eq!(&ckpt.encode()[..], bytes);
        cov.mark(12);
    }
}

fn dispatch_with_accounts(program_id: &Pubkey, data: &[u8], rng: &mut Rng, cov: &mut Coverage) {
    let n_accts = rng.usize(12);
    let mut keys: Vec<Pubkey> = Vec::with_capacity(n_accts);
    let mut owners: Vec<Pubkey> = Vec::with_capacity(n_accts);
    let mut lamports: Vec<u64> = Vec::with_capacity(n_accts);
    let mut datas: Vec<Vec<u8>> = Vec::with_capacity(n_accts);
    let mut signers: Vec<bool> = Vec::with_capacity(n_accts);
    let mut writables: Vec<bool> = Vec::with_capacity(n_accts);

    for i in 0..n_accts {
        let mut kb = [0u8; 32];
        kb[0] = i as u8;
        kb[1] = rng.next_u8();
        keys.push(if rng.usize(8) == 0 && !keys.is_empty() {
            keys[0] // duplicate key probe
        } else {
            Pubkey::new_from_array(kb)
        });
        owners.push(match rng.usize(4) {
            0 => *program_id,
            1 => solana_sdk_ids::system_program::ID,
            _ => Pubkey::new_from_array([0xaa; 32]),
        });
        lamports.push(if rng.bool() { 10_000_000 } else { 0 });
        let dlen = match rng.usize(4) {
            0 => 0,
            1 => 80,
            2 => 200,
            _ => rng.usize(128),
        };
        let mut d = vec![0u8; dlen];
        if dlen >= 8 && rng.bool() {
            d[..8].copy_from_slice(b"ASPF24M1");
        }
        datas.push(d);
        signers.push(rng.bool());
        writables.push(rng.bool());
    }

    let mut acct_infos: Vec<AccountInfo<'_>> = Vec::with_capacity(n_accts);
    // Safety: lifetimes are local to this call; lamports and datas stay pinned until after dispatch.
    for i in 0..n_accts {
        let l_ptr: *mut u64 = &mut lamports[i];
        let d_ptr: *mut [u8] = datas[i].as_mut_slice();
        let info = unsafe {
            AccountInfo::new(
                &keys[i],
                signers[i],
                writables[i],
                &mut *l_ptr,
                &mut *d_ptr,
                &owners[i],
                false,
                Epoch::default(),
            )
        };
        acct_infos.push(info);
    }

    let res = process_instruction(program_id, &acct_infos, data);
    if res.is_ok() {
        cov.mark(20);
    } else {
        cov.mark(21);
    }
}

fn main() {
    let cfg = FuzzConfig::from_args(10_000_000, 1800, 0xA52D_5B60_0003_0003);
    let mut rng = Rng::from_seed(cfg.seed);
    let mut cov = Coverage::new(38);
    let program_id = Pubkey::new_from_array([0x42; 32]);
    let mut corpus = build_seed_corpus();

    for (_name, bytes) in load_corpus(cfg.corpus_dir.as_deref()) {
        if bytes.len() <= 1024 {
            corpus.push(bytes);
        }
    }

    let start = Instant::now();
    let mut execs: u64 = 0;
    let mut dispatch_execs: u64 = 0;
    let mut crashes: u64 = 0;
    let mut buf = Vec::with_capacity(1024);

    // Seed sweep
    for seed in &corpus {
        let mut c_seed = cov.clone();
        let res = catch_unwind(AssertUnwindSafe(|| {
            check_codecs(seed, &mut c_seed);
            dispatch_with_accounts(&program_id, seed, &mut rng, &mut c_seed);
        }));
        cov = c_seed;
        if res.is_err() {
            crashes += 1;
            let _ = save_crash(&cfg.crash_dir, "pool_seed_crash", seed);
        }
        execs += 1;
        dispatch_execs += 1;
    }

    while execs < cfg.execs && start.elapsed().as_secs() < cfg.max_secs && crashes == 0 {
        let seed_idx = rng.usize(corpus.len());
        buf.clear();
        if rng.usize(16) == 0 {
            let len = match rng.usize(6) {
                0 => 0,
                1 => 8,
                2 => 96,
                3 => 184,
                4 => ASQ2_BYTES,
                _ => rng.usize(700),
            };
            buf.resize(len, 0);
            rng.fill_bytes(&mut buf);
        } else {
            buf.extend_from_slice(&corpus[seed_idx]);
            mutate_bytes(&mut rng, &mut buf, &corpus, 768, 5);
        }

        // Keep magic tags targeted so decoder internals are hit frequently.
        if rng.usize(3) == 0 && buf.len() >= 4 {
            let m = match rng.usize(8) {
                0 => POOL_V24_INITIALIZE_MAGIC,
                1 => POOL_V24_DEPOSIT_MAGIC,
                2 => POOL_V24_CHECKPOINT_MAGIC,
                3 => ASQ2_MAGIC,
                4 => *b"AS8I",
                5 => *b"AS8D",
                6 => *b"AS8C",
                _ => *b"ASQ8",
            };
            buf[0..4].copy_from_slice(&m);
            cov.mark(30 + (execs as usize % 8));
        }

        let do_dispatch = (execs & 7) == 0;
        let res = catch_unwind(AssertUnwindSafe(|| {
            check_codecs(&buf, &mut cov);
            if do_dispatch {
                dispatch_with_accounts(&program_id, &buf, &mut rng, &mut cov);
                dispatch_execs += 1;
            }
        }));
        if res.is_err() {
            crashes += 1;
            let min = minimize_bytes(buf.clone(), |cand| {
                let mut tmp = Coverage::new(64);
                let mut r_tmp = Rng::from_seed(0);
                catch_unwind(AssertUnwindSafe(|| {
                    check_codecs(cand, &mut tmp);
                    dispatch_with_accounts(&program_id, cand, &mut r_tmp, &mut tmp);
                }))
                .is_err()
            });
            let _ = save_crash(&cfg.crash_dir, &format!("pool_crash_{crashes}"), &min);
            break;
        }
        execs += 1;
    }

    let elapsed = start.elapsed().as_secs_f64();
    let rate = if elapsed > 0.0 { execs as f64 / elapsed } else { 0.0 };
    let json = format!(
        "{{\n  \"target\": \"fuzz_pool_w24\",\n  \"seed\": {},\n  \"execs\": {},\n  \"dispatch_execs\": {},\n  \"elapsed_secs\": {:.3},\n  \"execs_per_sec\": {:.1},\n  \"corpus_size\": {},\n  \"coverage_buckets_hit\": {},\n  \"coverage_buckets_total\": {},\n  \"crashes\": {}\n}}\n",
        cfg.seed,
        execs,
        dispatch_execs,
        elapsed,
        rate,
        corpus.len(),
        cov.hit_count(),
        cov.total(),
        crashes
    );
    if let Some(path) = cfg.json_out {
        std::fs::write(&path, &json).expect("write json");
    }
    print!("{json}");
    if crashes > 0 {
        std::process::exit(1);
    }
}
