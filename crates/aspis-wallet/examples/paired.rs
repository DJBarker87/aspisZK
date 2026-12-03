//! Status: target not yet established. Prespecified five-pair OS benchmark.
//! No funding, uploads or transaction submissions. Every result is retained.
#![allow(deprecated)]
#[path = "local/support.rs"]
mod support;
use aspis_core::field::M31;
use aspis_pool::*;
use aspis_statement::{decode_digest_canonical, pool_v1::*, poseidon2::Digest};
use aspis_wallet::{
    ledger::DeviceLedger, spend::PreparedSpend, terminal::Deployment, upload::RetainBase,
};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use solana_program::pubkey::Pubkey;
use std::{fs, io::Write, os::unix::fs::OpenOptionsExt, path::Path, str::FromStr, time::Instant};
use support::*;
const PROFILE: [u8; 32] = [
    0x57, 0x94, 0x73, 0x13, 0xd2, 0x32, 0x64, 0x1a, 0xd8, 0x15, 0x7d, 0x66, 0xbf, 0xaf, 0xfa, 0xb1,
    0x1e, 0x4c, 0x3a, 0x99, 0x33, 0x1d, 0x18, 0xf4, 0x4b, 0xfa, 0xca, 0xb6, 0x89, 0x97, 0x37, 0xd3,
];
const RELEASE: [u8; 32] = [
    0xe2, 0x94, 0xaf, 0xbc, 0x14, 0xef, 0x6a, 0xfe, 0x76, 0xb8, 0x47, 0xde, 0xf4, 0x44, 0x52, 0xf8,
    0x4c, 0xc3, 0x72, 0x80, 0x64, 0x65, 0x76, 0x07, 0xb5, 0x44, 0xa5, 0x39, 0xca, 0x9b, 0x32, 0x3a,
];
fn p(s: &str) -> Pubkey {
    Pubkey::from_str(s).unwrap()
}
fn digest(v: &Value) -> Digest {
    decode_digest_canonical(&unhex(v.as_str().unwrap()).try_into().unwrap()).unwrap()
}
fn cm(n: &Value) -> Digest {
    pool_v1_note_commitment(
        &digest(&n["owner"]),
        n["value"].as_u64().unwrap() as u32,
        M31(77),
        &digest(&n["salt"]),
    )
}
fn out(n: &Value) -> PoolV1OutputNoteWitnessV1 {
    PoolV1OutputNoteWitnessV1 {
        owner_key: digest(&n["owner"]),
        salt: digest(&n["salt"]),
        value: n["value"].as_u64().unwrap() as u32,
    }
}
fn cpu_ticks() -> u64 {
    let s = fs::read_to_string("/proc/self/stat").unwrap();
    let rest = s
        .rsplit_once(')')
        .unwrap()
        .1
        .split_whitespace()
        .collect::<Vec<_>>();
    rest[11].parse::<u64>().unwrap() + rest[12].parse::<u64>().unwrap()
}
fn durable(path: &Path, v: &Value) {
    let mut f = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(path)
        .unwrap();
    f.write_all(serde_json::to_vec_pretty(v).unwrap().as_slice())
        .unwrap();
    f.sync_all().unwrap();
}
fn nonce_keys(program: Pubkey, b: &mut Bridge) -> [[u8; 32]; 8] {
    let mut secret = zeroize::Zeroizing::new([0; 32]);
    getrandom::fill(&mut *secret).unwrap();
    let base = Pubkey::new_from_array(
        ed25519_dalek::SigningKey::from_bytes(&secret)
            .verifying_key()
            .to_bytes(),
    );
    let alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
    let mut seeds = zeroize::Zeroizing::new([[0; 32]; 8]);
    let mut keys = [[0; 32]; 8];
    for i in 0..8 {
        let mut draw = zeroize::Zeroizing::new([0; 32]);
        getrandom::fill(&mut *draw).unwrap();
        seeds[i] = (*draw).map(|v| alphabet[(v & 63) as usize]);
        keys[i] =
            Pubkey::create_with_seed(&base, core::str::from_utf8(&seeds[i]).unwrap(), &program)
                .unwrap()
                .to_bytes();
        assert!(!keys[..i].contains(&keys[i]));
    }
    b.retain(base, &secret).unwrap();
    keys
}
// Count new durable reservations, without retaining candidate seeds or ordering.
fn reservation_count(private: &Path) -> usize {
    fs::read_dir(private.join("device-ledger")).unwrap()
        .filter_map(Result::ok)
        .filter(|e| e.path().extension().is_some_and(|s| s == "burn"))
        .count()
}
// Hold the three other fv_slot locks across each complete pair. This prevents
// another ordinary lane from being admitted between the condition check/calls.
fn admit_pair(public: &Path, kind: &str, round: usize) -> Vec<std::fs::File> {
    use fs2::FileExt;
    let w = std::env::var("ASPIS_SLOT_ROOT").unwrap();
    let own = std::env::var("FV_CPUS")
        .unwrap()
        .split('-')
        .next()
        .unwrap()
        .parse::<usize>()
        .unwrap()
        / 4
        + 1;
    let attempt = std::env::var("ASPIS_BENCHMARK_ATTEMPT").unwrap();
    let log = public.join(format!("conditions-{attempt}-{kind}-{round}.jsonl"));
    // Reserve each idle slot while current jobs finish. They never need our
    // locks to finish, so continuous new admissions cannot starve this window.
    let mut slots: Vec<Option<std::fs::File>> = (0..4).map(|_| None).collect();
    loop {
        for slot in 1..=4 {
            if slot == own || slots[slot - 1].is_some() {
                continue;
            }
            let f = fs::OpenOptions::new()
                .write(true)
                .open(format!("{w}/lean.lock.{slot}"))
                .unwrap();
            if f.try_lock_exclusive().is_ok() {
                slots[slot - 1] = Some(f);
            }
        }
        let free = slots.iter().filter(|f| f.is_some()).count() == 3;
        let result = std::process::Command::new("python3")
            .arg(std::env::var("ASPIS_PAIR_CONDITIONS").unwrap())
            .output()
            .unwrap();
        let mut v: Value = serde_json::from_slice(&result.stdout).unwrap();
        v["other_slot_locks_held"] = json!(free);
        let mut file = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&log)
            .unwrap();
        writeln!(file, "{v}").unwrap();
        file.sync_all().unwrap();
        if free && result.status.success() {
            return slots.into_iter().flatten().collect();
        }
        if !free {
            // Queue at the kernel lock release; polling can continually miss
            // short handoffs between other lanes' already admitted jobs.
            for slot in 1..=4 {
                if slot == own || slots[slot - 1].is_some() {
                    continue;
                }
                let f = fs::OpenOptions::new()
                    .write(true)
                    .open(format!("{w}/lean.lock.{slot}"))
                    .unwrap();
                f.lock_exclusive().unwrap();
                slots[slot - 1] = Some(f);
                break;
            }
        } else {
            std::thread::sleep(std::time::Duration::from_secs(20));
        }
    }
}
fn keeper_leaves(private: &Path, spend: usize, leaves: &mut [Vec<Digest>]) {
    let prefix = format!("keeper-{spend}-");
    let mut notes: Vec<Value> = fs::read_dir(private)
        .unwrap()
        .filter_map(|e| {
            let e = e.unwrap();
            if !e.file_name().to_string_lossy().starts_with(&prefix) {
                return None;
            }
            Some(serde_json::from_slice(&fs::read(e.path()).unwrap()).unwrap())
        })
        .collect();
    notes.sort_by_key(|n| n["index"].as_u64().unwrap());
    for n in notes {
        let lane = n["lane"].as_u64().unwrap() as usize;
        assert_eq!(leaves[lane].len() as u64, n["index"].as_u64().unwrap());
        leaves[lane].push(
            PoolV1PairLeafWitnessV1::single_output(cm(&n))
                .unwrap()
                .leaf_digest()
                .unwrap(),
        );
    }
}
fn main() {
    aspis_wallet::install_silent_panic_hook();
    let args: Vec<_> = std::env::args().collect();
    let root = Path::new(&args[1]);
    let private = root.join("private");
    let public = root.join("public");
    let mut b = Bridge::new(
        &std::env::var("ASPIS_LOCAL_PYTHON").unwrap(),
        &args[2],
        private.to_str().unwrap(),
        public.to_str().unwrap(),
    );
    let keys = b.call(json!({"op":"keys"})).unwrap();
    let d = Deployment {
        pool: p("4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1"),
        mint: pk(&keys["mint"]),
        registry_program: p("9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q"),
        verifier: p("8EEVxFAXz9BSg5LKaBxRfTbSK5xZyFrshLfKQRASvvNC"),
        token_program: p("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"),
    };
    let master = pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
    let upload = p("9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5");
    let raw: Value =
        serde_json::from_slice(&fs::read(private.join("notes.json")).unwrap()).unwrap();
    let notes = raw["notes"].as_array().unwrap();
    let ledgerpath = private.join("device-ledger");
    let ledger = DeviceLedger::open_anchored(&ledgerpath, &private.join("device-anchor")).unwrap();
    let hz = String::from_utf8(
        std::process::Command::new("getconf")
            .arg("CLK_TCK")
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap()
    .trim()
    .parse::<u64>()
    .unwrap();
    let mut all = Vec::new();
    for withdrawal in [false, true] {
        let input_note = &notes[if withdrawal { 1 } else { 0 }];
        let change = &notes[if withdrawal { 3 } else { 2 }];
        let nf = pool_v1_nullifier(&digest(&input_note["key"]), &digest(&input_note["salt"]));
        let output_lane = pool_v1_pair_forest_output_lane_v1(&nf).unwrap();
        let selected = pool_v1_pair_forest_lane_address(&d.pool, &master, output_lane)
            .unwrap()
            .0;
        let lane = decode_pool_v1_pair_forest_lane_state_v1(
            &b.account(selected, d.pool).unwrap(),
            &POOL_V1_PAIR_EMPTY_ROOTS,
        )
        .unwrap();
        let cpkey =
            pool_v1_pair_forest_checkpoint_address(&d.pool, &master, u64::from(withdrawal)).0;
        let cp =
            decode_pool_v1_pair_forest_checkpoint_v1(&b.account(cpkey, d.pool).unwrap()).unwrap();
        let mut leaves: Vec<Vec<Digest>> = vec![vec![]; 8];
        let deposit_lane = pool_v1_pair_forest_deposit_lane_v1(&cm(&notes[0])).unwrap() as usize;
        let deposit_leaf = PoolV1PairLeafWitnessV1::single_output(cm(&notes[0])).unwrap();
        leaves[deposit_lane].push(deposit_leaf.leaf_digest().unwrap());
        keeper_leaves(&private, 0, &mut leaves);
        let mut input_lane = deposit_lane;
        let mut input_index = 0;
        let mut pair = deposit_leaf;
        if withdrawal {
            let nf0 = pool_v1_nullifier(&digest(&notes[0]["key"]), &digest(&notes[0]["salt"]));
            input_lane = pool_v1_pair_forest_output_lane_v1(&nf0).unwrap() as usize;
            input_index = leaves[input_lane].len();
            pair = PoolV1PairLeafWitnessV1::two_outputs(cm(&notes[1]), cm(&notes[2])).unwrap();
            leaves[input_lane].push(pair.leaf_digest().unwrap());
        }
        if withdrawal {
            keeper_leaves(&private, 1, &mut leaves);
        }
        let mut roots = Vec::new();
        let mut siblings = [POOL_V1_PAIR_EMPTY_ROOTS[0]; 20];
        for l in 0..8 {
            let mut nodes = leaves[l].clone();
            let mut idx = input_index;
            for level in 0..20 {
                if l == input_lane {
                    siblings[level] = nodes
                        .get(idx ^ 1)
                        .copied()
                        .unwrap_or(POOL_V1_PAIR_EMPTY_ROOTS[level]);
                    idx >>= 1;
                }
                if nodes.is_empty() {
                    nodes.push(POOL_V1_PAIR_EMPTY_ROOTS[level + 1]);
                } else {
                    if nodes.len() % 2 == 1 {
                        nodes.push(POOL_V1_PAIR_EMPTY_ROOTS[level]);
                    }
                    nodes = nodes
                        .chunks(2)
                        .map(|s| pool_v1_tree_parent(&s[0], &s[1]))
                        .collect();
                }
            }
            roots.push(nodes[0]);
        }
        let mut supers = [roots[0]; 3];
        let mut directions = [false; 3];
        let mut idx = input_lane;
        for level in 0..3 {
            supers[level] = roots[idx ^ 1];
            directions[level] = idx % 2 == 1;
            idx >>= 1;
            roots = roots
                .chunks(2)
                .map(|s| pool_v1_tree_parent(&s[0], &s[1]))
                .collect();
        }
        assert_eq!(roots[0], cp.global_root);
        let input = PoolV1PairForestInputNoteWitnessV1 {
            pair: aspis_statement::pool_v1::pair_trace::PoolV1PairInputNoteWitnessV1 {
                nullifier_key: digest(&input_note["key"]),
                salt: digest(&input_note["salt"]),
                value: input_note["value"].as_u64().unwrap() as u32,
                pair_leaf: pair,
                selected_second: false,
                membership: PoolV1MembershipWitnessV1 {
                    siblings,
                    index: input_index as u32,
                },
            },
            super_root_siblings: supers,
            super_root_directions: directions,
        };
        let context = PoolV1PaymentRelationContextV1 {
            runtime_binding: PoolV1PaymentRuntimeBindingV1 {
                pool: master.to_bytes(),
                deployment_domain: [5; 32],
                anchor_sequence: cp.checkpoint_sequence,
                anchor_root: cp.global_root,
                asset_id: M31(77),
            },
            spent_nullifiers: &[],
        };
        let live = PoolV1PairLiveSnapshotV1 {
            pool: master.to_bytes(),
            deployment_domain: [5; 32],
            sequence: lane.tree.next_leaf_index,
            next_pair_index: lane.tree.next_leaf_index,
            current_root: lane.tree.root,
            frontier: lane.tree.frontier,
        };
        let payment = if withdrawal {
            PoolV1PairForestTerminalPaymentV1::Withdrawal(PoolV1WithdrawalPublicV1 {
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: [0; 32],
                pool: master.to_bytes(),
                deployment_domain: [5; 32],
                anchor_sequence: cp.checkpoint_sequence,
                anchor_root: cp.global_root,
                nullifier: nf,
                asset_id: M31(77),
                amount: 250,
                destination_token_account: pk(&keys["destination"]).to_bytes(),
                change_commitment: cm(change),
            })
        } else {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(PoolV1PrivateTransferPublicV1 {
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: [0; 32],
                pool: master.to_bytes(),
                deployment_domain: [5; 32],
                anchor_sequence: cp.checkpoint_sequence,
                anchor_root: cp.global_root,
                nullifier: nf,
                asset_id: M31(77),
                recipient_commitment: cm(&notes[1]),
                change_commitment: cm(change),
            })
        };
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: PROFILE,
            verifier_release: RELEASE,
            pool_program: d.pool.to_bytes(),
            public: payment,
        };
        let tw = PoolV1PairForestPrivateTransferWitnessV1 {
            input,
            recipient: out(&notes[1]),
            change: out(change),
        };
        let ww = PoolV1PairForestWithdrawalWitnessV1 {
            input,
            change: out(change),
        };
        // Measurement harness: no carrier is transmitted, so throwaway-note ciphertexts stand in for the
        // sealed delivery (a fresh one per prover call, as the wallet requires).
        let fixture_delivery = || {
            let viewing = aspis_wallet::envelope::ViewingSecretKeyV1::from_bytes([13; 32]).unwrap().public_key().unwrap();
            let note = aspis_wallet::notes::generate_note(1, 77).unwrap();
            let context = aspis_wallet::envelope::NoteContextV1::new([4; 32], [5; 32], 0, aspis_statement::encode_digest_canonical(&note.commitment())).unwrap();
            let ct: [u8; 144] = aspis_wallet::notes::seal_note(&viewing, &context, note.opening()).unwrap().try_into().unwrap();
            aspis_wallet::delivery::SealedDelivery::from_ciphertexts((!withdrawal).then_some(ct), ct).unwrap()
        };
        let sealed = fixture_delivery();
        let bound = sealed.bind(request);
        let mut prepared = if withdrawal {
            PreparedSpend::withdrawal(bound, sealed, &ww, context, live, 5)
        } else {
            PreparedSpend::transfer(bound, sealed, &tw, context, live, 5)
        }
        .unwrap();
        let compiled = match payment {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => {
                compile_pool_v1_pair_forest_private_transfer_merged_c1_v1(&p, &tw, context, live)
            }
            PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => {
                compile_pool_v1_pair_forest_withdrawal_merged_c1_v1(&p, &ww, context, live)
            }
        }
        .unwrap();
        let mut public_bytes = vec![0; POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES];
        encode_pool_v1_pair_late_public_statement_v1(&compiled.public_statement, &mut public_bytes)
            .unwrap();
        let input_sha256 = hex(&Sha256::digest(public_bytes));
        let request_sha256 = hex(&Sha256::digest(
            encode_pool_v1_pair_forest_terminal_request_v1(&request).unwrap(),
        ));
        if let Ok(reference) = std::env::var("ASPIS_SIZE_REFERENCE") {
            let reference: Value = serde_json::from_slice(&fs::read(reference).unwrap()).unwrap();
            let kind = if withdrawal { "withdrawal" } else { "transfer" };
            for old in reference["pairs"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|r| r["kind"] == kind)
            {
                assert_eq!(
                    old["compiled_public_sha256"].as_str(),
                    Some(input_sha256.as_str())
                );
                assert_eq!(
                    old["request_sha256"].as_str(),
                    Some(request_sha256.as_str())
                );
            }
        }
        for round in 0..5 {
            let _pair_locks = admit_pair(
                &public,
                if withdrawal { "withdrawal" } else { "transfer" },
                round,
            );
            let mut direct = None;
            let mut wallet = None;
            for is_wallet in if round % 2 == 0 {
                [false, true]
            } else {
                [true, false]
            } {
                if is_wallet {
                    let reservations_before = reservation_count(&private);
                    let c = cpu_ticks();
                    let start = Instant::now();
                    prepared.reseal(fixture_delivery()).ok();
                    let artifact = prepared.prove(&ledger, upload, &mut b).unwrap();
                    let wall = start.elapsed().as_secs_f64();
                    let ticks = cpu_ticks() - c;
                    let attempts = reservation_count(&private) - reservations_before;
                    assert!((1..=8).contains(&attempts));
                    wallet = Some(
                        json!({"wall_seconds":wall,"process_cpu_ticks":ticks,"attempts":attempts}),
                    );
                    drop(artifact);
                } else {
                    let keys = nonce_keys(upload, &mut b);
                    use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
                    let public = match &payment {
                        PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => {
                            Public::Transfer(p, &compiled.public_statement)
                        }
                        PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => {
                            Public::Withdrawal(p, &compiled.public_statement)
                        }
                    };
                    let c = cpu_ticks();
                    let start = Instant::now();
                    let result = aspis_r1_cost_probe::RealR1_client::prove_for_publication_os(
                        public,
                        &compiled,
                        ledgerpath.clone(),
                        keys,
                    )
                    .map_err(|_| aspis_wallet::Error::Failed)
                    .unwrap();
                    let wall = start.elapsed().as_secs_f64();
                    let ticks = cpu_ticks() - c;
                    direct = Some(
                        json!({"wall_seconds":wall,"process_cpu_ticks":ticks,"attempts":result.attempts}),
                    );
                    drop(result);
                }
            }
            let direct = direct.unwrap();
            let wallet = wallet.unwrap();
            let ratio =
                wallet["wall_seconds"].as_f64().unwrap() / direct["wall_seconds"].as_f64().unwrap();
            let row = json!({"status":"target not yet established","kind":if withdrawal{"withdrawal"}else{"transfer"},"round":round,"order":if round%2==0{"direct-wallet"}else{"wallet-direct"},"compiled_public_sha256":input_sha256,"request_sha256":request_sha256,"direct":direct,"wallet":wallet,"ratio":ratio,"within_10_percent":ratio<=1.10});
            durable(
                &public.join(format!(
                    "size-{}-{round}.json",
                    if withdrawal { "withdrawal" } else { "transfer" }
                )),
                &row,
            );
            println!("{row}");
            all.push(row);
        }
        assert_eq!(prepared.calls(), 5);
    }
    let mut summaries = Vec::new();
    for kind in ["transfer", "withdrawal"] {
        let rows: Vec<_> = all.iter().filter(|r| r["kind"] == kind).collect();
        let direct: f64 = rows
            .iter()
            .map(|r| r["direct"]["wall_seconds"].as_f64().unwrap())
            .sum();
        let wallet: f64 = rows
            .iter()
            .map(|r| r["wallet"]["wall_seconds"].as_f64().unwrap())
            .sum();
        summaries.push(json!({"kind":kind,"pairs":5,"direct_total_seconds":direct,"wallet_total_seconds":wallet,"aggregate_ratio":wallet/direct,"aggregate_within_10_percent":wallet<=direct*1.1,"every_individual_pair_within_10_percent":rows.iter().all(|r|r["within_10_percent"]==true)}));
    }
    let result = json!({"status":"target not yet established","protocol":"five prespecified alternating pairs per kind; no exclusions","cpu_ticks_per_second":hz,"calls":20,"summaries":summaries,"pairs":all});
    durable(&public.join("size-result.json"), &result);
    println!("{result}");
}
