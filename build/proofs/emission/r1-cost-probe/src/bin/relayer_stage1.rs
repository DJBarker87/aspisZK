//! Stage-1 offline measurement of the deployable ASQ8 verifier entry.
//! Uses the existing adapter_rw_tests account-image fixture and LiteSVM harness.
//! No Pool program is invoked. No keys, RPC or network submissions are used.
use aspis_statement::pool_v1::*;
use aspis_core::{field::M31, digest::LegacyHashFn};
use aspis_prover::{r0_fixture, HOST_HASH};
use aspis_r1_cost_probe::{prover, transport::Variant, verifier::candidate::one_tx};
use solana_program::{pubkey::Pubkey, bpf_loader_upgradeable};
use solana_address::Address;
use solana_account::Account;
use solana_instruction::{Instruction, account_meta::AccountMeta};
use solana_message::Message;
use solana_transaction::Transaction;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use std::{fmt::Debug, str::FromStr, fs, path::Path};
const POOL: [u8;32] = [0x41;32];
const REGISTRY: [u8;32] = [0x44;32];
const POOL_V1_PAIR_EMPTY_ROOTS: [[M31;8];21] = aspis_pool::POOL_V1_PAIR_EMPTY_ROOTS;
macro_rules! ensure { ($cond:expr $(,$message:expr)?) => { if !$cond { return Err(format!("fixture guard: {}", stringify!($cond))); } }; }
const AUDIT_POLICY_BINDING: [u8; 32] = [7; 32];

const PAIR_FOREST_MASTER_SEED: &[u8] = b"aspis-pair-forest-master-v1";
const PAIR_FOREST_LANE_SEED: &[u8] = b"aspis-pair-forest-lane-v1";
const PAIR_FOREST_CHECKPOINT_SEED: &[u8] = b"aspis-pair-forest-checkpoint-v1";
const VERIFIER_REGISTRY_SEED: &[u8] = b"aspis-verifier-registry-v1";
const VERIFIER_ENTRY_SEED: &[u8] = b"aspis-verifier-entry-v1";
const VERIFIER_REGISTRY_V2_SEED: &[u8] = b"aspis-verifier-registry-v2";
const VERIFIER_ENTRY_V2_SEED: &[u8] = b"aspis-verifier-entry-v2";

fn sha(bytes: &[u8]) -> String { format!("{:x}", Sha256::digest(bytes)) }
// Read the exact adapter bindings compiled in this checkout, including baseline runs.
pub(super) fn binding(name: &str) -> [u8;32] {
    let source = include_str!("../../../../../../programs/r1-cost-probe/src/r1_pool_adapter.rs");
    let section = source.split(&format!("const {name}: [u8; 32] = [")).nth(2).unwrap().split("]; ").next().unwrap();
    let section = section.split("];").next().unwrap();
    let bytes: Vec<_> = section.split(',').filter_map(|v| u8::from_str_radix(v.trim().strip_prefix("0x")?,16).ok()).collect();
    bytes.try_into().unwrap()
}
fn checked<T, E: Debug>(r: Result<T, E>) -> Result<T, String> { r.map_err(|e| format!("{e:?}")) }
fn pool_v1_pair_forest_master_address(pool: &Pubkey, mint: &Pubkey) -> (Pubkey,u8) {
    Pubkey::find_program_address(&[PAIR_FOREST_MASTER_SEED,mint.as_ref()],pool)
}
fn pool_v1_pair_forest_lane_address(pool: &Pubkey, master: &Pubkey, lane:u8) -> Result<(Pubkey,u8),String> {
    Ok(Pubkey::find_program_address(&[PAIR_FOREST_LANE_SEED,master.as_ref(),&[lane]],pool))
}
fn pool_v1_pair_forest_checkpoint_address(pool: &Pubkey, master:&Pubkey, sequence:u64) -> (Pubkey,u8) {
    Pubkey::find_program_address(&[PAIR_FOREST_CHECKPOINT_SEED,master.as_ref(),&sequence.to_le_bytes()],pool)
}
fn pool_v1_verifier_registry_v2_address(registry: &Pubkey, master:&Pubkey) -> (Pubkey,u8) {
    Pubkey::find_program_address(&[VERIFIER_REGISTRY_V2_SEED,master.as_ref()],registry)
}
fn pool_v1_verifier_entry_v2_address(registry: &Pubkey, master:&Pubkey, profile:&[u8;32], release:&[u8;32]) -> (Pubkey,u8) {
    Pubkey::find_program_address(&[VERIFIER_ENTRY_V2_SEED,master.as_ref(),profile,release],registry)
}
#[derive(Clone)]
pub(super) struct Image { pub name: &'static str, pub key: Pubkey, pub owner: Pubkey, pub data: Vec<u8> }
fn image(name: &'static str,key:Pubkey,owner:Pubkey,data:Vec<u8>) -> Image {Image{name,key,owner,data}}
pub(super) fn images(program: Pubkey, proof: &[u8], public: &[u8]) -> Result<(Vec<Image>, Vec<u8>, Vec<u8>), String> {
    images_for_asset(program, proof, public, false)
}

pub(super) fn images_for_asset(
    program: Pubkey,
    proof: &[u8],
    public: &[u8],
    native: bool,
) -> Result<(Vec<Image>, Vec<u8>, Vec<u8>), String> {
    let PROFILE = binding("PROFILE_BINDING");
    let RELEASE = binding("RELEASE_BINDING");
    ensure!(
        proof.len() == aspis_r1_cost_probe::verifier::candidate::one_tx::format::PROOF_BYTES,
        "wrong frozen proof"
    );
    ensure!(
        public.len() == POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES,
        "wrong frozen ASF8"
    );
    let statement = checked(decode_pool_v1_pair_forest_terminal_statement_v1(public))?;
    ensure!(
        checked(encode_pool_v1_pair_forest_terminal_statement_v1(&statement))?.as_slice() == public
    );
    let c = *statement.common();
    let s = c.lane_transition.live_snapshot;
    ensure!((c.checkpoint_sequence == 42 || c.checkpoint_sequence == 41) && c.output_lane == 3);
    ensure!(s.sequence == s.next_pair_index);
    let payment = match statement {
        PoolV1PairForestTerminalStatementV1::PrivateTransfer { public, .. } => {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(public)
        }
        PoolV1PairForestTerminalStatementV1::Withdrawal { public, .. } => {
            PoolV1PairForestTerminalPaymentV1::Withdrawal(public)
        }
    };
    let asset_id = match payment {
        PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => p.asset_id,
        PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => p.asset_id,
    };
    let pool = Pubkey::new_from_array(POOL);
    let registry_program = Pubkey::new_from_array(REGISTRY);
    let mint = if native {
        aspis_pool::NATIVE_SOL_ASSET_MINT
    } else {
        Pubkey::new_from_array([0x42; 32])
    };
    let token_program = if native {
        aspis_pool::NATIVE_SOL_TOKEN_PROGRAM_ID.to_bytes()
    } else {
        aspis_pool::LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes()
    };
    let (master_key, master_bump) = pool_v1_pair_forest_master_address(&pool, &mint);
    let (lane_key, lane_bump) = checked(pool_v1_pair_forest_lane_address(
        &pool,
        &master_key,
        c.output_lane,
    ))?;
    let (pool_checkpoint, checkpoint_bump) =
        pool_v1_pair_forest_checkpoint_address(&pool, &master_key, c.checkpoint_sequence);
    ensure!(
        master_key.to_bytes() == c.master_account
            && lane_key.to_bytes() == c.selected_lane_account
            && pool_checkpoint.to_bytes() == c.checkpoint_account
    );
    let master = PoolV1PairForestMasterV1 {
        bump: master_bump,
        identity: PoolIdentityV1 {
            pool: master_key.to_bytes(),
            asset_mint: mint.to_bytes(),
            token_program,
            asset_id,
            deployment_domain: s.deployment_domain,
        },
        verifier_policy: VerifierPolicyV1 {
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
                | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
            registry_program: REGISTRY,
            registry_authority: [0; 32],
            policy_binding: [7; 32],
        },
        initialized_lane_mask: 0xff,
        has_checkpoint: true,
        next_checkpoint_sequence: 43,
        last_checkpoint_lane_sequences: [0; 8],
    };
    let checkpoint = PoolV1PairForestCheckpointV1 {
        bump: checkpoint_bump,
        master: master_key.to_bytes(),
        deployment_domain: s.deployment_domain,
        checkpoint_sequence: c.checkpoint_sequence,
        global_root: c.historical_global_anchor,
        lane_sequences: [0; 8],
    };
    let lane = PoolV1PairForestLaneStateV1 {
        bump: lane_bump,
        master: master_key.to_bytes(),
        lane_id: c.output_lane,
        tree: IncrementalMerkleTreeV1 {
            next_leaf_index: s.next_pair_index,
            root: s.current_root,
            frontier: s.frontier,
        },
    };
    let loader = bpf_loader_upgradeable::id();
    let (registry_key, registry_bump) =
        pool_v1_verifier_registry_v2_address(&registry_program, &master_key);
    let (entry_key, entry_bump) =
        pool_v1_verifier_entry_v2_address(&registry_program, &master_key, &PROFILE, &RELEASE);
    let (registry_pd, registry_pd_bump) =
        Pubkey::find_program_address(&[registry_program.as_ref()], &loader);
    let (verifier_pd, verifier_pd_bump) =
        Pubkey::find_program_address(&[program.as_ref()], &loader);
    // Fixed nonzero measurement descriptors, intentionally NOT a certificate of
    // either loaded ELF. Their identical bytes must survive both executions.
    let registry = VerifierRegistryV2 {
        bump: registry_bump,
        programdata_bump: registry_pd_bump,
        flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
        pool: master_key.to_bytes(),
        authority: [0; 32],
        policy_binding: [7; 32],
        generation: 1,
        minimum_activation_delay_slots: 1,
        registry_program: REGISTRY,
        loader_program: loader.to_bytes(),
        programdata_address: registry_pd.to_bytes(),
        executable_hash: [0xa5; 32],
    };
    let entry = VerifierRegistryEntryV2 {
        bump: entry_bump,
        programdata_bump: verifier_pd_bump,
        status: VerifierEntryStatusV1::Active,
        statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        pool: master_key.to_bytes(),
        verifier_program: program.to_bytes(),
        profile_binding: PROFILE,
        release_binding: RELEASE,
        loader_program: loader.to_bytes(),
        programdata_address: verifier_pd.to_bytes(),
        executable_hash: [0x5a; 32],
        expected_upgrade_authority: [0; 32],
        activation_slot: 0,
        retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
        policy_binding: [7; 32],
    };
    let request = PoolV1PairForestTerminalRequestV1 {
        verifier_profile: PROFILE,
        verifier_release: RELEASE,
        pool_program: POOL,
        public: payment,
    };
    // Reconstruct exactly what the adapter reads from the image carriers.
    let reconstructed = checked(reconstruct_pool_v1_pair_forest_terminal_statement_v1(
        &request,
        PoolV1PairForestTerminalCommonV1 {
            master_account: master.identity.pool,
            checkpoint_account: pool_checkpoint.to_bytes(),
            selected_lane_account: lane_key.to_bytes(),
            output_lane: lane.lane_id,
            checkpoint_sequence: checkpoint.checkpoint_sequence,
            historical_global_anchor: checkpoint.global_root,
            lane_transition: PoolV1PairLatePublicStatementV1 {
                live_snapshot: PoolV1PairLiveSnapshotV1 {
                    pool: master.identity.pool,
                    deployment_domain: master.identity.deployment_domain,
                    sequence: lane.tree.next_leaf_index,
                    next_pair_index: lane.tree.next_leaf_index,
                    current_root: lane.tree.root,
                    frontier: lane.tree.frontier,
                },
                candidate_afterstate: c.lane_transition.candidate_afterstate,
            },
        },
    ))?;
    ensure!(
        checked(encode_pool_v1_pair_forest_terminal_statement_v1(
            &reconstructed
        ))?
        .as_slice()
            == public,
        "image-derived ASF8 mismatch"
    );
    let result = PoolV1PairForestTerminalResultV1 {
        transition_kind: statement.transition_kind(),
        master_account: c.master_account,
        selected_lane_account: c.selected_lane_account,
        output_lane: c.output_lane,
        nullifier: *statement.nullifier(),
        verified_afterstate: c.lane_transition.candidate_afterstate,
    };
    checked(
        validate_pool_v1_pair_forest_terminal_result_against_statement_v1(&statement, &result),
    )?;
    let mut proof_image = checked(encode_pool_v1_pair_verified_afterstate_v1(
        &c.lane_transition.candidate_afterstate,
    ))?
    .to_vec();
    ensure!(proof_image.len() == 688);
    proof_image.extend_from_slice(proof);
    let foreign = Pubkey::new_from_array([0x55; 32]);
    Ok((
        vec![
            image(
                "proof",
                Pubkey::new_from_array([0x45; 32]),
                foreign,
                proof_image,
            ),
            image(
                "public",
                Pubkey::new_from_array([0x46; 32]),
                foreign,
                public.to_vec(),
            ),
            image(
                "master",
                master_key,
                pool,
                checked(encode_pool_v1_pair_forest_master_v1(&master))?.to_vec(),
            ),
            image(
                "pool-checkpoint",
                pool_checkpoint,
                pool,
                checked(encode_pool_v1_pair_forest_checkpoint_v1(&checkpoint))?.to_vec(),
            ),
            image(
                "lane",
                lane_key,
                pool,
                checked(encode_pool_v1_pair_forest_lane_state_v1(
                    &lane,
                    &POOL_V1_PAIR_EMPTY_ROOTS,
                ))?
                .to_vec(),
            ),
            image(
                "registry",
                registry_key,
                registry_program,
                checked(encode_verifier_registry_v2(&registry))?.to_vec(),
            ),
            image(
                "entry",
                entry_key,
                registry_program,
                checked(encode_verifier_registry_entry_v2(&entry))?.to_vec(),
            ),
        ],
        checked(encode_pool_v1_pair_forest_terminal_request_v1(&request))?.to_vec(),
        checked(encode_pool_v1_pair_forest_terminal_result_v1(&result))?.to_vec(),
    ))
}

fn main() -> Result<(), String> {
    ensure!(!cfg!(debug_assertions));
    let args: Vec<_> = std::env::args().collect();
    ensure!(args.len() == 4, "relayer_stage1 <elf> <out.json> <fee>");
    let elf = fs::read(&args[1]).map_err(|e| e.to_string())?;
    let out = Path::new(&args[2]);
    ensure!(!out.exists());
    let fee: u32 = args[3].parse().map_err(|e| format!("{e}"))?;
    let program = Pubkey::new_from_array([0x43;32]);
    let pool = Pubkey::new_from_array(POOL);
    let (master, _) = pool_v1_pair_forest_master_address(&pool, &Pubkey::new_from_array([0x42;32]));
    let (checkpoint, _) = pool_v1_pair_forest_checkpoint_address(&pool, &master, 42);
    let address = |p: Pubkey| Address::new_from_array(p.to_bytes());
    let mut rows = Vec::new();
    for withdrawal in [false, true] {
        let mut fixture = r0_fixture::prepare_with_delivery(withdrawal, fee, [0x5c; 32]);
        let lane_id = checked(pool_v1_pair_forest_output_lane_v1(fixture.statement.nullifier()))?;
        let (lane, _) = pool_v1_pair_forest_lane_address(&pool, &master, lane_id)?;
        match &mut fixture.statement {
            PoolV1PairForestTerminalStatementV1::PrivateTransfer { common, public } => {
                public.pool = master.to_bytes(); public.anchor_sequence = 42;
                common.master_account = master.to_bytes(); common.checkpoint_account = checkpoint.to_bytes();
                common.selected_lane_account = lane.to_bytes(); common.checkpoint_sequence = 42;
                common.lane_transition.live_snapshot.pool = master.to_bytes();
            }
            PoolV1PairForestTerminalStatementV1::Withdrawal { common, public } => {
                public.pool = master.to_bytes(); public.anchor_sequence = 42;
                common.master_account = master.to_bytes(); common.checkpoint_account = checkpoint.to_bytes();
                common.selected_lane_account = lane.to_bytes(); common.checkpoint_sequence = 42;
                common.lane_transition.live_snapshot.pool = master.to_bytes();
            }
        }
        fixture.compiled.public_statement = fixture.statement.common().lane_transition;
        let (pinned, _) = checked(prover::prove_masked_fixture(fixture.public(), &fixture.compiled, Variant::S2, HOST_HASH, &[1;32]))?;
        let hash = LegacyHashFn(HOST_HASH);
        let proof = checked(one_tx::pack(fixture.public(), &pinned, hash))?;
        checked(one_tx::verify(fixture.public(), &proof, hash, None))?;
        let statement = checked(encode_pool_v1_pair_forest_terminal_statement_v1(&fixture.statement))?;
        let (mut imgs, request, expected) = images(program, &proof, &statement)?;
        // The adapter's seventh account is read-only and is not resumed in one-tx mode.
        imgs.retain(|i| i.name != "public");
        imgs.push(image("verifier-checkpoint", Pubkey::new_from_array([0x47;32]), program, vec![0;1768]));
        let keys: Vec<_> = imgs.iter().map(|i| AccountMeta::new_readonly(address(i.key), false)).collect();
        let payer = Address::new_from_array([0x48;32]);
        let send_with = |imgs: &Vec<Image>, keys: &Vec<AccountMeta>, request: Vec<u8>| -> Result<_,String> {
            let mut svm = LiteSVM::new().with_sigverify(false);
            svm.warp_to_slot(150);
            checked(svm.add_program(address(program), &elf))?;
            checked(svm.set_account(payer, Account {lamports:1_000_000_000, data:vec![], owner:Address::default(), executable:false, rent_epoch:0}))?;
            for i in imgs {
                checked(svm.set_account(address(i.key), Account {lamports:1_000_000_000, data:i.data.clone(), owner:address(i.owner), executable:false, rent_epoch:0}))?;
            }
            let ix = Instruction {program_id:address(program), accounts:keys.clone(), data:request};
            let ixs = [ComputeBudgetInstruction::set_compute_unit_limit(1_400_000), ComputeBudgetInstruction::request_heap_frame(256*1024), ix];
            Ok(svm.send_transaction(Transaction::new_unsigned(Message::new_with_blockhash(&ixs, Some(&payer), &svm.latest_blockhash()))))
        };
        let send = |request: Vec<u8>| send_with(&imgs, &keys, request);
        let result = send(request.clone())?;
        let meta = result.map_err(|e| format!("ASQ8: {e:?}"))?;
        ensure!(meta.return_data.data == expected);
        let mut mutations = 0;
        if fee > 0 {
            // Both decoder-admitted fee mutations must fail with the original proof.
            for offset in [104+216, 104+220] {
                let mut changed = request.clone(); changed[offset] ^= 1;
                ensure!(send(changed.clone())?.is_err());
                let req = checked(decode_pool_v1_pair_forest_terminal_request_v1(&changed))?;
                let changed = checked(reconstruct_pool_v1_pair_forest_terminal_statement_v1(&req, *fixture.statement.common()))?;
                ensure!(one_tx::verify(changed.semantic_public(), &proof, hash, None).is_err());
                mutations += 1;
            }
        }
        // The delivery digest (payment 252..284) and anchor_sequence (payment 72..80) are in the transcript:
        // with the original proof, native verification rejects each one-bit change of either field even when
        // every account binding is left as in the honest statement.
        for (name, offset) in [("anchor_sequence", 104+72), ("anchor_sequence_byte1", 104+73), ("delivery_digest_first", 104+252), ("delivery_digest_last", 104+283)] {
            let mut changed = request.clone(); changed[offset] ^= 1;
            let req = checked(decode_pool_v1_pair_forest_terminal_request_v1(&changed))?;
            match reconstruct_pool_v1_pair_forest_terminal_statement_v1(&req, *fixture.statement.common()) {
                // A changed anchor_sequence no longer equals the checkpoint sequence: statement reconstruction itself
                // refuses (the transcript-level rejection is shown separately with a consistent sequence-41 statement).
                Err(_) => ensure!(name.starts_with("anchor_sequence"), "reconstruction refused {name}"),
                Ok(moved) => ensure!(one_tx::verify(moved.semantic_public(), &proof, hash, None).is_err(), "native accepted changed {name}"),
            }
            ensure!(send(changed)?.is_err(), "entry accepted changed {name}");
            mutations += 1;
        }
        // Isolate the transcript from the account bindings: a statement whose anchor/checkpoint sequence is 41 with the
        // checkpoint account of sequence 41 passes every account check, and only the proof (made for 42) can reject it.
        {
            let (checkpoint41, _) = pool_v1_pair_forest_checkpoint_address(&pool, &master, 41);
            let mut moved = fixture.statement;
            match &mut moved {
                PoolV1PairForestTerminalStatementV1::PrivateTransfer { common, public } => {
                    public.anchor_sequence = 41; common.checkpoint_sequence = 41; common.checkpoint_account = checkpoint41.to_bytes();
                }
                PoolV1PairForestTerminalStatementV1::Withdrawal { common, public } => {
                    public.anchor_sequence = 41; common.checkpoint_sequence = 41; common.checkpoint_account = checkpoint41.to_bytes();
                }
            }
            ensure!(one_tx::verify(moved.semantic_public(), &proof, hash, None).is_err(), "native accepted anchor_sequence 41");
            let statement41 = checked(encode_pool_v1_pair_forest_terminal_statement_v1(&moved))?;
            let (mut imgs41, request41, _) = images(program, &proof, &statement41)?;
            imgs41.retain(|i| i.name != "public");
            imgs41.push(image("verifier-checkpoint", Pubkey::new_from_array([0x47;32]), program, vec![0;1768]));
            let keys41: Vec<_> = imgs41.iter().map(|i| AccountMeta::new_readonly(address(i.key), false)).collect();
            ensure!(send_with(&imgs41, &keys41, request41)?.is_err(), "entry accepted anchor_sequence 41 with consistent accounts");
            mutations += 1;
        }
        let prefix = format!("Program {} consumed ", address(program));
        let verifier_cu = meta.logs.iter().find_map(|line| line.strip_prefix(&prefix)?.split_whitespace().next()?.parse::<u64>().ok()).ok_or("missing verifier CU log")?;
        rows.push(serde_json::json!({"operation":if withdrawal {"withdrawal"} else {"transfer"}, "fee":fee,
            "pinned_proof_bytes":pinned.len(), "proof_bytes":proof.len(), "proof_sha256":sha(&proof),
            "statement_bytes":statement.len(), "request_bytes":request.len(), "verifier_cu":verifier_cu,
            "transaction_cu":meta.compute_units_consumed, "native_verified":true, "mutations_rejected_native_and_sbf":mutations,
            "logs":meta.logs}));
    }
    checked(fs::write(out, serde_json::to_vec_pretty(&serde_json::json!({"elf_bytes":elf.len(), "elf_sha256":sha(&elf), "rows":rows})).unwrap()))?;
    Ok(())
}
