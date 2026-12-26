#!/usr/bin/env python3
"""Single-check mutation campaign for V2-PIN-6 (Pool and verifier; ASQ2/AS2I/AS2D/AS2C, payment expiry).

Derived from pin5/run_mutations_pin5.py. The 70 V2-PIN-5 mutants (M, R, L, FG, B3P, B3V, REF_M, forged) are
unchanged; X01..X09 are added for the expiry slot. Each mutant edits exactly one check in a scratch copy of the
V2-PIN-6 source tree (src6n: Pool at the pinned profile, verifier at ELFSIZE variant N), rebuilds the SBF v3
program in a capped scope (6G/8G, swap off, -j3) and runs the release `v2_pin6_negative` binary (plus
`v2_pin6_record_negative` on R01..R15 and X01..X05). A mutant is killed when a suite exits non-zero; a
verifier mutant paired with a forged proof is killed when the unmutated verifier rejects the forged proof
inside the CPI and the mutated verifier accepts it.

Usage: run_mutations_pin6.py WORKDIR SPL_NOOP_SO [pool|verifier|all] [--check]
WORKDIR (the build-host workspace) holds src6n/ (V2-PIN-6 tree with the N manifests), elf6/{pool_d6.so,verifier_N.so},
elf-aux/bad_ret_verifier.so, harness/ and harness-target/release/{v2_pin6_negative,v2_pin6_record_negative,v2_pin6_forged}.
`pool` runs the Pool mutants, `verifier` the verifier mutants (two processes may run side by side; each copies its
own scratch tree and uses its own cargo target directory). `--check` only verifies that every mutation anchor
matches the source tree exactly once.
"""
import json, os, shutil, subprocess, sys
from pathlib import Path

W = Path(sys.argv[1]).resolve()
NOOP = Path(sys.argv[2]).resolve()
PART = next((x for x in sys.argv[3:] if x in ("pool", "verifier", "all")), "all")
CHECK_ONLY = "--check" in sys.argv[3:]
BAD_RET = W / "elf-aux/bad_ret_verifier.so"
REAL_VER = W / "elf6/verifier_N.so"
BASE_POOL = W / "elf6/pool_d6.so"
BIN = W / "harness-target/release/v2_pin6_negative"
BIN_REC = W / "harness-target/release/v2_pin6_record_negative"
CACHE = W / "cache6"
REC_CACHE = W / "res/rec/neg/f5h-neg-cache"
TAG = {"pool": "pool", "verifier": "ver", "all": "all"}[PART]
ELF_DIR = W / f"mut-elfs-{TAG}"
OUT_JSON = W / f"res/mut/v2_pin6_mutations_{TAG}.json"
(W / "res/mut").mkdir(parents=True, exist_ok=True)

SRC_ORIG = W / "src6n"
MUT_TREE = W / f"mut-tree-{TAG}"
if not MUT_TREE.exists() and not CHECK_ONLY:
    shutil.copytree(SRC_ORIG, MUT_TREE, symlinks=True)
MUT_TARGET = W / f"mut-sbf-target-{TAG}"
SRC = MUT_TREE
DEFAULT_REL = "programs/aspis-pool/src/pair_forest_w24.rs"
ORIG_CACHE: dict[str, str] = {}


def orig_text(rel: str) -> str:
    if rel not in ORIG_CACHE:
        ORIG_CACHE[rel] = (SRC_ORIG / rel).read_text()
    return ORIG_CACHE[rel]


def restore_all() -> None:
    for rel, txt in ORIG_CACHE.items():
        (SRC / rel).write_text(txt)


orig_text(DEFAULT_REL)
if not CHECK_ONLY:
    restore_all()

MUTATIONS = [
    (
        "M01_as2i_native_duplicate_accounts",
        "AS2I native require_unique_accounts",
        "        require_exact_account_count(accounts, W24_INIT_NATIVE_ACCOUNTS)?;\n        require_unique_accounts(accounts)?;",
        "        require_exact_account_count(accounts, W24_INIT_NATIVE_ACCOUNTS)?;",
        "as2i_duplicate_accounts",
    ),
    (
        "M02_as2i_spl_mint_decimals_overflow",
        "AS2I SPL mint decimals VALUE_LIMIT*10^d overflow check",
        "    crate::vault::value_to_base_units_v1(aspis_statement::VALUE_LIMIT - 1, parsed.decimals)?;",
        "    let _ = parsed.decimals;",
        "as2i_spl_mint_decimals_overflow",
    ),
    (
        "M03_as2i_spl_mint_writable",
        "AS2I SPL mint read-only check",
        "        || mint.is_signer\n        || mint.is_writable\n        || mint.data_len() != LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES",
        "        || mint.is_signer\n        || mint.data_len() != LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES",
        "as2i_spl_mint_writable",
    ),
    (
        "M04_preexisting_underrent_check",
        "AS2I/AS2D/AS2C require_program_owned_zeroed_24 rent exemption check",
        "    if data.len() != exact_bytes\n        || !page_bytes_are_zero(&data)\n        || !rent.is_exempt(account.lamports(), exact_bytes)\n    {",
        "    if data.len() != exact_bytes\n        || !page_bytes_are_zero(&data)\n    {",
        "as2i_preexisting_underrent_master",
    ),
    (
        "M05_as2d_amount_value_limit",
        "AS2D amount < VALUE_LIMIT bound check (encoder+decoder)",
        "    if amount == 0 || amount >= aspis_statement::VALUE_LIMIT {",
        "    if amount == 0 {",
        "as2d_amount_at_value_limit",
    ),
    (
        "M06_as2d_uninitialized_lane_mask",
        "AS2D master initialized_lane_mask bit check",
        "    if master.initialized_lane_mask & (1u8 << u32::from(lane_id)) == 0 {",
        "    if false && master.initialized_lane_mask & (1u8 << u32::from(lane_id)) == 0 {",
        "as2d_uninitialized_lane_mask",
    ),
    (
        "M07_as2d_retained_root_match",
        "AS2D root-page retained current root match",
        "    if retained != *expected_current_root {",
        "    if false && retained != *expected_current_root {",
        "as2d_same_page_wrong_retained_root",
    ),
    (
        "M08_as2d_unused_zero_tail",
        "AS2D root-page unused tail zero-bytes check",
        "    if !page_bytes_are_zero(&data[unused_start..]) {",
        "    if false && !page_bytes_are_zero(&data[unused_start..]) {",
        "as2d_same_page_nonzero_unused_tail",
    ),
    (
        "M09_as2d_spl_post_cpi_delta",
        "AS2D SPL post-CPI exact deposit delta validation",
        """            let (src_after, vault_after) =
                runtime.invoke_copy_two_v1(&plan.instruction, &infos, 0, 2)?;
            validate_exact_deposit_delta_v1(
                slice,
                plan,
                &src_after.copied_data,
                &vault_after.copied_data,
            )""",
        """            let (_src_after, _vault_after) =
                runtime.invoke_copy_two_v1(&plan.instruction, &infos, 0, 2)?;
            Ok(())""",
        "as2d_spl_post_cpi_delta_mismatch",
    ),
    (
        "M10_as2c_lane_progress_check",
        "AS2C monotonic lane progress/regression check",
        "        if progress != 2 {\n            return Err(PoolV1ProgramError::StateHistoryMismatch.into());\n        }",
        "        let _ = progress;",
        "as2c_no_progress_rejected",
    ),
    (
        "M11_as2c_master_complete_lane_mask",
        "AS2C master ALL_LANES_MASK check",
        "        || master.initialized_lane_mask != POOL_V1_PAIR_FOREST_ALL_LANES_MASK",
        "        || false",
        "as2c_master_incomplete_lane_mask",
    ),
    (
        "M12_asq2_stage4_before_stage5",
        "ASQ2 Stage 4 verify_return_data_w24 precedes Stage 5 settle_custody_w24",
        """    // Stage 4 (V2-PIN-2): authenticate verifier return data & prepare afterstate BEFORE custody settlement
    let (lane_bytes, next_root, next_pair_index) =
        verify_return_data_w24(&req, master_acct.key, &lane, &ret_bytes)?;

    // Stage 5: settle custody transfers + post-CPI exact SPL delta checks via `invoke_signed_copy_two_v1`
    settle_custody_w24(
        accounts,
        master_acct,
        layout.token_start,
        withdrawal,
        wd_plan,
        fee_plan,
    )?;""",
        """    // MUTANT: Stage 5 custody BEFORE Stage 4 return-data verification
    settle_custody_w24(
        accounts,
        master_acct,
        layout.token_start,
        withdrawal,
        wd_plan,
        fee_plan,
    )?;

    let (lane_bytes, next_root, next_pair_index) =
        verify_return_data_w24(&req, master_acct.key, &lane, &ret_bytes)?;""",
        "asq2_nonempty_bad_return_data_before_spl_custody_cpi",
    ),
    (
        "M13_as2d_master_owner_readonly",
        "AS2D master account owner + read-only check",
        "    let lane_acct = &accounts[1];\n\n    require_program_account(master_acct, program_id, false)?;",
        "    let lane_acct = &accounts[1];\n\n    let _ = master_acct;",
        "as2d_master_writable",
    ),
    (
        "M14_as2d_master_pda_seed",
        "AS2D master PDA seed + identity.pool check",
        """    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_MASTER_SEED,
            &master.identity.asset_mint,
            &[master.bump],
        ],
        program_id,
        master_acct.key,
    ) || master.identity.pool != master_acct.key.to_bytes()
    {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }

    require_program_account(lane_acct, program_id, true)?;""",
        """    let _ = master.bump;

    require_program_account(lane_acct, program_id, true)?;""",
        "as2d_master_wrong_pda",
    ),
    (
        "M15_as2c_lane_owner_readonly",
        "AS2C checkpoint lane owner + read-only check",
        "    require_program_account(lane_acct, program_id, false)?;",
        "    let _ = lane_acct;",
        "as2c_lane_writable",
    ),
    (
        "M16_f1_marker_key_check",
        "F1 B1 nullifier marker address equality check",
        "    if *marker.key != expected_address || *marker.key == *master_acct.key {",
        "    if false && (*marker.key != expected_address || *marker.key == *master_acct.key) {",
        "asq2_f1_second_spend_pda_bump",
    ),
    (
        "M17_f2_supported_loader",
        "F2 ASQ2 supported_verifier_loader_24 check",
        "        || !supported_verifier_loader_24(verifier_acct.owner)",
        "        || false",
        "asq2_f2_verifier_unsupported_loader",
    ),
    (
        "M18_f2_matches_verifier_owner",
        "F2 ASQ2 auth.matches_verifier_owner check",
        "        || !auth.matches_verifier_owner(verifier_acct.owner)",
        "        || false",
        "asq2_f2_verifier_policy_loader_mismatch",
    ),
    (
        "M19_f4_zero_fee_vault_hints",
        "F4 ASQ2 reject non-zero unused vault bump hints on zero-fee transfer",
        "    if !withdrawal && !has_fee && (vault_auth_bump != 0 || vault_bump != 0) {",
        "    if false && !withdrawal && !has_fee && (vault_auth_bump != 0 || vault_bump != 0) {",
        "asq2_f4_zero_fee_transfer_nonzero_vault_auth_hint",
    ),
    # R01..R15: verbatim single-check mutants from REFEREE-PIN2-B.md
    (
        "R01_asq2_already_consumed_marker",
        "ASQ2 classify_marker_24 reject already-consumed marker (NullifierAlreadyConsumed)",
        """            if &data[0..8] == NULLIFIER_MARKER_24_MAGIC
                && decode_digest24_canonical(&nf).is_ok()
            {
                Err(PoolV1ProgramError::NullifierAlreadyConsumed.into())
            } else {""",
        """            if &data[0..8] == NULLIFIER_MARKER_24_MAGIC
                && decode_digest24_canonical(&nf).is_ok()
            {
                Ok(MarkerPrep24::PopulateProgramOwnedZeroed)
            } else {""",
        "asq2_f1_replay_same_b1_marker",
    ),
    (
        "R02_asq2_binding_hash_check",
        "ASQ2 verify_return_data_w24 binding_hash != expected_binding check",
        """    if result.binding_hash != expected_binding
        || live_seq.checked_add(1) != Some(result.afterstate.next_pair_index)
    {""",
        """    if false && result.binding_hash != expected_binding
        || live_seq.checked_add(1) != Some(result.afterstate.next_pair_index)
    {""",
        "asq2_r02_bad_binding_hash_rejected_before_custody",
    ),
    (
        "R03_asq2_ret_prog_check",
        "ASQ2 ret_prog != *verifier_acct.key return-data emitter check",
        """    if ret_prog != *verifier_acct.key {
        return Err(PoolV1ProgramError::InvalidVerifierReturnData.into());
    }""",
        """    if false && ret_prog != *verifier_acct.key {
        return Err(PoolV1ProgramError::InvalidVerifierReturnData.into());
    }""",
        "asq2_r03_wrong_return_data_program_rejected_before_custody",
    ),
    (
        "R04_asq2_delivery_carrier_check",
        "ASQ2 validate_delivery_carrier_w24 ASC8 delivery carrier check",
        """    // Delivery carrier (`ASC8`) before any CPI/writes (`pair_forest.rs:2788`)
    validate_delivery_carrier_w24(
        program_id,
        sysvar_acct,
        withdrawal,
        &req.payment.delivery_digest(),
    )?;""",
        """    // MUTANT: skip delivery carrier check
    let _ = (sysvar_acct, withdrawal);""",
        "asq2_r04_delivery_digest_mismatch",
    ),
    (
        "R05_asq2_unused_next_page_bump",
        "ASQ2 plan_spend_layout_w24 non-zero unused next_page_bump check",
        """    if cursor == 4 && next_page_bump != 0 {
        return Err(ProgramError::InvalidInstructionData);
    }""",
        """    if false && cursor == 4 && next_page_bump != 0 {
        return Err(ProgramError::InvalidInstructionData);
    }""",
        "asq2_r05_nonzero_unused_next_page_bump",
    ),
    (
        "R06_asq2_spl_post_cpi_delta",
        "ASQ2 settle_spl_plan_w24 validate_exact_withdrawal_delta_v1 check",
        """    validate_exact_withdrawal_delta_v1(
        token_accounts,
        plan,
        &vault_after.copied_data,
        &dest_after.copied_data,
    )""",
        """    let _ = (token_accounts, plan, &vault_after, &dest_after);
    Ok(())""",
        "asq2_r06_spl_post_cpi_delta_mismatch",
    ),
    (
        "R07_asq2_native_fee_rent_floor",
        "ASQ2 plan_custody_transfers_w24 combined native withdrawal+fee rent floor",
        """                if after < rent_min {
                    return Err(PoolV1ProgramError::InsufficientVaultFunds.into());
                }""",
        """                if false && after < rent_min {
                    return Err(PoolV1ProgramError::InsufficientVaultFunds.into());
                }""",
        "asq2_r07_native_vault_zero_drain_below_rent_floor",
    ),
    (
        "R08_asq2_vcheck_owner_and_len",
        "ASQ2 validate_verifier_and_proof_accounts_w24 vcheck owner/len/flags check",
        """    if *vcheck_acct.owner != *verifier_acct.key
        || vcheck_acct.is_writable
        || vcheck_acct.is_signer
        || vcheck_acct.executable
        || vcheck_acct.data_len() != VERIFIER_CHECKPOINT_BYTES
    {
        return Err(PoolV1ProgramError::InvalidVerifierProofAccount.into());
    }""",
        """    let _ = vcheck_acct;""",
        "asq2_r08_vcheck_wrong_owner",
    ),
    (
        "R09_asq2_marker_preexisting_rent_exempt",
        "ASQ2 prepare_marker_account_24 rent-exemption check on pre-existing Pool-owned zeroed marker",
        """    if classify_marker_24(program_id, marker)? != MarkerPrep24::PopulateProgramOwnedZeroed
        || !rent.is_exempt(marker.lamports(), NULLIFIER_MARKER_24_BYTES)
    {""",
        """    if classify_marker_24(program_id, marker)? != MarkerPrep24::PopulateProgramOwnedZeroed
    {""",
        "asq2_r09_preexisting_pool_owned_marker_underrent",
    ),
    (
        "R10_asq2_ckpt_pda_check",
        "ASQ2 decode_and_validate_inputs_w24 checkpoint stored_bump_address_matches check",
        """    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
            master_acct.key.as_ref(),
            &seq_bytes,
            &[ckpt.bump],
        ],
        program_id,
        ckpt_acct.key,
    ) {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }""",
        """    let _ = seq_bytes;""",
        "asq2_r10_forged_ckpt_non_pda",
    ),
    (
        "R11_as2d_payload_max_512",
        "AS2D F5 encrypted-note payload max 512 bytes check",
        """    if declared_payload_len > POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES {
        return Err(PoolV1ProgramError::InvalidEncryptedNotePayload.into());
    }
    if bytes.len() != POOL_V24_DEPOSIT_HEADER_BYTES + declared_payload_len
        || bytes.len() > POOL_V24_DEPOSIT_MAX_BYTES
    {""",
        """    if bytes.len() != POOL_V24_DEPOSIT_HEADER_BYTES + declared_payload_len
    {""",
        "as2d_payload_exceeds_512_max",
    ),
    (
        "R12_as2d_payload_reserved_zero",
        "AS2D v2 reserved byte [53] == 0 check",
        "        || bytes[53] != 0",
        "        || false",
        "as2d_nonzero_reserved_tail",
    ),
    (
        "R13_as2d_native_adjust_after_page_rent",
        "AS2D adjust_deposit_transfer_plan_24 post-page-creation native source lamports check",
        """            native_plan.source_after = match post_page_lamports.checked_sub(native_plan.amount) {
                Some(v) => v,
                None => return Err(PoolV1ProgramError::InsufficientDepositFunds.into()),
            };""",
        """            native_plan.source_after = post_page_lamports.saturating_sub(native_plan.amount);""",
        "as2d_r13_native_insufficient_after_page_rent",
    ),
    (
        "R14_as2c_ckpt_seq_overflow",
        "AS2C checkpoint sequence checked_add(1) overflow check",
        """    let next_ckpt_seq = match ckpt_seq.checked_add(1) {
        Some(v) => v,
        None => return Err(PoolV1ProgramError::ArithmeticOverflow.into()),
    };""",
        """    let next_ckpt_seq = ckpt_seq.wrapping_add(1);""",
        "as2c_checkpoint_seq_overflow",
    ),
    (
        "R15_asq2_global_unique_accounts",
        "ASQ2 plan_spend_layout_w24 require_unique_accounts(accounts) check",
        """    require_exact_account_count(accounts, expected)?;
    require_unique_accounts(accounts)?;
    Ok(SpendLayout24 {""",
        """    require_exact_account_count(accounts, expected)?;
    Ok(SpendLayout24 {""",
        "asq2_r15_duplicate_dest_and_payout_accounts",
    ),
    # L01..L03: output_lane, checkpoint_sequence, and anchor_sequence checks (REFEREE-REVERSE.md / LANEFIX.md)
    (
        "L01_asq2_output_lane_check",
        "ASQ2 decode_and_validate_inputs_w24 req.output_lane != expected_lane_id check",
        """    if req.output_lane != expected_lane_id {
        return Err(PoolV1ProgramError::VerifierDispatchIdentityMismatch.into());
    }""",
        """    if false && req.output_lane != expected_lane_id {
        return Err(PoolV1ProgramError::VerifierDispatchIdentityMismatch.into());
    }""",
        "asq2_l01_wrong_output_lane",
    ),
    (
        "L02_asq2_checkpoint_sequence_check",
        "ASQ2 check_inputs_identity_w24 ckpt.sequence != req.checkpoint_sequence check",
        "        || ckpt.sequence != req.checkpoint_sequence\n",
        "        || false && ckpt.sequence != req.checkpoint_sequence\n",
        "asq2_l02_wrong_checkpoint_sequence",
    ),
    (
        "L03_asq2_anchor_sequence_check",
        "ASQ2 check_inputs_identity_w24 ckpt.sequence != anchor_sequence check",
        "        || ckpt.sequence != anchor_sequence\n",
        "        || false && ckpt.sequence != anchor_sequence\n",
        "asq2_l03_wrong_anchor_sequence",
    ),
    # FG01..FG14: V2-PIN-4 Faerie Gold AS2D v2, format-isolation (D1), and zero-lane-9 (D2) checks
    (
        "FG01_as2d_expected_leaf_index_match",
        "AS2D v2 req.expected_leaf_index != lane.tree.next_leaf_index check",
        """    if req.expected_leaf_index != lane.tree.next_leaf_index {
        return Err(PoolV1ProgramError::StaleDepositLeafIndex.into());
    }""",
        """    if false && req.expected_leaf_index != lane.tree.next_leaf_index {
        return Err(PoolV1ProgramError::StaleDepositLeafIndex.into());
    }""",
        "as2d_fg_stale_expected_leaf_index_duplicate_salt",
    ),
    (
        "FG03_as2d_version_v2",
        "AS2D v2 instruction version == 2 check",
        "        || bytes[4] != POOL_V24_DEPOSIT_INSTRUCTION_VERSION",
        "        || false",
        "as2d_fg_v1_legacy_version_rejected",
    ),
    (
        "FG04_as2d_lane_id_range",
        "AS2D v2 lane_id < LANE_COUNT_24 decode check",
        """    if usize::from(lane_id) >= LANE_COUNT_24 {
        return Err(ProgramError::InvalidInstructionData);
    }""",
        """    if false && usize::from(lane_id) >= LANE_COUNT_24 {
        return Err(ProgramError::InvalidInstructionData);
    }""",
        "as2d_fg_lane_id_out_of_range",
    ),
    (
        "FG05_as2d_expected_leaf_index_capacity",
        "AS2D v2 expected_leaf_index < PAIR_CAPACITY_24 decode check",
        """    if expected_leaf_index >= PAIR_CAPACITY_24 {
        return Err(ProgramError::InvalidInstructionData);
    }""",
        """    if false && expected_leaf_index >= PAIR_CAPACITY_24 {
        return Err(ProgramError::InvalidInstructionData);
    }""",
        "as2d_fg_expected_leaf_index_at_capacity",
    ),
    (
        "FG06_as2d_derive_salt_leaf_index",
        "AS2D v2 deposit salt derivation binds lane.tree.next_leaf_index",
        "    let salt = derive_deposit_salt_24_pool(lane_id, lane.tree.next_leaf_index);",
        "    let salt = derive_deposit_salt_24_pool(lane_id, 0);",
        "as2d_native_same_page_ok",
    ),
    (
        "FG07_as2d_derive_salt_lane_id",
        "AS2D v2 deposit salt derivation binds lane_id",
        "    let salt = derive_deposit_salt_24_pool(lane_id, lane.tree.next_leaf_index);",
        "    let salt = derive_deposit_salt_24_pool(0, lane.tree.next_leaf_index);",
        "as2d_native_genesis_ok",
    ),
    (
        "FG08_d1_master_version_v3",
        "D1 Pool master decode rejects PIN-2 version 2 (pair_forest_accounts.rs)",
        """    if bytes[4] != POOL_V1_PAIR_FOREST_MASTER_VERSION {
        return Err(PoolV1PairForestAccountErrorV1::WrongVersion);
    }""",
        """    if bytes[4] != POOL_V1_PAIR_FOREST_MASTER_VERSION && bytes[4] != 2 {
        return Err(PoolV1PairForestAccountErrorV1::WrongVersion);
    }""",
        "as2d_fg_pin2_master_version_rejected",
        "crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs",
        True,  # also weaken format-binding check in same mutant so master v2 would actually pass!
    ),
    (
        "FG09_d1_lane_version_v2",
        "D1 PairForestLaneState24::decode rejects PIN-2 lane version 1 (f5w24_types.rs)",
        "            || bytes[8] != LANE_ACCOUNT_24_VERSION",
        "            || (bytes[8] != LANE_ACCOUNT_24_VERSION && bytes[8] != 1)",
        "as2d_fg_pin2_lane_version_rejected",
        "crates/aspis-statement/src/pool_v1/f5w24_types.rs",
    ),
    (
        "FG10_d1_checkpoint_magic_v2",
        "D1 PairForestCheckpoint24::decode rejects PIN-2 magic ASPF24C1 (f5w24_types.rs)",
        "            || &bytes[0..8] != MAGIC_CHECKPOINT_24",
        "            || (&bytes[0..8] != MAGIC_CHECKPOINT_24 && &bytes[0..8] != b\"ASPF24C1\")",
        "asq2_fg_pin2_checkpoint_magic_rejected",
        "crates/aspis-statement/src/pool_v1/f5w24_types.rs",
    ),
    (
        "FG11_d1_root_page_version_v2",
        "D1 root-page validator rejects PIN-2 ROOT_PAGE_24_VERSION = 1 (pair_forest_w24.rs)",
        "        || data[4] != ROOT_PAGE_24_VERSION",
        "        || (data[4] != ROOT_PAGE_24_VERSION && data[4] != 1)",
        "as2d_fg_pin2_root_page_version_rejected",
    ),
    (
        "FG12_d1_stale_deposit_distinct_error",
        "D1 AS2D stale expected_leaf_index returns distinct StaleDepositLeafIndex (0x4153_203A)",
        """    if req.expected_leaf_index != lane.tree.next_leaf_index {
        return Err(PoolV1ProgramError::StaleDepositLeafIndex.into());
    }""",
        """    if req.expected_leaf_index != lane.tree.next_leaf_index {
        return Err(PoolV1ProgramError::StateHistoryMismatch.into());
    }""",
        "as2d_fg_stale_expected_leaf_index_duplicate_salt",
    ),
    # B3P01..B3P06: V2-PIN-5 Option B3 pair-leaf domain separation & PIN-4 format isolation
    (
        "B3P01_as2d_pair_leaf_legacy_tweak",
        "B3 AS2D uses pair_leaf_compress_24_pool (0x4153_1006), not merkle_node_compress_24_pool (0x4153_1005)",
        "    let leaf_digest = pair_leaf_compress_24_pool(&commitment, &zero_digest, false);",
        "    let leaf_digest = merkle_node_compress_24_pool(&commitment, &zero_digest);",
        "as2d_b3_zero_lane9_commitment_accepted",
    ),
    (
        "B3P02_as2d_pair_leaf_occ_true",
        "B3 AS2D sets second_occupied = false (0) on single-output deposit leaves",
        "    let leaf_digest = pair_leaf_compress_24_pool(&commitment, &zero_digest, false);",
        "    let leaf_digest = pair_leaf_compress_24_pool(&commitment, &zero_digest, true);",
        "as2d_b3_zero_lane9_commitment_accepted",
    ),
    (
        "B3P03_pin4_master_version_v4",
        "B3 Pool master decode rejects PIN-4 version 3 (pair_forest_accounts.rs)",
        """    if bytes[4] != POOL_V1_PAIR_FOREST_MASTER_VERSION {
        return Err(PoolV1PairForestAccountErrorV1::WrongVersion);
    }""",
        """    if bytes[4] != POOL_V1_PAIR_FOREST_MASTER_VERSION && bytes[4] != 3 {
        return Err(PoolV1PairForestAccountErrorV1::WrongVersion);
    }""",
        "as2d_b3_pin4_master_version_rejected",
        "crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs",
        True,
    ),
    (
        "B3P04_pin4_lane_version_v3",
        "B3 PairForestLaneState24::decode rejects PIN-4 lane version 2 (f5w24_types.rs)",
        "            || bytes[8] != LANE_ACCOUNT_24_VERSION",
        "            || (bytes[8] != LANE_ACCOUNT_24_VERSION && bytes[8] != 2)",
        "as2d_b3_pin4_lane_version_rejected",
        "crates/aspis-statement/src/pool_v1/f5w24_types.rs",
    ),
    (
        "B3P05_pin4_checkpoint_magic_v3",
        "B3 PairForestCheckpoint24::decode rejects PIN-4 magic ASPF24C2 (f5w24_types.rs)",
        "            || &bytes[0..8] != MAGIC_CHECKPOINT_24",
        "            || (&bytes[0..8] != MAGIC_CHECKPOINT_24 && &bytes[0..8] != b\"ASPF24C2\")",
        "asq2_b3_pin4_checkpoint_magic_rejected",
        "crates/aspis-statement/src/pool_v1/f5w24_types.rs",
    ),
    (
        "B3P06_pin4_root_page_version_v3",
        "B3 root-page validator rejects PIN-4 ROOT_PAGE_24_VERSION = 2 (pair_forest_w24.rs)",
        "        || data[4] != ROOT_PAGE_24_VERSION",
        "        || (data[4] != ROOT_PAGE_24_VERSION && data[4] != 2)",
        "as2d_b3_pin4_root_page_version_rejected",
    ),
    # REF_M10..REF_M11: referee Pool occupancy & domain-separation single-check mutants (REFEREE-PIN5.md)
    (
        "REF_M10_pool_as2d_nonzero_second_slot",
        "REF AS2D passes &commitment instead of &zero_digest to pair_leaf_compress_24_pool",
        "    let leaf_digest = pair_leaf_compress_24_pool(&commitment, &zero_digest, false);",
        "    let leaf_digest = pair_leaf_compress_24_pool(&commitment, &commitment, false);",
        "as2d_native_genesis_ok",
    ),
    (
        "REF_M11_pool_internal_node_uses_pair_leaf_tweak",
        "REF Pool merkle_node_compress_24_pool uses PAIR_LEAF_COMPRESSION_TWEAK_24 instead of MERKLE_NODE_COMPRESSION_V3_TWEAK",
        "    st[23] = MERKLE_NODE_COMPRESSION_V3_TWEAK;",
        "    st[23] = PAIR_LEAF_COMPRESSION_TWEAK_24;",
        "as2d_native_genesis_ok",
    ),
    # X01..X05 (V2-PIN-6): payment expiry check in process_pair_forest_terminal_w24
    (
        "X01_pool_expiry_check_removed",
        "V2-PIN-6 Pool: the expiry comparison is removed",
        "    if current_slot > req.payment.expiry_slot() as u64 {\n        return Err(PoolV1ProgramError::PaymentExpired.into());\n    }\n",
        "",
        "asq2_expiry_clock_past_u32_range_rejected",
    ),
    (
        "X02_pool_expiry_boundary_rejected",
        "V2-PIN-6 Pool: `>` becomes `>=`, so clock == expiry_slot is rejected",
        "current_slot > req.payment.expiry_slot() as u64",
        "current_slot >= req.payment.expiry_slot() as u64",
        "asq2_expiry_clock_equals_expiry_ok",
    ),
    (
        "X03_pool_expiry_truncated_to_u16",
        "V2-PIN-6 Pool: expiry_slot is compared as a u16",
        "current_slot > req.payment.expiry_slot() as u64",
        "current_slot > (req.payment.expiry_slot() as u16) as u64",
        "asq2_expiry_clock_equals_expiry_ok",
    ),
    (
        "X04_pool_expiry_wrong_error",
        "V2-PIN-6 Pool: an expired payment returns a different error than PaymentExpired",
        "        return Err(PoolV1ProgramError::PaymentExpired.into());\n    }\n",
        "        return Err(PoolV1ProgramError::StaleDepositLeafIndex.into());\n    }\n",
        "pool_expiry_expired_by_one_slot",
    ),
    (
        "X05_pool_expiry_one_slot_grace",
        "V2-PIN-6 Pool: an expired payment is accepted for one more slot (clock == expiry_slot + 1)",
        "current_slot > req.payment.expiry_slot() as u64",
        "current_slot.saturating_sub(1) > req.payment.expiry_slot() as u64",
        "pool_expiry_expired_by_one_slot",
    ),
]


# B3V01..B3V06b + REF_M01..REF_M09: Option B3 + Option D1 + referee verifier/adapter single-check mutants
# Tuple: (id, desc, old, new, expected_test, rel[, forge_mode])
VERIFIER_MUTATIONS = [
    (
        "B3V01_magic_accept_pin4",
        "f5w24_format.rs parse_shape_f5 rejects V2-PIN-4 ASPIS5F4 magic",
        "        || &proof[..8] != MAGIC",
        "        || (&proof[..8] != MAGIC && &proof[..8] != b\"ASPIS5F4\")",
        "asq2_b3_pin4_magic_proof_rejected",
        "crates/aspis-r1-cost-probe/src/f5w24_format.rs",
        None,
    ),
    (
        "B3V02_adapter_revert_pin4_bindings",
        "r1_pool_adapter_w24.rs V2-PIN-5 PROFILE_BINDING / RELEASE_BINDING isolates from V2-PIN-4",
        """#[cfg(feature = "private-leaf-salts")]
const PROFILE_BINDING: [u8; 32] = [
    0xdb, 0x47, 0xc8, 0xa2, 0x3d, 0x29, 0x1b, 0x4f, 0x0e, 0x32, 0x1a, 0xf8, 0x2f, 0xe5, 0x66, 0xee,
    0xe7, 0x98, 0x68, 0xe5, 0x79, 0x13, 0x55, 0xe6, 0x53, 0x78, 0x79, 0x52, 0x97, 0x05, 0x19, 0xef,
];
#[cfg(feature = "private-leaf-salts")]
const RELEASE_BINDING: [u8; 32] = [
    0x84, 0x7c, 0x81, 0xe2, 0xb6, 0xaa, 0xc3, 0xb1, 0x4f, 0x50, 0x58, 0xb7, 0xb9, 0x77, 0xf4, 0x44,
    0x43, 0x14, 0x62, 0xa4, 0xc2, 0xae, 0x07, 0xc5, 0x87, 0x62, 0xe8, 0x53, 0x76, 0xf1, 0x3b, 0x14,
];""",
        """#[cfg(feature = "private-leaf-salts")]
const PROFILE_BINDING: [u8; 32] = [
    0xa7, 0x6c, 0x58, 0x25, 0x64, 0x31, 0xfa, 0x20, 0x9a, 0xfa, 0xf1, 0xd7, 0x48, 0xf7, 0x69, 0x35,
    0xb4, 0xad, 0x51, 0x1e, 0xb6, 0xbe, 0x68, 0x61, 0x8e, 0x31, 0xd5, 0xb9, 0xd8, 0x02, 0xac, 0x54,
];
#[cfg(feature = "private-leaf-salts")]
const RELEASE_BINDING: [u8; 32] = [
    0x24, 0xb8, 0x04, 0x57, 0xb2, 0x13, 0x0e, 0xc7, 0x78, 0xfa, 0x24, 0x9c, 0xd1, 0x76, 0xb7, 0x8b,
    0x9f, 0xe3, 0x2c, 0xb7, 0x76, 0xc2, 0x43, 0xf3, 0x04, 0x14, 0x92, 0xa8, 0x97, 0x31, 0x91, 0xe5,
];""",
        "asq2_b3_pin4_profile_release_binding_rejected",
        "programs/r1-cost-probe/src/r1_pool_adapter_w24.rs",
        None,
    ),
    (
        "B3V03_terminal_drop_salt_domain",
        "f5w24_terminal.rs Block 29/32 DOMAIN_CHANGE_SALT / DOMAIN_RECIPIENT_SALT absorb check",
        "        .sub(qm31_pack_base4(&[low12_salt_dom, QM31::ZERO, QM31::ZERO, QM31::ZERO]));",
        "        ;",
        "asq2_fg_derived_salt_withdrawal_ok",
        "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
        None,
    ),
    (
        "B3V04_terminal_keep_block29_fixed",
        "f5w24_terminal.rs unfixes Block 29 initial state for ChangeSaltCarry",
        "            sel.high[3]\n                .add(sel.high[27])\n                .add(sel.high[28])\n                .add(sel.high[32]),",
        "            sel.high[3]\n                .add(sel.high[27])\n                .add(sel.high[28])\n                .add(sel.high[29])\n                .add(sel.high[32]),",
        "asq2_fg_derived_salt_withdrawal_ok",
        "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
        None,
    ),
    (
        "B3V05_terminal_drop_pair_leaf_tweak",
        "f5w24_terminal.rs PAIR_LEAF_COMPRESSION_TWEAK (+1 on Blocks 4 & 33 lane 23)",
        """    let lane23_tweak = node_init_sel
        .mul_m31(MERKLE_NODE_COMPRESSION_V3_TWEAK)
        .add(pair_leaf_init);""",
        """    let lane23_tweak = node_init_sel
        .mul_m31(MERKLE_NODE_COMPRESSION_V3_TWEAK);""",
        "asq2_fg_derived_salt_withdrawal_ok",
        "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
        None,
    ),
    # Split former B3V06 into Transfer-only (REF_M06) and Withdrawal-only (REF_M07)
    (
        "B3V06a_REF_M06_ver_transfer_out_occ_zero",
        "f5w24_terminal.rs Block 33 lane 22 pinned to 0 on PrivateTransfer only (Withdrawal unchanged; REF_M06)",
        "        Variant24::PrivateTransfer => (Prepared::new(full_init_sel), out_leaf_init),",
        "        Variant24::PrivateTransfer => (Prepared::new(full_init_sel), QM31::ZERO),",
        "fg valid transfer",
        "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
        None,
    ),
    (
        "B3V06b_REF_M07_ver_withdrawal_out_occ_one",
        "f5w24_terminal.rs Block 33 lane 22 pinned to 1 on Withdrawal only (Transfer unchanged; REF_M07)",
        "        Variant24::Withdrawal => (Prepared::new(full_init_sel.add(out_leaf_init)), QM31::ZERO),",
        "        Variant24::Withdrawal => (Prepared::new(full_init_sel.add(out_leaf_init)), out_leaf_init),",
        "F1 Spend #1 failed",
        "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
        None,
    ),
    # REF_M01..REF_M03: weakened-AIR verifier mutants paired with real 65,372 B forged STARK proofs (v2_pin5_forged)
    (
        "REF_M01_ver_drop_empty_slot_spend_check",
        "REF Drop row 1017 empty-slot spend guard z[1]*(1-occ)=0 (+ forge1 65,372 B forged proof)",
        "        z[1].mul(QM31::ONE.sub(occ)),",
        "        QM31::ZERO,",
        "F1 Spend #1 failed",
        "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
        "forge1",
    ),
    (
        "REF_M02_ver_drop_occ_boolean_check",
        "REF Drop row 1017 occupancy booleanity occ*(occ-1)=0 (+ forge2 65,372 B forged proof)",
        "        occ.mul(occ.sub(QM31::ONE)),",
        "        QM31::ZERO,",
        "F1 Spend #1 failed",
        "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
        "forge2",
    ),
    (
        "REF_M03_ver_drop_withdrawal_right_zero_pin",
        "REF Drop Withdrawal Block 33 lanes 10..20 zero-pinning in p_right (+ forge3 65,372 B forged proof)",
        "        Variant24::Withdrawal => (Prepared::new(full_init_sel.add(out_leaf_init)), QM31::ZERO),",
        "        Variant24::Withdrawal => (Prepared::new(full_init_sel), QM31::ZERO),",
        "F1 Spend #1 failed",
        "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
        "forge3",
    ),
    # REF_M04..REF_M05, REF_M08..REF_M09: remaining referee verifier single-check mutants
    (
        "REF_M04_ver_drop_block4_pair_leaf_tweak",
        "REF Drop PAIR_LEAF_COMPRESSION_TWEAK (+1) on input Block 4 only",
        "    let pair_leaf_init = in_leaf_init.add(out_leaf_init);",
        "    let pair_leaf_init = out_leaf_init;",
        "F1 Spend #1 failed",
        "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
        None,
    ),
    (
        "REF_M05_ver_drop_block33_pair_leaf_tweak",
        "REF Drop PAIR_LEAF_COMPRESSION_TWEAK (+1) on output Block 33 only",
        "    let pair_leaf_init = in_leaf_init.add(out_leaf_init);",
        "    let pair_leaf_init = in_leaf_init;",
        "F1 Spend #1 failed",
        "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
        None,
    ),
    (
        "REF_M08_ver_pin_block4_occ_zero",
        "REF Pin Block 4 lane 22 to 0 instead of unpinning via in_leaf_init*z[22]",
        "    let lane22_adj = in_leaf_init.mul(z[22]).add(out_leaf_occ);",
        "    let lane22_adj = out_leaf_occ;",
        "F1 Spend #1 failed",
        "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
        None,
    ),
    (
        "REF_M09_ver_unlink_input_occ_copy_on_wd",
        "REF Restrict InputLeafOccupancy copy link (64[22]->1017[0]) to Transfer only (wk: 0 -> 1)",
        "    CopyLink24 { tag: 1140850703, wk: 0, wl: 0, p_row: 64, p_slot: 0, p_pat: 11, p_gl: 0, p_gpl: 16, c_row: 1017, c_slot: 0, c_pat: 6, c_gl: 22, c_gpl: 35 },",
        "    CopyLink24 { tag: 1140850703, wk: 1, wl: 0, p_row: 64, p_slot: 0, p_pat: 11, p_gl: 0, p_gpl: 16, c_row: 1017, c_slot: 0, c_pat: 6, c_gl: 22, c_gpl: 35 },",
        "F1 Spend #1 failed",
        "crates/aspis-statement/src/pool_v1/f5w24_copy.rs",
        None,
    ),
    # X06..X09 (V2-PIN-6): the expiry bytes in the verifier's view of the statement
    (
        "X06_ver_decode_ignores_expiry",
        "V2-PIN-6 verifier: the decoded statement has expiry_slot = 0 (the transcript no longer carries the proved expiry)",
        "        let expiry_slot = u32::from_le_bytes(bytes[312..316].try_into().map_err(|_| ())?);\n",
        "        let expiry_slot = 0u32;\n",
        "asq2_expiry_tampered_after_proving_rejected",
        "crates/aspis-statement/src/pool_v1/f5w24_types.rs",
        None,
    ),
    (
        "X07_ver_encode_drops_expiry",
        "V2-PIN-6 verifier: encode writes zero in bytes 312..316 (expiry not in the public bytes)",
        "                out[312..316].copy_from_slice(&p.expiry_slot.to_le_bytes());\n",
        "                out[312..316].copy_from_slice(&[0u8; 4]);\n",
        "asq2_expiry_tampered_after_proving_rejected",
        "crates/aspis-statement/src/pool_v1/f5w24_types.rs",
        None,
    ),
    (
        "X08_ver_decode_requires_zero_pad",
        "V2-PIN-6 verifier: decode again requires bytes 312..316 to be zero (the V2-PIN-5 rule)",
        "if bytes.len() != PAYMENT_STATEMENT_24_BYTES {",
        "if bytes.len() != PAYMENT_STATEMENT_24_BYTES || bytes[312..316] != [0u8; 4] {",
        "asq2_expiry_clock_equals_expiry_ok",
        "crates/aspis-statement/src/pool_v1/f5w24_types.rs",
        None,
    ),
    (
        "X09_ver_decode_expiry_big_endian",
        "V2-PIN-6 verifier: expiry_slot read big endian",
        "        let expiry_slot = u32::from_le_bytes(bytes[312..316].try_into().map_err(|_| ())?);\n",
        "        let expiry_slot = u32::from_be_bytes(bytes[312..316].try_into().map_err(|_| ())?);\n",
        "asq2_expiry_tampered_after_proving_rejected",
        "crates/aspis-statement/src/pool_v1/f5w24_types.rs",
        None,
    ),
    # X06, X07 and X09 change the decoded or re-encoded expiry field. The on-chain verifier absorbs the raw 316
    # payment bytes (CanonicalPublicSlices), so the decoded field is not an input to its transcript: those three
    # are equivalent mutants on the SBF path and are reported as survivors. X10 removes the expiry bytes from the
    # raw bytes the on-chain transcript absorbs.
    (
        "X10_ver_transcript_omits_expiry_bytes",
        "V2-PIN-6 verifier: the on-chain transcript absorbs pay_bytes[..312] (the expiry bytes are not bound)",
        "            s.pay_bytes,\n            &meta,\n",
        "            &s.pay_bytes[..312],\n            &meta,\n",
        "F1 Spend",
        "crates/aspis-r1-cost-probe/src/f5w24_verify.rs",
        None,
    ),
]

if CHECK_ONLY:
    bad = 0
    for entry in MUTATIONS:
        mid, old, rel = entry[0], entry[2], (entry[5] if len(entry) > 5 else DEFAULT_REL)
        n = orig_text(rel).count(old)
        want = 2 if mid in ("M05_as2d_amount_value_limit", "R01_asq2_already_consumed_marker") else None
        ok = (n >= 1) if mid in ("FG08_d1_master_version_v3", "B3P03_pin4_master_version_v4") else (n == (want or 1))
        if not ok:
            bad += 1
        print(("ok   " if ok else "FAIL ") + f"{mid}: {n} match(es) in {rel}")
    for mid, desc, old, new, expected_test, rel, forge_mode in VERIFIER_MUTATIONS:
        n = orig_text(rel).count(old)
        ok = n == (2 if mid == "X07_ver_encode_drops_expiry" else 1)
        if forge_mode is not None:
            h = W / "harness" / rel
            ok = ok and h.exists() and h.read_text().count(old) == 1
        if not ok:
            bad += 1
        print(("ok   " if ok else "FAIL ") + f"{mid}: {n} match(es) in {rel}")
    print(f"anchor check: {len(MUTATIONS) + len(VERIFIER_MUTATIONS)} mutants, {bad} failing")
    sys.exit(1 if bad else 0)

home = os.environ["HOME"]
env = os.environ.copy()
env["PATH"] = f"{home}/.cargo/bin:{home}/.local/share/solana/install/active_release/bin:/usr/bin:/bin"
for k in ("RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_ENCODED_RUSTFLAGS", "ASPIS_R1_POOL_PROGRAM_ID", "ASPIS_R1_REGISTRY_PROGRAM_ID"):
    env.pop(k, None)
env["CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS"] = "-C link-arg=--threads=3"
env["CARGO_TARGET_DIR"] = str(MUT_TARGET)
env_pool = env.copy()
# Verifier at ELFSIZE variant N (pin18/sbf_build.sh): fat LTO, one codegen unit, opt-level 2, in its own target directory.
env_ver = env.copy()
env_ver["CARGO_TARGET_DIR"] = str(MUT_TARGET) + "-ver"
env_ver["CARGO_PROFILE_RELEASE_LTO"] = "fat"
env_ver["CARGO_PROFILE_RELEASE_CODEGEN_UNITS"] = "1"
env_ver["CARGO_PROFILE_RELEASE_OPT_LEVEL"] = "2"
env["CARGO_NET_OFFLINE"] = "true"
env["CARGO_BUILD_JOBS"] = "3"

HARNESS_DIR = W / "harness"
# the feature set of build_harness.sh, so that the forged binary reuses the compiled dependency tree
HARNESS_FEATURES = ",".join(["r1p-check", "aspis-r1-cost-probe/deterministic-test-seed"] + [f"aspis-statement/pool-v1-pair-forest-{x}-audit" for x in ["active-mask-basis", "binary-copy-weights", "copy-finish-dot-basis", "copy-pattern-basis", "copy-selector-tensor-basis", "copy-tag-dot-basis", "endpoint-selector-cache", "packed-digest", "packed-digest-selector-tensor", "packed-range", "pattern-window", "semantic-factor"]])
HARNESS_TARGET = W / "harness-target"
H_TERM_REL = "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs"
H_TERM_ORIG = (HARNESS_DIR / H_TERM_REL).read_text() if (HARNESS_DIR / H_TERM_REL).exists() else None
host_env = env.copy()
host_env["CARGO_TARGET_DIR"] = str(HARNESS_TARGET)


def restore_harness_term() -> None:
    if H_TERM_ORIG is not None:
        (HARNESS_DIR / H_TERM_REL).write_text(H_TERM_ORIG)


def run_forged_proof_check(mid: str, forge_mode: str, old: str, new: str, mut_ver: str, out_dir: Path) -> dict:
    assert H_TERM_ORIG is not None, "missing harness f5w24_terminal.rs for forged proof check"
    assert H_TERM_ORIG.count(old) == 1, f"{mid}: expected 1 match in harness {H_TERM_REL}"
    (HARNESS_DIR / H_TERM_REL).write_text(H_TERM_ORIG.replace(old, new, 1))
    try:
        bf = subprocess.run([
            "systemd-run", "--user", "--scope", "-q",
            "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
            "cargo", "build", "--release", "--offline", "-j", "3",
            "--manifest-path", str(HARNESS_DIR / "stage/proofs/emission/r1-cost-probe/Cargo.toml"),
            "--features", HARNESS_FEATURES,
            "--bin", "v2_pin6_forged",
        ], cwd=HARNESS_DIR, env=host_env, capture_output=True, text=True)
        assert bf.returncode == 0, f"{mid} v2_pin6_forged build failed:\n" + bf.stderr[-1500:]
        fbin = HARNESS_TARGET / "release/v2_pin6_forged"
        fjson = out_dir / f"{forge_mode}.json"
        tf = subprocess.run([
            "systemd-run", "--user", "--scope", "-q",
            "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
            str(fbin), forge_mode, str(BASE_POOL), str(NOOP), str(REAL_VER), mut_ver, str(fjson),
        ], env=host_env, capture_output=True, text=True)
        assert tf.returncode == 0, f"{mid} forged proof check failed:\n{tf.stderr[-1500:]}\n{tf.stdout[-1000:]}"
        print(f"    [{mid}] {tf.stdout.strip()}", flush=True)
        return json.loads(fjson.read_text())
    finally:
        restore_harness_term()


def first_err_line(stderr: str, stdout: str) -> str:
    for line in stderr.strip().splitlines():
        s = line.strip()
        if s and not s.startswith("note: run with"):
            return s
    lines = stdout.strip().splitlines()
    return lines[-1].strip() if lines else ""


run_rec = BIN_REC.exists() and bool(env.get("SIM_SIGNER"))
# Baseline sanity check: unmutated pinned Pool ELF MUST pass both suites before any mutation runs.
base_p = subprocess.run([
    "systemd-run", "--user", "--scope", "-q",
    "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
    str(BIN), str(BASE_POOL), str(NOOP), str(BAD_RET), str(REAL_VER),
    str(W / "res/mut/baseline_negative.json"), str(CACHE),
], env=env, capture_output=True, text=True)
assert base_p.returncode == 0, f"baseline v2_pin6_negative failed:\n{base_p.stderr[-1000:]}\n{base_p.stdout[-1000:]}"
if run_rec:
    base_r = subprocess.run([
        "systemd-run", "--user", "--scope", "-q",
        "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
        str(BIN_REC), str(BASE_POOL), str(REAL_VER), str(NOOP),
        str(W / "res/mut/baseline_record.json"),
    ], env=env, capture_output=True, text=True)
    assert base_r.returncode == 0, f"baseline v2_record_negative failed:\n{base_r.stderr[-1000:]}\n{base_r.stdout[-1000:]}"
print(f"BASELINE CHECK PASSED (pin6_negative=OK, record_negative={'OK' if run_rec else 'SKIP'})", flush=True)

results = []
try:
    for entry in (MUTATIONS if PART in ("pool", "all") else []):
        mid, desc, old, new, expected_test = entry[:5]
        rel = entry[5] if len(entry) > 5 else DEFAULT_REL
        weaken_binding = entry[6] if len(entry) > 6 else False
        src_orig = orig_text(rel)
        target_file = SRC / rel
        cnt = src_orig.count(old)
        if mid in ("M05_as2d_amount_value_limit", "R01_asq2_already_consumed_marker"):
            assert cnt == 2, f"{mid}: expected 2 matches, got {cnt}"
            mutated = src_orig.replace(old, new)
        elif mid in ("FG08_d1_master_version_v3", "B3P03_pin4_master_version_v4"):
            assert cnt >= 1, f"{mid}: expected >=1 match, got {cnt}"
            mutated = src_orig.replace(old, new)
            if weaken_binding:
                b_old = """    if bytes[8..40] != POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING[..] {
        return Err(PoolV1PairForestAccountErrorV1::WrongFormatBinding);
    }"""
                b_new = """    if false && bytes[8..40] != POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING[..] {
        return Err(PoolV1PairForestAccountErrorV1::WrongFormatBinding);
    }"""
                assert b_old in mutated, f"{mid}: binding check not found"
                mutated = mutated.replace(b_old, b_new)
        else:
            assert cnt == 1, f"{mid}: expected 1 match, got {cnt}"
            mutated = src_orig.replace(old, new, 1)
        target_file.write_text(mutated)
        out_dir = ELF_DIR / mid
        out_dir.mkdir(parents=True, exist_ok=True)
        b = subprocess.run([
            "systemd-run", "--user", "--scope", "-q",
            "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
            "cargo-build-sbf",
            "--manifest-path", "programs/aspis-pool/Cargo.toml",
            "--features", "v7-pair-forest-one-tx-candidate,r1-split-checkpoint",
            "--tools-version", "v1.57", "--arch", "v3", "-j", "3",
            "--sbf-out-dir", str(out_dir), "--", "--locked",
        ], cwd=SRC, env=env_pool, capture_output=True, text=True)
        assert b.returncode == 0, f"{mid} build failed:\n" + b.stderr[-1500:]
        elf = str(out_dir / "aspis_pool.so")
        t = subprocess.run([
            "systemd-run", "--user", "--scope", "-q",
            "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
            str(BIN), elf, str(NOOP), str(BAD_RET), str(REAL_VER),
            str(out_dir / "neg.json"), str(CACHE),
        ], env=env, capture_output=True, text=True)
        killed_pin2 = (t.returncode != 0)
        combined = (t.stderr + "\n" + t.stdout).strip()
        err_line = first_err_line(t.stderr, t.stdout)
        matched_expected = (expected_test in combined)

        killed_rec = None
        rec_tail = ""
        if (mid.startswith("R") or mid.startswith("X0") and mid[2] in "12345") and run_rec:
            neg_cache_src = REC_CACHE
            neg_cache_dst = out_dir / "f5h-neg-cache"
            if neg_cache_src.exists() and not neg_cache_dst.exists():
                neg_cache_dst.symlink_to(neg_cache_src)
            tr = subprocess.run([
                "systemd-run", "--user", "--scope", "-q",
                "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
                str(BIN_REC), elf, str(REAL_VER), str(NOOP),
                str(out_dir / "neg_rec.json"),
            ], env=env, capture_output=True, text=True)
            killed_rec = (tr.returncode != 0)
            rec_tail = first_err_line(tr.stderr, tr.stdout)[:160]

        killed = killed_pin2 or bool(killed_rec)
        rec_tag = f" | rec={str(killed_rec):5s}" if killed_rec is not None else ""
        print(f"  {mid:40s} | pin2={str(killed_pin2):5s}{rec_tag} | expected_hit={str(matched_expected):5s} | {err_line[:100]}", flush=True)
        row = {
            "id": mid,
            "description": desc,
            "expected_test": expected_test,
            "killed": killed,
            "killed_by_pin6_negative": killed_pin2,
            "matched_expected": matched_expected,
            "exit_code": t.returncode,
            "tail": err_line[:240],
        }
        if killed_rec is not None:
            row["killed_by_record_negative"] = killed_rec
            row["record_tail"] = rec_tail
        results.append(row)
        restore_all()
    for mid, desc, old, new, expected_test, rel, forge_mode in (VERIFIER_MUTATIONS if PART in ("verifier", "all") else []):
        if os.environ.get("MUT_ONLY") and not mid.startswith(os.environ["MUT_ONLY"]):
            continue
        src_orig = orig_text(rel)
        target_file = SRC / rel
        cnt = src_orig.count(old)
        if mid == "X07_ver_encode_drops_expiry":
            assert cnt == 2, f"{mid}: expected 2 matches in {rel}, got {cnt}"
            target_file.write_text(src_orig.replace(old, new))
        else:
            assert cnt == 1, f"{mid}: expected 1 match in {rel}, got {cnt}"
            target_file.write_text(src_orig.replace(old, new, 1))
        out_dir = ELF_DIR / mid
        out_dir.mkdir(parents=True, exist_ok=True)
        b = subprocess.run([
            "systemd-run", "--user", "--scope", "-q",
            "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
            "cargo-build-sbf",
            "--manifest-path", "programs/r1-cost-probe/Cargo.toml",
            "--features", "aspis",
            "--tools-version", "v1.57", "--arch", "v3", "-j", "3",
            "--sbf-out-dir", str(out_dir), "--", "--locked",
        ], cwd=SRC, env=env_ver, capture_output=True, text=True)
        assert b.returncode == 0, f"{mid} verifier build failed:\n" + b.stderr[-1500:]
        mut_ver = str(out_dir / "aspis_r1_cost_probe_program.so")
        t = subprocess.run([
            "systemd-run", "--user", "--scope", "-q",
            "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
            str(BIN), str(BASE_POOL), str(NOOP), str(BAD_RET), mut_ver,
            str(out_dir / "neg.json"), str(CACHE),
        ], env=env, capture_output=True, text=True)
        killed = (t.returncode != 0)
        combined = (t.stderr + "\n" + t.stdout).strip()
        err_line = first_err_line(t.stderr, t.stdout)
        matched_expected = (expected_test in combined)
        killed_rec_v = None
        if mid.startswith("X0") and run_rec:
            # The expiry mutants of the verifier are killed by tests that need real proofs: an expiry edited after proving.
            neg_cache_dst = out_dir / "f5h-neg-cache"
            if REC_CACHE.exists() and not neg_cache_dst.exists():
                neg_cache_dst.symlink_to(REC_CACHE)
            tr = subprocess.run([
                "systemd-run", "--user", "--scope", "-q",
                "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
                str(BIN_REC), str(BASE_POOL), mut_ver, str(NOOP), str(out_dir / "neg_rec.json"),
            ], env=env, capture_output=True, text=True)
            killed_rec_v = (tr.returncode != 0)
            if killed_rec_v and not killed:
                err_line = first_err_line(tr.stderr, tr.stdout)
                matched_expected = (expected_test in (tr.stderr + "\n" + tr.stdout))
            killed = killed or killed_rec_v
        forged_report = None
        killed_by_forged = None
        if forge_mode is not None:
            forged_report = run_forged_proof_check(mid, forge_mode, old, new, mut_ver, out_dir)
            killed_by_forged = bool(forged_report["unmutated_rejected"] and forged_report["mutated_accepted"])
        forged_tag = f" | forged={str(killed_by_forged):5s}" if killed_by_forged is not None else ""
        print(f"  {mid:44s} | ver ={str(killed):5s}{forged_tag} | expected_hit={str(matched_expected):5s} | {err_line[:90]}", flush=True)
        row = {
            "id": mid,
            "description": desc,
            "expected_test": expected_test,
            "killed": killed,
            "killed_by_pin6_negative": (t.returncode != 0),
            "killed_by_record_negative": killed_rec_v,
            "matched_expected": matched_expected,
            "exit_code": t.returncode,
            "tail": err_line[:240],
        }
        if forged_report is not None:
            row["killed_by_forged_proof"] = killed_by_forged
            row["forged_proof_report"] = forged_report
        results.append(row)
        restore_all()
finally:
    restore_all()
    restore_harness_term()

m_rows = [r for r in results if r["id"].startswith("M")]
r_rows = [r for r in results if r["id"].startswith("R") and not r["id"].startswith("REF_")]
l_rows = [r for r in results if r["id"].startswith("L")]
fg_rows = [r for r in results if r["id"].startswith("FG")]
b3p_rows = [r for r in results if r["id"].startswith("B3P")]
b3v_rows = [r for r in results if r["id"].startswith("B3V")]
ref_m_rows = [r for r in results if "REF_M" in r["id"]]
forged_rows = [r for r in results if "killed_by_forged_proof" in r]
x_rows = [r for r in results if r["id"].startswith("X")]
x_killed = sum(1 for r in x_rows if r["killed"])
ref_killed = sum(1 for r in m_rows[:15] if r["killed"])
m_killed = sum(1 for r in m_rows if r["killed"])
r_killed = sum(1 for r in r_rows if r["killed"])
l_killed = sum(1 for r in l_rows if r["killed"])
fg_killed = sum(1 for r in fg_rows if r["killed"])
b3p_killed = sum(1 for r in b3p_rows if r["killed"])
b3v_killed = sum(1 for r in b3v_rows if r["killed"])
ref_m_killed = sum(1 for r in ref_m_rows if r["killed"])
forged_killed = sum(1 for r in forged_rows if r["killed_by_forged_proof"])
r_pin6_killed = sum(1 for r in r_rows if r["killed_by_pin6_negative"])
r_rec_killed = sum(1 for r in r_rows if r.get("killed_by_record_negative"))
tot_killed = sum(1 for r in results if r["killed"])
OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
OUT_JSON.write_text(json.dumps({
    "part": PART,
    "baseline_negative_passed": True,
    "baseline_record_passed": run_rec,
    "referee_15_killed": ref_killed,
    "referee_15_total": 15,
    "m_killed": m_killed,
    "m_total": len(m_rows),
    "r_killed": r_killed,
    "r_total": len(r_rows),
    "l_killed": l_killed,
    "l_total": len(l_rows),
    "fg_killed": fg_killed,
    "fg_total": len(fg_rows),
    "b3p_killed": b3p_killed,
    "b3p_total": len(b3p_rows),
    "b3v_killed": b3v_killed,
    "b3v_total": len(b3v_rows),
    "ref_m_killed": ref_m_killed,
    "ref_m_total": len(ref_m_rows),
    "x_killed": x_killed,
    "x_total": len(x_rows),
    "forged_proofs_killed": forged_killed,
    "forged_proofs_total": len(forged_rows),
    "r_killed_by_pin6_negative": r_pin6_killed,
    "r_killed_by_record_negative": r_rec_killed,
    "total_killed": tot_killed,
    "total_mutants": len(results),
    "mutants": results,
}, indent=2) + "\n")
print(f"M01..M19: {m_killed}/{len(m_rows)} killed | R01..R15: {r_killed}/{len(r_rows)} killed (pin6_negative={r_pin6_killed}, record_negative={r_rec_killed}) | L01..L03: {l_killed}/{len(l_rows)} killed | FG: {fg_killed}/{len(fg_rows)} killed | B3P: {b3p_killed}/{len(b3p_rows)} killed | B3V: {b3v_killed}/{len(b3v_rows)} killed | REF_M01..M11: {ref_m_killed}/{len(ref_m_rows)} killed | X01..X09: {x_killed}/{len(x_rows)} killed | FORGED: {forged_killed}/{len(forged_rows)} | TOTAL: {tot_killed}/{len(results)} killed")
