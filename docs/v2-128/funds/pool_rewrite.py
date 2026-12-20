#!/usr/bin/env python3
"""Proposed V2-PIN-2 extraction rewrite for `programs/aspis-pool/src/pair_forest_w24.rs`.

Applies minimal, semantics-preserving rewrites to `pair_forest_w24.rs` so strict Aeneas
(`-abort-on-error`) translates the full V2 Pool entrypoint (`crate::processor::process_instruction`,
including `AS8I`, `AS8C`, `AS8D`, `ASQ8`, and `ASQ2`) with zero errors and zero `sorry`, while
aligning `ASQ2` with the existing V1 Pool opaque write and CPI-read boundaries (`account_write.rs`):

1. Specialise `terminal_result_binding_hash_24(sol_hash, ...)` to `binding_24(...)` (removing
   the higher-ranked lifetime constraint, matching `docs/v2-128/extract/rewrite.py` on
   `r1_pool_adapter_w24.rs:538`).
2. Route the three account writes in `verify_return_and_write_state_w24` (lane state, circular
   root-history page, nullifier marker) through `crate::account_write::write_account_data_v1`,
   matching V1 `pair_forest.rs:2935-3036`.
3. Route post-CPI marker creation/recheck in `prepare_marker_account_24` through
   `crate::account_write::invoke_signed_copy_v1` and `classify_marker_copy_24`, matching V1
   `processor.rs:1213-1246` and `nullifier.rs:331-354` so post-CPI owner, lamports, and data
   are returned by value across the opaque CPI read boundary.
4. Route the verifier CPI return-data exchange in `process_pair_forest_terminal_w24` through
   `crate::account_write::invoke_for_return_data_v1`, matching V1 `pair_forest.rs`.
5. Isolate `is_withdrawal_24(&req.payment)` to avoid borrow-context merge on `Box<...>`.

Does NOT modify any V2-PIN-1 file; operates only on a scratch copy during pool extraction.
"""
from pathlib import Path
import sys


def patch_pair_forest_w24(root: Path) -> None:
    p = root / "programs/aspis-pool/src/pair_forest_w24.rs"
    src = p.read_text()

    # 1. Import existing V1 opaque write / CPI-read boundaries from crate::account_write
    old_imp = "use crate::account_write::transfer_lamports_v1;"
    new_imp = (
        "use crate::account_write::{\n"
        "    invoke_for_return_data_v1, invoke_signed_copy_v1, transfer_lamports_v1,\n"
        "    write_account_data_v1, AccountCopyV1,\n"
        "};"
    )
    assert old_imp in src, "missing transfer_lamports_v1 import"
    src = src.replace(old_imp, new_imp, 1)

    # 2. Replace sol_hash with binding_24 + is_withdrawal_24
    old_hash = """#[inline(always)]
fn sol_hash(slices: &[&[u8]]) -> [u8; 32] {
    hashv(slices).to_bytes()
}"""
    new_hash = """#[inline(always)]
fn binding_24(
    profile: &[u8; 32],
    release: &[u8; 32],
    pool: &[u8; 32],
    domain: &[u8; 32],
    output_lane: u8,
    checkpoint_sequence: u64,
    live_sequence: u64,
    payment_bytes: &[u8],
) -> [u8; 32] {
    hashv(&[
        b"ASPIS:V2:F5W24:ASR24-BINDING",
        profile,
        release,
        pool,
        domain,
        &[output_lane],
        &checkpoint_sequence.to_le_bytes(),
        &live_sequence.to_le_bytes(),
        payment_bytes,
    ])
    .to_bytes()
}

#[inline(always)]
fn is_withdrawal_24(payment: &PaymentPublic24) -> bool {
    match *payment {
        PaymentPublic24::Withdrawal(_) => true,
        PaymentPublic24::PrivateTransfer(_) => false,
    }
}"""
    assert old_hash in src, "missing sol_hash"
    src = src.replace(old_hash, new_hash, 1)

    # Remove unused terminal_result_binding_hash_24 import and get_return_data/set_return_data if unused
    src = src.replace(
        "    pair_forest_output_lane_24, root_history_location_24, terminal_result_binding_hash_24,\n",
        "    pair_forest_output_lane_24, root_history_location_24,\n",
        1,
    )
    src = src.replace(
        "    program::{get_return_data, invoke, invoke_signed, set_return_data},\n",
        "    program::{invoke, invoke_signed, set_return_data},\n",
        1,
    )

    # 3. Align prepare_marker_account_24 with V1 invoke_signed_copy_v1 + post-CPI AccountCopyV1 recheck
    old_prep = """/// Release reference: `processor.rs:627-657, 1202-1247`.
#[inline(never)]
fn prepare_marker_account_24<'info>(
    program_id: &Pubkey,
    master_key: &Pubkey,
    nf_bytes: &[u8; POSEIDON24_DIGEST_BYTES],
    marker_bump: u8,
    payer: &AccountInfo<'info>,
    marker: &AccountInfo<'info>,
    system_program_acct: &AccountInfo<'info>,
    rent: &Rent,
) -> ProgramResult {
    if !stored_bump_address_matches(
        &[
            NULLIFIER_MARKER_24_SEED,
            master_key.as_ref(),
            &nf_bytes[..32],
            &nf_bytes[32..40],
            &[marker_bump],
        ],
        program_id,
        marker.key,
    ) || marker.key == master_key
    {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAddress.into());
    }
    let prep = classify_marker_24(program_id, marker)?;
    if prep == MarkerPrep24::CreateOrAllocateSystemOwned {
        let required_lamports = rent.minimum_balance(NULLIFIER_MARKER_24_BYTES).max(1);
        let account_lamports = marker.lamports();
        let infos = [
            payer.clone(),
            marker.clone(),
            system_program_acct.clone(),
        ];
        let bump = [marker_bump];
        let seeds: &[&[u8]] = &[
            NULLIFIER_MARKER_24_SEED,
            master_key.as_ref(),
            &nf_bytes[..32],
            &nf_bytes[32..40],
            &bump,
        ];
        if account_lamports == 0 {
            invoke_signed(
                &system_instruction::create_account(
                    payer.key,
                    marker.key,
                    required_lamports,
                    NULLIFIER_MARKER_24_BYTES as u64,
                    program_id,
                ),
                &infos,
                &[seeds],
            )?;
        } else {
            // Prefunded fresh PDA: top up any rent deficit, allocate, and assign (`processor.rs:639-657`).
            let deficit = required_lamports.saturating_sub(account_lamports);
            if deficit != 0 {
                invoke(
                    &system_instruction::transfer(payer.key, marker.key, deficit),
                    &infos,
                )?;
            }
            invoke_signed(
                &system_instruction::allocate(marker.key, NULLIFIER_MARKER_24_BYTES as u64),
                &infos,
                &[seeds],
            )?;
            invoke_signed(
                &system_instruction::assign(marker.key, program_id),
                &infos,
                &[seeds],
            )?;
        }
    }
    // Recheck post-creation / pre-existing marker (`processor.rs:1226-1246`).
    if classify_marker_24(program_id, marker)? != MarkerPrep24::PopulateProgramOwnedZeroed
        || !rent.is_exempt(marker.lamports(), NULLIFIER_MARKER_24_BYTES)
    {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
    }
    Ok(())
}"""

    new_prep = """/// Post-CPI marker classification on the value copy returned by `invoke_signed_copy_v1`
/// (matching V1 `nullifier.rs:331-354`).
fn classify_marker_copy_24(
    program_id: &Pubkey,
    marker_acct: &AccountInfo<'_>,
    marker_copy: &AccountCopyV1,
) -> Result<MarkerPrep24, ProgramError> {
    if marker_acct.executable || marker_acct.is_signer || !marker_acct.is_writable {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
    }
    if marker_copy.copied_owner == *program_id {
        let data = &marker_copy.copied_data;
        if data.len() != NULLIFIER_MARKER_24_BYTES {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
        }
        if page_bytes_are_zero(data) {
            Ok(MarkerPrep24::PopulateProgramOwnedZeroed)
        } else {
            let mut nf = [0u8; POSEIDON24_DIGEST_BYTES];
            nf.copy_from_slice(&data[8..48]);
            if &data[0..8] == NULLIFIER_MARKER_24_MAGIC
                && decode_digest24_canonical(&nf).is_ok()
            {
                Err(PoolV1ProgramError::NullifierAlreadyConsumed.into())
            } else {
                Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into())
            }
        }
    } else if marker_copy.copied_owner == system_program::id() && marker_copy.copied_data.is_empty() {
        Ok(MarkerPrep24::CreateOrAllocateSystemOwned)
    } else {
        Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into())
    }
}

/// Release reference: `processor.rs:627-657, 1202-1247`.
#[inline(never)]
fn prepare_marker_account_24<'info>(
    program_id: &Pubkey,
    master_key: &Pubkey,
    nf_bytes: &[u8; POSEIDON24_DIGEST_BYTES],
    marker_bump: u8,
    payer: &AccountInfo<'info>,
    marker: &AccountInfo<'info>,
    system_program_acct: &AccountInfo<'info>,
    rent: &Rent,
) -> ProgramResult {
    if !stored_bump_address_matches(
        &[
            NULLIFIER_MARKER_24_SEED,
            master_key.as_ref(),
            &nf_bytes[..32],
            &nf_bytes[32..40],
            &[marker_bump],
        ],
        program_id,
        marker.key,
    ) || marker.key == master_key
    {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAddress.into());
    }
    let prep = classify_marker_24(program_id, marker)?;
    if prep == MarkerPrep24::CreateOrAllocateSystemOwned {
        let required_lamports = rent.minimum_balance(NULLIFIER_MARKER_24_BYTES).max(1);
        let account_lamports = marker.lamports();
        let infos = [
            payer.clone(),
            marker.clone(),
            system_program_acct.clone(),
        ];
        let bump = [marker_bump];
        let seeds: &[&[u8]] = &[
            NULLIFIER_MARKER_24_SEED,
            master_key.as_ref(),
            &nf_bytes[..32],
            &nf_bytes[32..40],
            &bump,
        ];
        let marker_copy = if account_lamports == 0 {
            invoke_signed_copy_v1(
                &system_instruction::create_account(
                    payer.key,
                    marker.key,
                    required_lamports,
                    NULLIFIER_MARKER_24_BYTES as u64,
                    program_id,
                ),
                &infos,
                &[seeds],
                1,
            )?
        } else {
            // Prefunded fresh PDA: top up any rent deficit, allocate, and assign (`processor.rs:639-657`).
            let deficit = required_lamports.saturating_sub(account_lamports);
            if deficit != 0 {
                invoke(
                    &system_instruction::transfer(payer.key, marker.key, deficit),
                    &infos,
                )?;
            }
            invoke_signed(
                &system_instruction::allocate(marker.key, NULLIFIER_MARKER_24_BYTES as u64),
                &infos,
                &[seeds],
            )?;
            invoke_signed_copy_v1(
                &system_instruction::assign(marker.key, program_id),
                &infos,
                &[seeds],
                1,
            )?
        };
        if classify_marker_copy_24(program_id, marker, &marker_copy)?
            != MarkerPrep24::PopulateProgramOwnedZeroed
            || !rent.is_exempt(marker_copy.copied_lamports, NULLIFIER_MARKER_24_BYTES)
        {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
        }
        return Ok(());
    }
    // Recheck pre-existing marker (`processor.rs:1237-1246`).
    if classify_marker_24(program_id, marker)? != MarkerPrep24::PopulateProgramOwnedZeroed
        || !rent.is_exempt(marker.lamports(), NULLIFIER_MARKER_24_BYTES)
    {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
    }
    Ok(())
}"""
    assert old_prep in src, "missing prepare_marker_account_24 block"
    src = src.replace(old_prep, new_prep, 1)

    # 4. Replace terminal_result_binding_hash_24 call with binding_24
    old_bind = """    let expected_binding = terminal_result_binding_hash_24(
        sol_hash,
        &req.verifier_profile,
        &req.verifier_release,
        &req.pool,
        &req.payment.deployment_domain(),
        req.output_lane,
        req.checkpoint_sequence,
        live_seq,
        &pay_bytes,
    );"""
    new_bind = """    let expected_binding = binding_24(
        &req.verifier_profile,
        &req.verifier_release,
        &req.pool,
        &req.payment.deployment_domain(),
        req.output_lane,
        req.checkpoint_sequence,
        live_seq,
        &pay_bytes,
    );"""
    assert old_bind in src, "missing terminal_result_binding_hash_24 call"
    src = src.replace(old_bind, new_bind, 1)

    # 5. Route the three account writes through crate::account_write::write_account_data_v1
    old_writes = """    // 1. Write updated lane account
    let lane_acct = &accounts[2];
    {
        let mut ldata = lane_acct.try_borrow_mut_data()?;
        if ldata.len() != LANE_ACCOUNT_24_BYTES {
            return Err(PoolV1ProgramError::InvalidAccountType.into());
        }
        ldata.copy_from_slice(&lane_after.encode());
    }

    // 2. Write circular root-history page (Genesis / SamePage append / Rollover)
    let next_root_bytes = encode_digest24_canonical(&result.afterstate.next_root);
    match page_mode {
        SpendPageMode24::Genesis => {
            let mut pdata = accounts[3].try_borrow_mut_data()?;
            if pdata.len() != ROOT_PAGE_24_ACCOUNT_BYTES {
                return Err(PoolV1ProgramError::InvalidAccountType.into());
            }
            write_root_page_header_24(&mut pdata, lane_acct.key, 0, 0, 2);
            let old_root_bytes = encode_digest24_canonical(&lane.tree.root);
            pdata[PAGE_ROOTS_OFFSET..PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&old_root_bytes);
            pdata[PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES
                ..PAGE_ROOTS_OFFSET + 2 * POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&next_root_bytes);
        }
        SpendPageMode24::SamePage(header) => {
            let mut pdata = accounts[3].try_borrow_mut_data()?;
            if pdata.len() != ROOT_PAGE_24_ACCOUNT_BYTES
                || usize::from(header.filled) >= ROOT_PAGE_24_CAPACITY
            {
                return Err(PoolV1ProgramError::InvalidAccountType.into());
            }
            let start = PAGE_ROOTS_OFFSET + usize::from(header.filled) * POSEIDON24_DIGEST_BYTES;
            pdata[start..start + POSEIDON24_DIGEST_BYTES].copy_from_slice(&next_root_bytes);
            pdata[PAGE_FILLED_OFFSET..58].copy_from_slice(&(header.filled + 1).to_le_bytes());
        }
        SpendPageMode24::Rollover {
            next_index,
            page_number,
        } => {
            let mut pdata = accounts[next_index].try_borrow_mut_data()?;
            if pdata.len() != ROOT_PAGE_24_ACCOUNT_BYTES {
                return Err(PoolV1ProgramError::InvalidFreshAccount.into());
            }
            write_root_page_header_24(
                &mut pdata,
                lane_acct.key,
                page_number,
                result.afterstate.next_pair_index,
                1,
            );
            pdata[PAGE_ROOTS_OFFSET..PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&next_root_bytes);
        }
    }

    // 3. Write nullifier marker image
    {
        let mut mdata = accounts[marker_index].try_borrow_mut_data()?;
        if mdata.len() != NULLIFIER_MARKER_24_BYTES {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
        }
        mdata[0..8].copy_from_slice(NULLIFIER_MARKER_24_MAGIC);
        mdata[8..48].copy_from_slice(nf_bytes);
    }"""

    new_writes = """    // 1. Write updated lane account through the opaque Pool write boundary
    let lane_acct = &accounts[2];
    if lane_acct.data_len() != LANE_ACCOUNT_24_BYTES {
        return Err(PoolV1ProgramError::InvalidAccountType.into());
    }
    let lane_bytes = lane_after.encode();
    write_account_data_v1(lane_acct, 0, LANE_ACCOUNT_24_BYTES, &lane_bytes)?;

    // 2. Write circular root-history page (Genesis / SamePage append / Rollover)
    let next_root_bytes = encode_digest24_canonical(&result.afterstate.next_root);
    match page_mode {
        SpendPageMode24::Genesis => {
            let page_acct = &accounts[3];
            if page_acct.data_len() != ROOT_PAGE_24_ACCOUNT_BYTES {
                return Err(PoolV1ProgramError::InvalidAccountType.into());
            }
            let mut prefix = [0u8; PAGE_ROOTS_OFFSET + 2 * POSEIDON24_DIGEST_BYTES];
            write_root_page_header_24(&mut prefix, lane_acct.key, 0, 0, 2);
            let old_root_bytes = encode_digest24_canonical(&lane.tree.root);
            prefix[PAGE_ROOTS_OFFSET..PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&old_root_bytes);
            prefix[PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES
                ..PAGE_ROOTS_OFFSET + 2 * POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&next_root_bytes);
            write_account_data_v1(
                page_acct,
                0,
                PAGE_ROOTS_OFFSET + 2 * POSEIDON24_DIGEST_BYTES,
                &prefix,
            )?;
        }
        SpendPageMode24::SamePage(header) => {
            let page_acct = &accounts[3];
            if page_acct.data_len() != ROOT_PAGE_24_ACCOUNT_BYTES
                || usize::from(header.filled) >= ROOT_PAGE_24_CAPACITY
            {
                return Err(PoolV1ProgramError::InvalidAccountType.into());
            }
            let start = PAGE_ROOTS_OFFSET + usize::from(header.filled) * POSEIDON24_DIGEST_BYTES;
            write_account_data_v1(
                page_acct,
                start,
                start + POSEIDON24_DIGEST_BYTES,
                &next_root_bytes,
            )?;
            let filled_bytes = (header.filled + 1).to_le_bytes();
            write_account_data_v1(page_acct, PAGE_FILLED_OFFSET, 58, &filled_bytes)?;
        }
        SpendPageMode24::Rollover {
            next_index,
            page_number,
        } => {
            let page_acct = &accounts[next_index];
            if page_acct.data_len() != ROOT_PAGE_24_ACCOUNT_BYTES {
                return Err(PoolV1ProgramError::InvalidFreshAccount.into());
            }
            let mut prefix = [0u8; PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES];
            write_root_page_header_24(
                &mut prefix,
                lane_acct.key,
                page_number,
                result.afterstate.next_pair_index,
                1,
            );
            prefix[PAGE_ROOTS_OFFSET..PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&next_root_bytes);
            write_account_data_v1(
                page_acct,
                0,
                PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES,
                &prefix,
            )?;
        }
    }

    // 3. Write nullifier marker image
    {
        let marker_acct = &accounts[marker_index];
        if marker_acct.data_len() != NULLIFIER_MARKER_24_BYTES {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
        }
        let mut mimg = [0u8; NULLIFIER_MARKER_24_BYTES];
        mimg[0..8].copy_from_slice(NULLIFIER_MARKER_24_MAGIC);
        mimg[8..48].copy_from_slice(nf_bytes);
        write_account_data_v1(marker_acct, 0, NULLIFIER_MARKER_24_BYTES, &mimg)?;
    }"""
    assert old_writes in src, "missing write_state block"
    src = src.replace(old_writes, new_writes, 1)

    # 6. Route verifier CPI return-data exchange through invoke_for_return_data_v1
    old_cpi = """    invoke(
        &cpi_ix,
        &[
            proof_acct.clone(),
            master_acct.clone(),
            ckpt_acct.clone(),
            lane_acct.clone(),
            registry_acct.clone(),
            entry_acct.clone(),
            vcheck_acct.clone(),
            verifier_acct.clone(),
        ],
    )?;

    let (ret_prog, ret_bytes) =
        get_return_data().ok_or(PoolV1ProgramError::InvalidVerifierReturnData)?;"""
    new_cpi = """    let (ret_prog, ret_bytes) = invoke_for_return_data_v1(
        &cpi_ix,
        &[
            proof_acct.clone(),
            master_acct.clone(),
            ckpt_acct.clone(),
            lane_acct.clone(),
            registry_acct.clone(),
            entry_acct.clone(),
            vcheck_acct.clone(),
            verifier_acct.clone(),
        ],
    )?
    .ok_or(PoolV1ProgramError::InvalidVerifierReturnData)?;"""
    assert old_cpi in src, "missing verifier CPI block"
    src = src.replace(old_cpi, new_cpi, 1)

    # 7. Avoid Box field borrow-merge in plan_custody_transfers_w24 and process_pair_forest_terminal_w24
    old_wd = "let withdrawal = matches!(req.payment, PaymentPublic24::Withdrawal(_));"
    new_wd = "let withdrawal = is_withdrawal_24(&req.payment);"
    assert src.count(old_wd) >= 1, "missing withdrawal match"
    src = src.replace(old_wd, new_wd)

    # 8. Replace `?` on `try_borrow_data()` with explicit `match` (Aeneas `Try::branch` leaves
    # a shared-borrow projection on `'info`; matches V1 `nullifier.rs:239` and `extract/rewrite.py`).
    import re
    src = re.sub(
        r"let (\w+) = ([^\n;]+?\.try_borrow_data\(\))\?;",
        r"let \1 = match \2 { Ok(v) => v, Err(e) => return Err(e) };",
        src,
    )
    assert "try_borrow_data()?" not in src, "remaining try_borrow_data()?"
    assert "try_borrow_mut_data()" not in src, "remaining try_borrow_mut_data()"

    # 9. Dereference `Copy` `Pubkey` fields (`*acct.owner`, `*acct.key`) before `==`/`!=`
    # comparisons so MIR does not retain a temporary `VLoan` on `AccountInfo` across a
    # subsequent method/helper call (`InterpProjectors.ml:84`, matching V1 `pair_forest.rs:436`).
    for old_cmp, new_cmp in (
        (
            "if account.owner != program_id || account.data_len() != ROOT_PAGE_24_ACCOUNT_BYTES {",
            "if *account.owner != *program_id || account.data_len() != ROOT_PAGE_24_ACCOUNT_BYTES {",
        ),
        (
            "    if !stored_bump_address_matches(\n"
            "        &[\n"
            "            NULLIFIER_MARKER_24_SEED,\n"
            "            master_key.as_ref(),\n"
            "            &nf_bytes[..32],\n"
            "            &nf_bytes[32..40],\n"
            "            &[marker_bump],\n"
            "        ],\n"
            "        program_id,\n"
            "        marker.key,\n"
            "    ) || marker.key == master_key",
            "    let marker_key = *marker.key;\n"
            "    if !stored_bump_address_matches(\n"
            "        &[\n"
            "            NULLIFIER_MARKER_24_SEED,\n"
            "            master_key.as_ref(),\n"
            "            &nf_bytes[..32],\n"
            "            &nf_bytes[32..40],\n"
            "            &[marker_bump],\n"
            "        ],\n"
            "        program_id,\n"
            "        &marker_key,\n"
            "    ) || marker_key == *master_key",
        ),
        (
            "if vcheck_acct.owner != verifier_acct.key",
            "if *vcheck_acct.owner != *verifier_acct.key",
        ),
    ):
        assert old_cmp in src, f"missing cmp: {old_cmp[:40]}"
        src = src.replace(old_cmp, new_cmp, 1)

    # 10. Extract identity cross-checks from `decode_and_validate_inputs_w24` so Aeneas's
    # Lean pretty-printer does not exceed column 80 and flatten `do`-block indentation, and
    # unwrap `exact_withdrawal_transfer_account_infos_v1` with `match` (backward borrow handle).
    old_id = """    // Identity cross-checks (`pair_forest.rs:2051-2075`)
    let pool = req.payment.pool();
    let deployment = req.payment.deployment_domain();
    let anchor_sequence = req.payment.anchor_sequence();
    let anchor_root = req.payment.anchor_root();
    let asset_id = req.payment.asset_id();
    let bad_withdrawal_dest = match req.payment {
        PaymentPublic24::Withdrawal(p) => p.destination_token_account == [0u8; 32],
        PaymentPublic24::PrivateTransfer(_) => false,
    };
    if pool != master_acct.key.to_bytes()
        || master.identity.pool != pool
        || deployment != master.identity.deployment_domain
        || asset_id != master.identity.asset_id
        || ckpt_acct.key.to_bytes() == [0u8; 32]
        || ckpt.master != pool
        || ckpt.deployment_domain != deployment
        || ckpt.sequence != anchor_sequence
        || ckpt.sequence != req.checkpoint_sequence
        || ckpt.global_root != anchor_root
        || lane.master != pool
        || lane.lane_id != expected_lane_id
        || master.initialized_lane_mask & (1u8 << u32::from(expected_lane_id)) == 0
        || bad_withdrawal_dest
    {
        return Err(PoolV1ProgramError::VerifierDispatchIdentityMismatch.into());
    }
    Ok((master, lane))
}"""
    new_id = """    check_inputs_identity_w24(
        master_acct.key,
        ckpt_acct.key,
        &master,
        &ckpt,
        &lane,
        req,
        expected_lane_id,
    )?;
    Ok((master, lane))
}

#[inline(never)]
fn check_inputs_identity_w24(
    master_key: &Pubkey,
    ckpt_key: &Pubkey,
    master: &PoolV1PairForestMasterV1,
    ckpt: &PairForestCheckpoint24,
    lane: &PairForestLaneState24,
    req: &PairForestTerminalRequest24,
    expected_lane_id: u8,
) -> ProgramResult {
    let pool = req.payment.pool();
    let deployment = req.payment.deployment_domain();
    let anchor_sequence = req.payment.anchor_sequence();
    let anchor_root = req.payment.anchor_root();
    let asset_id = req.payment.asset_id();
    let bad_withdrawal_dest = match req.payment {
        PaymentPublic24::Withdrawal(p) => p.destination_token_account == [0u8; 32],
        PaymentPublic24::PrivateTransfer(_) => false,
    };
    if pool != master_key.to_bytes()
        || master.identity.pool != pool
        || deployment != master.identity.deployment_domain
        || asset_id != master.identity.asset_id
        || ckpt_key.to_bytes() == [0u8; 32]
        || ckpt.master != pool
        || ckpt.deployment_domain != deployment
        || ckpt.sequence != anchor_sequence
        || ckpt.sequence != req.checkpoint_sequence
        || ckpt.global_root != anchor_root
        || lane.master != pool
        || lane.lane_id != expected_lane_id
        || master.initialized_lane_mask & (1u8 << u32::from(expected_lane_id)) == 0
        || bad_withdrawal_dest
    {
        return Err(PoolV1ProgramError::VerifierDispatchIdentityMismatch.into());
    }
    Ok(())
}"""
    assert old_id in src, "missing identity cross-check block"
    src = src.replace(old_id, new_id, 1)

    old_spl = "let infos = exact_withdrawal_transfer_account_infos_v1(token_accounts)?;"
    new_spl = (
        "let infos = match exact_withdrawal_transfer_account_infos_v1(token_accounts) {\n"
        "        Ok(v) => v,\n"
        "        Err(e) => return Err(e),\n"
        "    };"
    )
    assert old_spl in src, "missing settle_spl_plan_w24 infos"
    src = src.replace(old_spl, new_spl, 1)

    p.write_text(src)
    print(f"Patched {p}")


if __name__ == "__main__":
    patch_pair_forest_w24(Path(sys.argv[1]))
