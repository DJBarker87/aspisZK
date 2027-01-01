#!/usr/bin/env python3
"""POOLCAP source overlay: on-chain deposit limits and deposit pause for the width-24 Pool.

Applies to a V2-PIN-9 tree (and stacks unchanged on V2-PIN-10, whose overlay touches only the
Poseidon2 helpers of `pair_forest_w24.rs`). Edits, each anchored on exact PIN-9 text:

* `programs/aspis-pool/src/deposit_limits.rs` (new, copied from this directory): the `ASDL` limits
  account, the `AS2L` set-limits handler (upgrade-authority gated), the deposit limit predicate and
  a client pre-check;
* `programs/aspis-pool/src/lib.rs`: declares the module (pair-forest builds only);
* `programs/aspis-pool/src/pair_forest_w24.rs`: `process_pair_forest_deposit_w24` takes the limits
  account as the LAST account, runs the PIN-9 deposit body on the accounts before it and checks the
  limits between the transfer plan and the first call; no other function of the file changes;
* `programs/aspis-pool/src/processor.rs`: one dispatch branch for `AS2L` (after every existing
  branch) and the transaction-level gate skipped for `AS2L` only.

usage: overlay_poolcap.py TREE [--check]
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
POOL = Path("programs/aspis-pool/src")

LIB_OLD = "pub mod deposit_transport;\n"
LIB_NEW = (
    "pub mod deposit_transport;\n"
    "#[cfg(feature = \"pair-forest-account-evidence\")]\n"
    "pub mod deposit_limits;\n"
)

DEP_OLD_HEAD = """/// Top-level `AS2D` handler (`pair_forest.rs:1208-1278`).
#[inline(never)]
pub(crate) fn process_pair_forest_deposit_w24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    instruction_data: &[u8],
    rent: &Rent,
    runtime: &mut R,
) -> ProgramResult {
    let inputs = match load_deposit_inputs_24(program_id, accounts, instruction_data) {"""

DEP_NEW_HEAD = """/// POOLCAP: the deposit limits that apply to this transfer plan (`deposit_limits.rs`). The amount is
/// the plan's base-unit amount; the pool total is the vault's spendable balance after the deposit
/// (the token amount for SPL, lamports above the zero-data rent minimum for native SOL).
#[inline(never)]
fn enforce_deposit_limits_24(
    program_id: &Pubkey,
    master_key: &Pubkey,
    limits_acct: &AccountInfo<'_>,
    transfer_plan: &DepositTransferPlan24,
    rent: &Rent,
) -> ProgramResult {
    let (paused, max_deposit, max_total) =
        match crate::deposit_limits::read_deposit_limits_v1(program_id, master_key, limits_acct) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let (amount, total_after) = match transfer_plan {
        DepositTransferPlan24::Spl(plan) => (plan.amount, plan.vault_after),
        DepositTransferPlan24::Native(plan) => (
            plan.amount,
            plan.vault_after.saturating_sub(rent.minimum_balance(0)),
        ),
    };
    crate::deposit_limits::deposit_within_limits_v1(paused, max_deposit, max_total, amount, total_after)
}

/// Top-level `AS2D` handler (POOLCAP). The deposit-limits PDA is the LAST account; the accounts
/// before it are exactly the PIN-9 `AS2D` list. A list without it fails the PIN-9 exact account
/// count, and any other last account fails `read_deposit_limits_v1`.
#[inline(never)]
pub(crate) fn process_pair_forest_deposit_w24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    instruction_data: &[u8],
    rent: &Rent,
    runtime: &mut R,
) -> ProgramResult {
    let count = accounts.len();
    if count == 0 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let core_accounts = &accounts[0..count - 1];
    let limits_acct = &accounts[count - 1];
    process_pair_forest_deposit_limited_w24(
        program_id,
        core_accounts,
        limits_acct,
        instruction_data,
        rent,
        runtime,
    )
}

/// The PIN-9 `AS2D` body (`pair_forest.rs:1208-1278`) with the POOLCAP limit check after the transfer plan.
#[inline(never)]
fn process_pair_forest_deposit_limited_w24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    limits_acct: &AccountInfo<'info>,
    instruction_data: &[u8],
    rent: &Rent,
    runtime: &mut R,
) -> ProgramResult {
    let inputs = match load_deposit_inputs_24(program_id, accounts, instruction_data) {"""

DEP_OLD_PLAN = """    let transfer_plan = match plan_deposit_transfer_24(
        program_id,
        accounts,
        &inputs,
        token_start,
        expected_accounts,
        is_native,
        rent,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (writable_page_idx, created_page_data_len, updated_native_source_lamports) =
        match prepare_deposit_writable_page_24("""

DEP_NEW_PLAN = """    let transfer_plan = match plan_deposit_transfer_24(
        program_id,
        accounts,
        &inputs,
        token_start,
        expected_accounts,
        is_native,
        rent,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    match enforce_deposit_limits_24(program_id, accounts[0].key, limits_acct, &transfer_plan, rent) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    let (writable_page_idx, created_page_data_len, updated_native_source_lamports) =
        match prepare_deposit_writable_page_24("""

GATE_OLD = """    program::set_return_data(&[]);
    // The finalized wallet/indexer authenticates transaction-level Pool
    // instructions.  Rejecting CPI here prevents an inner invocation from
    // advancing the append-only tree without a corresponding top-level scan
    // record.  Host unit tests exercise the pure predicate below; LiteSVM and
    // validator release gates exercise the production syscall.
    require_transaction_level_invocation_v1(runtime_stack_height_v1())?;
"""

GATE_NEW = """    program::set_return_data(&[]);
    // The finalized wallet/indexer authenticates transaction-level Pool
    // instructions.  Rejecting CPI here prevents an inner invocation from
    // advancing the append-only tree without a corresponding top-level scan
    // record.  Host unit tests exercise the pure predicate below; LiteSVM and
    // validator release gates exercise the production syscall.
    // POOLCAP: `AS2L` (set deposit limits) touches no tree, vault or marker and is let through, so
    // that a multisig upgrade authority can sign it through a CPI. Every other instruction is gated
    // exactly as in PIN-9.
    if !is_set_deposit_limits_gate_v1(instruction_data) {
        require_transaction_level_invocation_v1(runtime_stack_height_v1())?;
    }
"""

GATE_FN_OLD = """#[inline(always)]
fn require_transaction_level_invocation_v1(stack_height: usize) -> ProgramResult {"""

GATE_FN_NEW = """/// POOLCAP: `AS2L` on pair-forest builds; false on every other build and for every other instruction.
#[inline(always)]
fn is_set_deposit_limits_gate_v1(instruction_data: &[u8]) -> bool {
    #[cfg(feature = "pair-forest-account-evidence")]
    {
        crate::deposit_limits::is_set_deposit_limits_instruction_v1(instruction_data)
    }
    #[cfg(not(feature = "pair-forest-account-evidence"))]
    {
        let _ = instruction_data;
        false
    }
}

#[inline(always)]
fn require_transaction_level_invocation_v1(stack_height: usize) -> ProgramResult {"""

DISPATCH_OLD = """        #[cfg(not(feature = "pair-afterstate-evidence"))]
        unreachable!()
    } else {
        Err(ProgramError::InvalidInstructionData)
    })
}"""

DISPATCH_NEW = """        #[cfg(not(feature = "pair-afterstate-evidence"))]
        unreachable!()
    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"AS2L"[..] {
        // POOLCAP: set deposit limits / pause (upgrade-authority gated, deposit-only effect).
        #[cfg(feature = "pair-forest-account-evidence")]
        {
            crate::deposit_limits::process_set_deposit_limits_w24(
                program_id,
                accounts,
                instruction_data,
                &mut runtime,
            )
        }
        #[cfg(not(feature = "pair-forest-account-evidence"))]
        unreachable!()
    } else {
        Err(ProgramError::InvalidInstructionData)
    })
}"""


def replace_once(text: str, old: str, new: str, what: str) -> str:
    n = text.count(old)
    if n != 1:
        raise SystemExit(f"{what}: anchor found {n} times")
    return text.replace(old, new)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("tree")
    ap.add_argument("--check", action="store_true", help="only verify that every anchor applies")
    a = ap.parse_args()
    root = Path(a.tree) / POOL
    edits = {
        "lib.rs": [(LIB_OLD, LIB_NEW, "lib mod")],
        "pair_forest_w24.rs": [
            (DEP_OLD_HEAD, DEP_NEW_HEAD, "deposit head"),
            (DEP_OLD_PLAN, DEP_NEW_PLAN, "deposit limit check"),
        ],
        "processor.rs": [
            (GATE_OLD, GATE_NEW, "entry gate"),
            (GATE_FN_OLD, GATE_FN_NEW, "gate predicate"),
            (DISPATCH_OLD, DISPATCH_NEW, "dispatch branch"),
        ],
    }
    out = {}
    for name, reps in edits.items():
        text = (root / name).read_text()
        for old, new, what in reps:
            text = replace_once(text, old, new, f"{name}: {what}")
        out[name] = text
    new_module = (HERE / "deposit_limits.rs").read_text()
    if (root / "deposit_limits.rs").exists():
        raise SystemExit("deposit_limits.rs already present: overlay applied twice?")
    if a.check:
        print("all POOLCAP anchors apply")
        return
    for name, text in out.items():
        (root / name).write_text(text)
    (root / "deposit_limits.rs").write_text(new_module)
    for name in sorted(list(out) + ["deposit_limits.rs"]):
        print(sha256((root / name).read_bytes()).hexdigest(), POOL / name)


if __name__ == "__main__":
    main()
