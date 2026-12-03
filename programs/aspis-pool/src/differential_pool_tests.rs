#![cfg(feature = "pair-forest-account-evidence")]
//! POOL-R3A reference policy (owner-approved 17 November 2026): the frozen checkpoint alone uses the frozen
//! Pool-owned-invariant lane reader instead of its strict reader. That existing reader is enabled unconditionally
//! in this test mirror. No other frozen operation, comparison, fixture mutation or assertion changes. The unmodified
//! strict reference fails at random case 9; that failure is retained in the lane evidence. The script
//! checkpoint-reference.py derives and checks these exact substitutions from dd3a383a63f, with mutation controls.
//! Differential tests of the Pool's round-2 rewritten stages against the FROZEN Pool source (3d700effcab).
//!
//! Stream C, branch streamc/pooltests-20261115, first written on 43f80fd9d67 (round 2f, final), rebased onto 80a44547ef4 (round 2g). Tests on listed inputs; nothing
//! here is a proof of equivalence.
//!
//! What is compared. For each handler or planner, the same constructed input (accounts as `AccountInfo` over
//! owned fixtures, instruction data, slot) is run once through the head function and once through the frozen
//! function, and the two runs are compared on: the returned value or error code; a panic (a panic is an outcome,
//! compared as such); the key, owner, lamports, complete data and the three flags of every account afterwards; and,
//! for handlers, every cross-program call made (program, account metas, account infos, data, signed or not, in
//! order). The CPI runtime is a model that applies the System and SPL Token instructions the Pool sends.
//!
//! Where the frozen text lives. The head splits some frozen functions into helpers and keeps the helpers private, so a
//! test module declared at the crate root cannot call them. Each test therefore calls the handler (or the
//! `pub(crate)` planner) that composes the helpers, and compares it with the whole frozen function. The frozen side is
//! `mod frozen` below: the text of `processor.rs`, `vault.rs`, `history.rs`, `nullifier.rs`, `deposit_transport.rs`,
//! `pair_forest_dispatch.rs` and `pair_forest.rs` at 3d700effcab, each cut before its first `#[cfg(test)]` item, with
//! `crate::<mirrored module>` paths rewritten to `super::<module>`, and the `entrypoint!` line of `processor.rs`
//! removed (a second entrypoint would clash). `gen.py` in the evidence record regenerates this section from the
//! commit and `--check` compares it; no other line of the frozen text is edited. Modules the frozen text imports that are
//! unchanged between the commits, and `error`, `registry` and the statement crates, are the head's. Items below
//! the mirror use only `pub(crate)` or `pub` items of the head.
//!
//! Head function and the frozen function it is compared with (frozen lines are at 3d700effcab, in the file named; head
//! lines are at 43f80fd9d67, in `programs/aspis-pool/src`; round 2g moved the pair_forest.rs head lines):
//!
//! | test | head | frozen (whole function) |
//! |---|---|---|
//! | `withdrawal` | vault.rs:437 `plan_legacy_withdrawal_transfer_from_identity_v1` (helpers `withdrawal_vault_authority_v1`, `withdrawal_vault_address_ok_v1`, `withdrawal_plan_from_checked_values_v1`, all private to vault.rs) | vault.rs:387-533 |
//! | `initialize` | pair_forest.rs:2901 `process_pair_forest_initialize_with_runtime_v1` (create stage, zeroed stage, `write_initialize_accounts_v1` at 3335) | pair_forest.rs:1994-2124 |
//! | `deposit` | pair_forest.rs:1159 `process_pair_forest_deposit_with_runtime_v1` (`write_deposit_accounts_v1` 1321, `deposit_page_write_v1` 1364, `write_root_page_v1` 1461) | pair_forest.rs:988-1196 |
//! | `checkpoint` | pair_forest.rs:3510 `process_pair_forest_checkpoint_with_runtime_v1` (`write_checkpoint_accounts_v1` 3609) | pair_forest.rs:2130-2188 |
//! | `settlement` | pair_forest.rs:2165 `process_pair_forest_terminal_with_verifier_v1` over `..._with_host_v1` 2284 (`write_terminal_accounts_v1` 2545, `terminal_page_write_v1` 2612, `plan_terminal_withdrawal_v1` 2649) | pair_forest.rs:1615-1821 |
//!
//! `write_deposit_accounts_v1`, `write_root_page_v1`, `deposit_page_write_v1`, `write_terminal_accounts_v1`,
//! `write_checkpoint_accounts_v1`, the initialize write stage and `plan_terminal_withdrawal_v1` have no frozen
//! function of their own: their frozen counterparts are the tails of the handlers above (deposit 1165-1195, settlement
//! 1780-1820, checkpoint 2183-2187, initialize 2112-2123: borrows first, then the copies), compared through the whole handler.
//!
//! Panics are caught and compared by label only ("panic"), with a quiet hook that is installed once and applies only
//! on threads inside `quiet`; all differential tests take `GATE` (poisoning ignored) because the Rent sysvar stub is
//! process-wide.

use std::{
    boxed::Box,
    cell::Cell,
    collections::BTreeMap,
    format,
    panic::{catch_unwind, AssertUnwindSafe},
    string::String,
    sync::{Mutex, MutexGuard, Once},
    thread_local,
    vec,
    vec::Vec,
};

use solana_program::{
    account_info::AccountInfo, entrypoint::ProgramResult, instruction::Instruction,
    program_error::ProgramError, pubkey::Pubkey, rent::Rent,
};
use solana_sdk_ids::{bpf_loader, native_loader, system_program};

use crate::{
    error::PoolV1ProgramError,
    processor::{
        x2f_test_support::{next, snapshot, Fixture, MockCpi, Snapshot},
        PoolCpiRuntimeV1,
    },
    vault::{
        LEGACY_SPL_TOKEN_ACCOUNT_BYTES, LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES,
        LEGACY_SPL_TOKEN_PROGRAM_ID,
    },
};

// ---------------------------------------------------------------------------------------------------------------
// Harness
// ---------------------------------------------------------------------------------------------------------------

static GATE: Mutex<()> = Mutex::new(());
static HOOK: Once = Once::new();
thread_local! { static QUIET: Cell<bool> = const { Cell::new(false) }; }

/// Serialise the differential tests and silence the panic message on this thread while a run is in flight.
fn gate() -> MutexGuard<'static, ()> {
    let guard = GATE.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    HOOK.call_once(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if !QUIET.with(Cell::get) {
                previous(info)
            }
        }));
    });
    guard
}

/// The outcome of `f`; a panic is an outcome of its own ("panic"), compared by label.
fn quiet<T>(f: impl FnOnce() -> T) -> Result<T, &'static str> {
    QUIET.with(|q| q.set(true));
    let out = catch_unwind(AssertUnwindSafe(f)).map_err(|_| "panic");
    QUIET.with(|q| q.set(false));
    out
}

fn pk(state: &mut u64) -> Pubkey {
    let mut bytes = [0u8; 32];
    for chunk in bytes.chunks_mut(8) {
        chunk.copy_from_slice(&next(state).to_le_bytes().map(|b| b)[..chunk.len()]);
    }
    Pubkey::new_from_array(bytes)
}

fn rent_for(bytes: usize) -> u64 {
    Rent::default().minimum_balance(bytes).max(1)
}

fn infos_of(fixtures: &mut [Fixture]) -> Vec<AccountInfo<'_>> {
    fixtures.iter_mut().map(Fixture::info).collect()
}

fn code(error: PoolV1ProgramError) -> String {
    format!("{:?}", ProgramError::from(error))
}

/// Tally of distinct outcomes, so a test can assert that a rejection path was actually exercised.
#[derive(Default)]
struct Tally(BTreeMap<String, usize>);

impl Tally {
    fn add(&mut self, label: String) {
        *self.0.entry(label).or_insert(0) += 1;
    }
    fn count(&self, label: &str) -> usize {
        self.0.get(label).copied().unwrap_or(0)
    }
    fn show(&self, name: &str) {
        std::println!("{name}: outcome tally {:?}", self.0);
    }
}

/// One mutation of one fixture. `interesting` are data offsets worth flipping.
fn mutate_fixture(f: &mut Fixture, op: usize, state: &mut u64, others: &[Pubkey], interesting: &[usize]) {
    match op % 19 {
        0 => f.key = pk(state),
        1 => {
            if !others.is_empty() {
                f.key = others[(next(state) as usize) % others.len()]
            }
        }
        2 => f.owner = system_program::id(),
        3 => f.owner = LEGACY_SPL_TOKEN_PROGRAM_ID,
        4 => f.owner = pk(state),
        5 => f.lamports = 0,
        6 => f.lamports = next(state) % 3,
        7 => f.signer = !f.signer,
        8 => f.writable = !f.writable,
        9 => f.executable = !f.executable,
        10 => {
            f.data.pop();
        }
        11 => f.data.push(0),
        12 => f.data.clear(),
        13 => {
            let n = f.data.len();
            f.data = vec![0; n];
        }
        14 => {
            if !f.data.is_empty() {
                let at = (next(state) as usize) % f.data.len();
                f.data[at] ^= 1 << (next(state) % 8);
            }
        }
        15 => {
            if !interesting.is_empty() && !f.data.is_empty() {
                let at = interesting[(next(state) as usize) % interesting.len()] % f.data.len();
                f.data[at] = (next(state) % 3) as u8;
            }
        }
        16 => f.data = vec![0xff; f.data.len()],
        17 => f.data.truncate(1),
        _ => f.owner = bpf_loader::id(),
    }
}

// ---------------------------------------------------------------------------------------------------------------
// The CPI model: the System and SPL Token instructions the Pool sends (`MockCpi` for System and InitializeAccount3,
// and TransferChecked here), recording every call; one instance implements the head's and the frozen runtime trait.
// ---------------------------------------------------------------------------------------------------------------

struct Sim {
    mock: MockCpi,
}

impl Sim {
    fn new(fail_at: Option<usize>) -> Self {
        Self { mock: MockCpi::new(fail_at) }
    }

    fn apply(&mut self, ix: &Instruction, infos: &[AccountInfo<'_>], signed: bool) -> ProgramResult {
        if ix.program_id == LEGACY_SPL_TOKEN_PROGRAM_ID && ix.data.first() == Some(&12) {
            let n = self.mock.calls.len();
            self.mock.calls.push(format!(
                "{} signed={} program={} accounts={:?} infos={:?} data={:?}",
                n,
                signed,
                ix.program_id,
                ix.accounts.iter().map(|m| (m.pubkey, m.is_signer, m.is_writable)).collect::<Vec<_>>(),
                infos.iter().map(|i| *i.key).collect::<Vec<_>>(),
                ix.data
            ));
            if self.mock.fail_at == Some(n) {
                return Err(ProgramError::Custom(0xfa11));
            }
            return Self::transfer_checked(ix, infos);
        }
        self.mock.apply(ix, infos, signed)
    }

    /// TransferChecked over `[source, mint, destination, authority]` metas: moves `amount` between the two token
    /// accounts' amount fields; it refuses a source with too little, a destination that would overflow, and accounts
    /// that are not passed or not token-account sized.
    fn transfer_checked(ix: &Instruction, infos: &[AccountInfo<'_>]) -> ProgramResult {
        if ix.data.len() != 10 || ix.accounts.len() != 4 {
            return Err(ProgramError::InvalidInstructionData);
        }
        let amount = u64::from_le_bytes(ix.data[1..9].try_into().unwrap());
        let find = |key: &Pubkey| infos.iter().find(|i| i.key == key).ok_or(ProgramError::NotEnoughAccountKeys);
        let source = find(&ix.accounts[0].pubkey)?;
        let destination = find(&ix.accounts[2].pubkey)?;
        if !ix.accounts[0].is_writable || !ix.accounts[2].is_writable {
            return Err(ProgramError::InvalidAccountData);
        }
        let read = |a: &AccountInfo<'_>| -> Result<u64, ProgramError> {
            let d = a.try_borrow_data()?;
            if d.len() != LEGACY_SPL_TOKEN_ACCOUNT_BYTES {
                return Err(ProgramError::InvalidAccountData);
            }
            Ok(u64::from_le_bytes(d[64..72].try_into().unwrap()))
        };
        let (s, d) = (read(source)?, read(destination)?);
        let s2 = s.checked_sub(amount).ok_or(ProgramError::InsufficientFunds)?;
        let d2 = d.checked_add(amount).ok_or(ProgramError::ArithmeticOverflow)?;
        source.try_borrow_mut_data()?[64..72].copy_from_slice(&s2.to_le_bytes());
        destination.try_borrow_mut_data()?[64..72].copy_from_slice(&d2.to_le_bytes());
        Ok(())
    }
}

impl PoolCpiRuntimeV1 for Sim {
    fn invoke<'info>(&mut self, instruction: &Instruction, account_infos: &[AccountInfo<'info>]) -> ProgramResult {
        self.apply(instruction, account_infos, false)
    }

    fn invoke_signed<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        _signer_seeds: &[&[&[u8]]],
    ) -> ProgramResult {
        self.apply(instruction, account_infos, true)
    }

    crate::processor::test_cpi_copy_methods!();
}

impl frozen::processor::PoolCpiRuntimeV1 for Sim {
    fn invoke<'info>(&mut self, instruction: &Instruction, account_infos: &[AccountInfo<'info>]) -> ProgramResult {
        self.apply(instruction, account_infos, false)
    }

    fn invoke_signed<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        _signer_seeds: &[&[&[u8]]],
    ) -> ProgramResult {
        self.apply(instruction, account_infos, true)
    }
}

/// What one run leaves behind: its outcome label, every account afterwards, and every CPI made.
#[derive(Debug, PartialEq, Eq)]
struct Run {
    outcome: Result<String, &'static str>,
    accounts: Snapshot,
    calls: Vec<String>,
}

#[allow(dead_code, unused_imports, unused_variables, unused_mut, unused_assignments, unused_parens, deprecated,
    clippy::all)]
pub(crate) mod frozen {
    pub(crate) mod processor {
    //! Native Solana entrypoint and exact Pool V1 account composition.
    //!
    //! The entrypoint deliberately has no `declare_id!`: the runtime-supplied
    //! `program_id` is the sole PDA domain.  A release must pin that id outside
    //! this crate before any client or deployment is considered compatible.

    extern crate alloc;

    #[cfg(target_os = "solana")]
    use alloc::format;
    use alloc::{vec, vec::Vec};
    use aspis_statement::pool_v1::POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES;
    #[cfg(target_os = "solana")]
    use solana_program::instruction::get_stack_height;
    #[cfg(any(target_os = "solana", test))]
    use solana_program::instruction::TRANSACTION_LEVEL_STACK_HEIGHT;
    #[allow(deprecated)]
    use solana_program::system_instruction;
    use solana_program::{
        account_info::AccountInfo,
        clock::Clock,
        entrypoint::ProgramResult,
        instruction::{AccountMeta, Instruction},
        program,
        program_error::ProgramError,
        pubkey::Pubkey,
        rent::Rent,
        sysvar::Sysvar,
    };
    use solana_sdk_ids::{
        bpf_loader, bpf_loader_upgradeable, loader_v4, native_loader, system_program,
    };

    use crate::{error::PoolV1ProgramError};
    use super::{nullifier::NullifierMarkerPreparationV1, vault::{parse_legacy_token_account_v1, pool_v1_vault_authority_address,
            pool_v1_vault_token_account_address, LEGACY_SPL_TOKEN_ACCOUNT_BYTES,
            LEGACY_SPL_TOKEN_PROGRAM_ID, POOL_V1_VAULT_TOKEN_ACCOUNT_SEED}};

    #[cfg(feature = "pair-afterstate-evidence")]
    use crate::{
        pair_dispatch::dispatch_pair_verified_afterstate_readonly_v1,
        pair_processor::{
            process_pair_private_transfer_with_verifier_v1, process_pair_withdrawal_with_verifier_v1,
        },
    };

    #[cfg(feature = "pair-forest-account-evidence")]
    use super::{pair_forest::{
        process_pair_forest_checkpoint_with_runtime_v1, process_pair_forest_deposit_with_runtime_v1,
        process_pair_forest_initialize_with_runtime_v1, process_pair_forest_terminal_v1,
    }};

    #[cfg(feature = "pair-forest-full-asf8-audit")]
    use super::{pair_forest::process_pair_forest_terminal_full_asf8_v1};

    const SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT: u8 = 18;


    pub(crate) trait PoolCpiRuntimeV1 {
        fn invoke<'info>(
            &mut self,
            instruction: &Instruction,
            account_infos: &[AccountInfo<'info>],
        ) -> ProgramResult;

        fn invoke_signed<'info>(
            &mut self,
            instruction: &Instruction,
            account_infos: &[AccountInfo<'info>],
            signer_seeds: &[&[&[u8]]],
        ) -> ProgramResult;

    }

    struct SolanaPoolCpiRuntimeV1;

    impl PoolCpiRuntimeV1 for SolanaPoolCpiRuntimeV1 {
        fn invoke<'info>(
            &mut self,
            instruction: &Instruction,
            account_infos: &[AccountInfo<'info>],
        ) -> ProgramResult {
            program::invoke(instruction, account_infos)
        }

        fn invoke_signed<'info>(
            &mut self,
            instruction: &Instruction,
            account_infos: &[AccountInfo<'info>],
            signer_seeds: &[&[&[u8]]],
        ) -> ProgramResult {
            program::invoke_signed(instruction, account_infos, signer_seeds)
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) enum FreshPdaPreparationV1 {
        CreateOrAllocateSystemOwned,
        ProgramOwnedZeroed,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) enum VaultPreparationV1 {
        CreateAndInitialize,
        InitializedEmpty,
    }

    fn solana_sha256(inputs: &[&[u8]]) -> [u8; 32] {
        solana_program::hash::hashv(inputs).to_bytes()
    }

    fn supported_program_loader(owner: &Pubkey) -> bool {
        owner == &bpf_loader::id()
            || owner == &bpf_loader_upgradeable::id()
            || owner == &loader_v4::id()
    }

    pub(crate) fn require_unique_accounts(accounts: &[AccountInfo<'_>]) -> ProgramResult {
        for left in 0..accounts.len() {
            for right in left + 1..accounts.len() {
                if accounts[left].key == accounts[right].key {
                    return Err(ProgramError::InvalidArgument);
                }
            }
        }
        Ok(())
    }

    pub(crate) fn require_payer_and_system_program(
        payer: &AccountInfo<'_>,
        system_program_account: &AccountInfo<'_>,
    ) -> ProgramResult {
        if !payer.is_signer
            || !payer.is_writable
            || payer.executable
            || payer.owner != &system_program::id()
        {
            return Err(PoolV1ProgramError::InvalidPayer.into());
        }
        if system_program_account.key != &system_program::id()
            || system_program_account.owner != &native_loader::id()
            || !system_program_account.executable
            || system_program_account.is_signer
            || system_program_account.is_writable
        {
            return Err(PoolV1ProgramError::InvalidSystemProgram.into());
        }
        Ok(())
    }

    pub(crate) fn plan_fresh_program_pda(
        account: &AccountInfo<'_>,
        program_id: &Pubkey,
        expected_address: &Pubkey,
        exact_bytes: usize,
    ) -> Result<FreshPdaPreparationV1, ProgramError> {
        if account.key != expected_address
            || account.executable
            || account.is_signer
            || !account.is_writable
        {
            return Err(PoolV1ProgramError::InvalidFreshAccount.into());
        }
        if account.owner == program_id {
            let data = account.try_borrow_data()?;
            if data.len() != exact_bytes || data.iter().any(|byte| *byte != 0) {
                return Err(PoolV1ProgramError::InvalidFreshAccount.into());
            }
            Ok(FreshPdaPreparationV1::ProgramOwnedZeroed)
        } else if account.owner == &system_program::id() && account.data_is_empty() {
            Ok(FreshPdaPreparationV1::CreateOrAllocateSystemOwned)
        } else {
            Err(PoolV1ProgramError::InvalidFreshAccount.into())
        }
    }

    pub(crate) fn create_or_allocate_pda<'info, R: PoolCpiRuntimeV1>(
        runtime: &mut R,
        payer: &AccountInfo<'info>,
        account: &AccountInfo<'info>,
        system_program_account: &AccountInfo<'info>,
        exact_bytes: usize,
        owner: &Pubkey,
        signer_seeds: &[&[u8]],
    ) -> ProgramResult {
        let rent = Rent::get()?;
        create_or_allocate_pda_with_rent(
            runtime,
            payer,
            account,
            system_program_account,
            exact_bytes,
            owner,
            signer_seeds,
            &rent,
        )
    }

    pub(crate) fn create_or_allocate_pda_with_rent<'info, R: PoolCpiRuntimeV1>(
        runtime: &mut R,
        payer: &AccountInfo<'info>,
        account: &AccountInfo<'info>,
        system_program_account: &AccountInfo<'info>,
        exact_bytes: usize,
        owner: &Pubkey,
        signer_seeds: &[&[u8]],
        rent: &Rent,
    ) -> ProgramResult {
        require_payer_and_system_program(payer, system_program_account)?;
        if account.owner != &system_program::id() || !account.data_is_empty() {
            return Err(PoolV1ProgramError::InvalidFreshAccount.into());
        }
        let required_lamports = rent.minimum_balance(exact_bytes).max(1);
        let infos = [
            payer.clone(),
            account.clone(),
            system_program_account.clone(),
        ];
        let signer_seed_sets = [signer_seeds];
        if account.lamports() == 0 {
            runtime.invoke_signed(
                &system_instruction::create_account(
                    payer.key,
                    account.key,
                    required_lamports,
                    exact_bytes as u64,
                    owner,
                ),
                &infos,
                &signer_seed_sets,
            )?;
        } else {
            let deficit = required_lamports.saturating_sub(account.lamports());
            if deficit != 0 {
                runtime.invoke(
                    &system_instruction::transfer(payer.key, account.key, deficit),
                    &infos,
                )?;
            }
            runtime.invoke_signed(
                &system_instruction::allocate(account.key, exact_bytes as u64),
                &infos,
                &signer_seed_sets,
            )?;
            runtime.invoke_signed(
                &system_instruction::assign(account.key, owner),
                &infos,
                &signer_seed_sets,
            )?;
        }
        Ok(())
    }

    /// `create_with_seed` counterpart of [`create_or_allocate_pda_with_rent`]
    /// (B1 marker). `base` is a Pool PDA that signs with `base_signer_seeds`;
    /// `account` must be `create_with_seed(base, seed, owner)` (the System
    /// program re-derives and checks it). A System-owned empty account with no
    /// lamports is created with `CreateAccountWithSeed`; a prefunded one (anyone
    /// may send lamports to the address first) is topped up with `Transfer` and
    /// then given its space and owner with `AllocateWithSeed` and
    /// `AssignWithSeed`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn create_or_allocate_with_seed_with_rent<'info, R: PoolCpiRuntimeV1>(
        runtime: &mut R,
        payer: &AccountInfo<'info>,
        account: &AccountInfo<'info>,
        base: &AccountInfo<'info>,
        seed: &str,
        system_program_account: &AccountInfo<'info>,
        exact_bytes: usize,
        owner: &Pubkey,
        base_signer_seeds: &[&[u8]],
        rent: &Rent,
    ) -> ProgramResult {
        require_payer_and_system_program(payer, system_program_account)?;
        if account.owner != &system_program::id() || !account.data_is_empty() {
            return Err(PoolV1ProgramError::InvalidFreshAccount.into());
        }
        let required_lamports = rent.minimum_balance(exact_bytes).max(1);
        let infos = [
            payer.clone(),
            account.clone(),
            base.clone(),
            system_program_account.clone(),
        ];
        let signer_seed_sets = [base_signer_seeds];
        if account.lamports() == 0 {
            runtime.invoke_signed(
                &system_instruction::create_account_with_seed(
                    payer.key,
                    account.key,
                    base.key,
                    seed,
                    required_lamports,
                    exact_bytes as u64,
                    owner,
                ),
                &infos,
                &signer_seed_sets,
            )?;
        } else {
            let deficit = required_lamports.saturating_sub(account.lamports());
            if deficit != 0 {
                runtime.invoke(
                    &system_instruction::transfer(payer.key, account.key, deficit),
                    &infos,
                )?;
            }
            runtime.invoke_signed(
                &system_instruction::allocate_with_seed(
                    account.key,
                    base.key,
                    seed,
                    exact_bytes as u64,
                    owner,
                ),
                &infos,
                &signer_seed_sets,
            )?;
            runtime.invoke_signed(
                &system_instruction::assign_with_seed(account.key, base.key, seed, owner),
                &infos,
                &signer_seed_sets,
            )?;
        }
        Ok(())
    }

    pub(crate) fn require_token_program_account(account: &AccountInfo<'_>) -> ProgramResult {
        if account.key != &LEGACY_SPL_TOKEN_PROGRAM_ID
            || !account.executable
            || account.is_signer
            || account.is_writable
            || !supported_program_loader(account.owner)
        {
            return Err(PoolV1ProgramError::InvalidTokenProgram.into());
        }
        Ok(())
    }

    fn require_initialized_empty_vault(
        program_id: &Pubkey,
        pool: &Pubkey,
        mint: &Pubkey,
        vault: &AccountInfo<'_>,
    ) -> ProgramResult {
        if vault.key != &pool_v1_vault_token_account_address(program_id, pool).0
            || vault.owner != &LEGACY_SPL_TOKEN_PROGRAM_ID
            || vault.executable
            || vault.is_signer
            || !vault.is_writable
        {
            return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
        }
        let parsed = parse_legacy_token_account_v1(&vault.try_borrow_data()?)?;
        if parsed.mint != *mint
            || parsed.authority != pool_v1_vault_authority_address(program_id, pool).0
            || parsed.amount != 0
            || parsed.has_delegate
            || parsed.is_native
            || parsed.delegated_amount != 0
            || parsed.has_close_authority
        {
            return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
        }
        Ok(())
    }

    pub(crate) fn plan_vault_initialization(
        program_id: &Pubkey,
        pool: &Pubkey,
        mint: &Pubkey,
        vault: &AccountInfo<'_>,
    ) -> Result<VaultPreparationV1, ProgramError> {
        if vault.key != &pool_v1_vault_token_account_address(program_id, pool).0
            || vault.executable
            || vault.is_signer
            || !vault.is_writable
        {
            return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
        }
        if vault.owner == &system_program::id() && vault.data_is_empty() {
            Ok(VaultPreparationV1::CreateAndInitialize)
        } else {
            require_initialized_empty_vault(program_id, pool, mint, vault)?;
            Ok(VaultPreparationV1::InitializedEmpty)
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn initialize_vault_account<'info, R: PoolCpiRuntimeV1>(
        runtime: &mut R,
        program_id: &Pubkey,
        pool: &Pubkey,
        mint: &AccountInfo<'info>,
        vault: &AccountInfo<'info>,
        token_program: &AccountInfo<'info>,
        payer: &AccountInfo<'info>,
        system_program_account: &AccountInfo<'info>,
        preparation: VaultPreparationV1,
    ) -> ProgramResult {
        if preparation == VaultPreparationV1::InitializedEmpty {
            return Ok(());
        }
        let (_, bump) = pool_v1_vault_token_account_address(program_id, pool);
        let bump_seed = [bump];
        let seeds: &[&[u8]] = &[POOL_V1_VAULT_TOKEN_ACCOUNT_SEED, pool.as_ref(), &bump_seed];
        create_or_allocate_pda(
            runtime,
            payer,
            vault,
            system_program_account,
            LEGACY_SPL_TOKEN_ACCOUNT_BYTES,
            &LEGACY_SPL_TOKEN_PROGRAM_ID,
            seeds,
        )?;

        let authority = pool_v1_vault_authority_address(program_id, pool).0;
        let mut data = Vec::with_capacity(33);
        data.push(SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT);
        data.extend_from_slice(authority.as_ref());
        let instruction = Instruction {
            program_id: LEGACY_SPL_TOKEN_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(*vault.key, false),
                AccountMeta::new_readonly(*mint.key, false),
            ],
            data,
        };
        runtime.invoke(
            &instruction,
            &[vault.clone(), mint.clone(), token_program.clone()],
        )?;
        require_initialized_empty_vault(program_id, pool, mint.key, vault)
    }

    /// Create the pair-forest (B1) marker at `create_with_seed(master, seed,
    /// program_id)` if it is still System-owned, signing as the master PDA
    /// (`master_signer_seeds` = master seeds with the stored, authenticated
    /// bump). The key was authenticated by the plan, so the re-check derives no
    /// address: it only requires the now Pool-owned, exact-size, zeroed,
    /// rent-exempt image.
    #[allow(clippy::too_many_arguments)]
    #[cfg(feature = "pair-forest-account-evidence")]
    pub(crate) fn create_pair_forest_nullifier_marker_if_needed_v1<'info, R: PoolCpiRuntimeV1>(
        runtime: &mut R,
        program_id: &Pubkey,
        master_account: &AccountInfo<'info>,
        master_signer_seeds: &[&[u8]],
        marker_account: &AccountInfo<'info>,
        payer: &AccountInfo<'info>,
        system_program_account: &AccountInfo<'info>,
        planned: super::nullifier::PlannedPairForestNullifierMarkerV1,
        rent: &Rent,
    ) -> Result<super::nullifier::PlannedPairForestNullifierMarkerV1, ProgramError> {
        if planned.preparation() == NullifierMarkerPreparationV1::CreateOrAllocateSystemOwned {
            create_or_allocate_with_seed_with_rent(
                runtime,
                payer,
                marker_account,
                master_account,
                super::nullifier::pool_v1_pair_forest_marker_seed_str_v1(planned.seed())?,
                system_program_account,
                POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
                program_id,
                master_signer_seeds,
                rent,
            )?;
        }
        if super::nullifier::recheck_pair_forest_nullifier_marker_v1(program_id, marker_account)?
            != NullifierMarkerPreparationV1::PopulateProgramOwnedZeroed
            || !rent.is_exempt(
                marker_account.lamports(),
                POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
            )
        {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
        }
        Ok(planned)
    }

    /// Exact native Pool dispatcher. Return data is cleared at entry and again on
    /// every error, so an accepted verifier's intermediate `ASVS` cannot escape a
    /// later failed marker/tree/vault transition.
    #[inline(never)]
    pub fn process_instruction(
        program_id: &Pubkey,
        accounts: &[AccountInfo<'_>],
        instruction_data: &[u8],
    ) -> ProgramResult {
        program::set_return_data(&[]);
        // The finalized wallet/indexer authenticates transaction-level Pool
        // instructions.  Rejecting CPI here prevents an inner invocation from
        // advancing the append-only tree without a corresponding top-level scan
        // record.  Host unit tests exercise the pure predicate below; LiteSVM and
        // validator release gates exercise the production syscall.
        #[cfg(target_os = "solana")]
        require_transaction_level_invocation_v1(get_stack_height())?;
        let magic = instruction_data
            .get(..4)
            .ok_or(ProgramError::InvalidInstructionData)?;
        let mut runtime = SolanaPoolCpiRuntimeV1;
        let result = if cfg!(feature = "pair-forest-account-evidence") && magic == b"AS8I" {
            #[cfg(feature = "pair-forest-account-evidence")]
            {
                let rent = Rent::get()?;
                process_pair_forest_initialize_with_runtime_v1(
                    program_id,
                    accounts,
                    instruction_data,
                    &rent,
                    &mut runtime,
                )
            }
            #[cfg(not(feature = "pair-forest-account-evidence"))]
            unreachable!()
        } else if cfg!(feature = "pair-forest-account-evidence") && magic == b"AS8C" {
            #[cfg(feature = "pair-forest-account-evidence")]
            {
                let rent = Rent::get()?;
                process_pair_forest_checkpoint_with_runtime_v1(
                    program_id,
                    accounts,
                    instruction_data,
                    &rent,
                    &mut runtime,
                )
            }
            #[cfg(not(feature = "pair-forest-account-evidence"))]
            unreachable!()
        } else if cfg!(feature = "pair-forest-account-evidence") && magic == b"AS8D" {
            #[cfg(feature = "pair-forest-account-evidence")]
            {
                let rent = Rent::get()?;
                process_pair_forest_deposit_with_runtime_v1(
                    program_id,
                    accounts,
                    instruction_data,
                    &rent,
                    &mut runtime,
                )
            }
            #[cfg(not(feature = "pair-forest-account-evidence"))]
            unreachable!()
        } else if cfg!(feature = "pair-forest-account-evidence") && magic == b"ASQ8" {
            #[cfg(feature = "pair-forest-account-evidence")]
            {
                let slot = Clock::get()?.slot;
                let rent = Rent::get()?;
                process_pair_forest_terminal_v1(
                    program_id,
                    accounts,
                    instruction_data,
                    slot,
                    &rent,
                    &mut runtime,
                )
            }
            #[cfg(not(feature = "pair-forest-account-evidence"))]
            unreachable!()
        } else if cfg!(feature = "pair-forest-full-asf8-audit") && magic == b"ASF8" {
            #[cfg(feature = "pair-forest-full-asf8-audit")]
            {
                let slot = Clock::get()?.slot;
                let rent = Rent::get()?;
                process_pair_forest_terminal_full_asf8_v1(
                    program_id,
                    accounts,
                    instruction_data,
                    slot,
                    &rent,
                    &mut runtime,
                )
            }
            #[cfg(not(feature = "pair-forest-full-asf8-audit"))]
            unreachable!()
        } else if cfg!(feature = "pair-afterstate-evidence")
            && magic == crate::instruction::POOL_V1_PAIR_PRIVATE_TRANSFER_INSTRUCTION_MAGIC
        {
            #[cfg(feature = "pair-afterstate-evidence")]
            {
                let slot = Clock::get()?.slot;
                process_pair_private_transfer_with_verifier_v1(
                    program_id,
                    accounts,
                    instruction_data,
                    slot,
                    solana_sha256,
                    dispatch_pair_verified_afterstate_readonly_v1,
                    program::set_return_data,
                )
            }
            #[cfg(not(feature = "pair-afterstate-evidence"))]
            unreachable!()
        } else if cfg!(feature = "pair-afterstate-evidence")
            && magic == crate::instruction::POOL_V1_PAIR_WITHDRAWAL_INSTRUCTION_MAGIC
        {
            #[cfg(feature = "pair-afterstate-evidence")]
            {
                let slot = Clock::get()?.slot;
                process_pair_withdrawal_with_verifier_v1(
                    program_id,
                    accounts,
                    instruction_data,
                    slot,
                    solana_sha256,
                    &mut runtime,
                    dispatch_pair_verified_afterstate_readonly_v1,
                    program::set_return_data,
                )
            }
            #[cfg(not(feature = "pair-afterstate-evidence"))]
            unreachable!()
        } else {
            Err(ProgramError::InvalidInstructionData)
        };
        if result.is_err() {
            program::set_return_data(&[]);
        }
        result
    }

    #[cfg(any(target_os = "solana", test))]
    #[inline(always)]
    fn require_transaction_level_invocation_v1(stack_height: usize) -> ProgramResult {
        if stack_height != TRANSACTION_LEVEL_STACK_HEIGHT {
            return Err(PoolV1ProgramError::CpiInvocationForbidden.into());
        }
        Ok(())
    }

    }

    pub(crate) mod vault {
    //! Canonical Pool V1 vault addresses and strict legacy SPL Token parsing.
    //!
    //! Launch supports only the original SPL Token program and its exact
    //! 82-byte mint / 165-byte account images. Token-2022 and extension-bearing
    //! accounts fail closed. CPI execution remains a Solana runtime boundary.

    extern crate alloc;

    use alloc::{vec, vec::Vec};

    use solana_program::{
        account_info::AccountInfo,
        instruction::{AccountMeta, Instruction},
        program_error::ProgramError,
        pubkey::Pubkey,
    };
    use solana_sdk_ids::system_program;

    use aspis_statement::pool_v1::PoolIdentityV1;

    use crate::error::PoolV1ProgramError;

    pub const LEGACY_SPL_TOKEN_PROGRAM_ID: Pubkey =
        Pubkey::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
    pub const LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES: usize = 82;
    pub const LEGACY_SPL_TOKEN_ACCOUNT_BYTES: usize = 165;
    pub const POOL_V1_VAULT_AUTHORITY_SEED: &[u8] = b"aspis-pool-vault-authority-v1";
    pub const POOL_V1_VAULT_TOKEN_ACCOUNT_SEED: &[u8] = b"aspis-pool-vault-token-v1";

    const TOKEN_ACCOUNT_MINT_OFFSET: usize = 0;
    const TOKEN_ACCOUNT_AUTHORITY_OFFSET: usize = 32;
    const TOKEN_ACCOUNT_AMOUNT_OFFSET: usize = 64;
    const TOKEN_ACCOUNT_DELEGATE_OFFSET: usize = 72;
    const TOKEN_ACCOUNT_STATE_OFFSET: usize = 108;
    const TOKEN_ACCOUNT_IS_NATIVE_OFFSET: usize = 109;
    const TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET: usize = 121;
    const TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET: usize = 129;

    const TOKEN_MINT_SUPPLY_OFFSET: usize = 36;
    const TOKEN_MINT_DECIMALS_OFFSET: usize = 44;
    const TOKEN_MINT_INITIALIZED_OFFSET: usize = 45;
    const TOKEN_MINT_FREEZE_AUTHORITY_OFFSET: usize = 46;

    const SPL_TOKEN_ACCOUNT_STATE_INITIALIZED: u8 = 1;
    const SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT: u8 = 12;

    pub fn pool_v1_vault_authority_address(program_id: &Pubkey, pool: &Pubkey) -> (Pubkey, u8) {
        Pubkey::find_program_address(&[POOL_V1_VAULT_AUTHORITY_SEED, pool.as_ref()], program_id)
    }

    pub fn pool_v1_vault_token_account_address(program_id: &Pubkey, pool: &Pubkey) -> (Pubkey, u8) {
        Pubkey::find_program_address(
            &[POOL_V1_VAULT_TOKEN_ACCOUNT_SEED, pool.as_ref()],
            program_id,
        )
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) struct LegacyMintV1 {
        pub supply: u64,
        pub decimals: u8,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) struct LegacyTokenAccountV1 {
        pub mint: Pubkey,
        pub authority: Pubkey,
        pub amount: u64,
        pub has_delegate: bool,
        pub is_native: bool,
        pub delegated_amount: u64,
        pub has_close_authority: bool,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct LegacyDepositTransferPlanV1 {
        pub instruction: Instruction,
        pub source: Pubkey,
        pub mint: Pubkey,
        pub vault: Pubkey,
        pub authority: Pubkey,
        pub amount: u64,
        pub source_before: u64,
        pub source_after: u64,
        pub vault_before: u64,
        pub vault_after: u64,
        pub decimals: u8,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct LegacyWithdrawalTransferPlanV1 {
        pub instruction: Instruction,
        pub mint: Pubkey,
        pub vault: Pubkey,
        pub destination: Pubkey,
        pub authority: Pubkey,
        pub amount: u64,
        pub vault_before: u64,
        pub vault_after: u64,
        pub destination_before: u64,
        pub destination_after: u64,
        pub decimals: u8,
        pub authority_bump: u8,
    }

    fn require_zero(bytes: &[u8]) -> Result<(), ProgramError> {
        if bytes.iter().any(|byte| *byte != 0) {
            return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
        }
        Ok(())
    }

    fn token_array<const N: usize>(bytes: &[u8]) -> Result<[u8; N], ProgramError> {
        bytes
            .try_into()
            .map_err(|_| PoolV1ProgramError::InvalidTokenAccount.into())
    }

    fn parse_coption_pubkey(bytes: &[u8]) -> Result<Option<Pubkey>, ProgramError> {
        if bytes.len() != 36 {
            return Err(PoolV1ProgramError::InvalidTokenAccount.into());
        }
        match u32::from_le_bytes(token_array(&bytes[..4])?) {
            0 => {
                require_zero(&bytes[4..])?;
                Ok(None)
            }
            1 => Ok(Some(Pubkey::new_from_array(token_array(&bytes[4..])?))),
            _ => Err(PoolV1ProgramError::InvalidTokenAccount.into()),
        }
    }

    fn parse_coption_u64(bytes: &[u8]) -> Result<Option<u64>, ProgramError> {
        if bytes.len() != 12 {
            return Err(PoolV1ProgramError::InvalidTokenAccount.into());
        }
        match u32::from_le_bytes(token_array(&bytes[..4])?) {
            0 => {
                require_zero(&bytes[4..])?;
                Ok(None)
            }
            1 => Ok(Some(u64::from_le_bytes(token_array(&bytes[4..])?))),
            _ => Err(PoolV1ProgramError::InvalidTokenAccount.into()),
        }
    }

    pub(crate) fn parse_legacy_mint_v1(data: &[u8]) -> Result<LegacyMintV1, ProgramError> {
        if data.len() != LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES {
            return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
        }
        parse_coption_pubkey(&data[..36])?;
        parse_coption_pubkey(&data[TOKEN_MINT_FREEZE_AUTHORITY_OFFSET..])?;
        if data[TOKEN_MINT_INITIALIZED_OFFSET] != 1 {
            return Err(PoolV1ProgramError::InvalidMint.into());
        }
        Ok(LegacyMintV1 {
            supply: u64::from_le_bytes(token_array(
                &data[TOKEN_MINT_SUPPLY_OFFSET..TOKEN_MINT_DECIMALS_OFFSET],
            )?),
            decimals: data[TOKEN_MINT_DECIMALS_OFFSET],
        })
    }

    pub(crate) fn parse_legacy_token_account_v1(
        data: &[u8],
    ) -> Result<LegacyTokenAccountV1, ProgramError> {
        if data.len() != LEGACY_SPL_TOKEN_ACCOUNT_BYTES {
            return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
        }
        let delegate =
            parse_coption_pubkey(&data[TOKEN_ACCOUNT_DELEGATE_OFFSET..TOKEN_ACCOUNT_STATE_OFFSET])?;
        if data[TOKEN_ACCOUNT_STATE_OFFSET] != SPL_TOKEN_ACCOUNT_STATE_INITIALIZED {
            return Err(PoolV1ProgramError::InvalidTokenAccount.into());
        }
        let is_native = parse_coption_u64(
            &data[TOKEN_ACCOUNT_IS_NATIVE_OFFSET..TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET],
        )?;
        let close_authority = parse_coption_pubkey(&data[TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET..])?;
        Ok(LegacyTokenAccountV1 {
            mint: Pubkey::new_from_array(token_array(
                &data[TOKEN_ACCOUNT_MINT_OFFSET..TOKEN_ACCOUNT_AUTHORITY_OFFSET],
            )?),
            authority: Pubkey::new_from_array(token_array(
                &data[TOKEN_ACCOUNT_AUTHORITY_OFFSET..TOKEN_ACCOUNT_AMOUNT_OFFSET],
            )?),
            amount: u64::from_le_bytes(token_array(
                &data[TOKEN_ACCOUNT_AMOUNT_OFFSET..TOKEN_ACCOUNT_DELEGATE_OFFSET],
            )?),
            has_delegate: delegate.is_some(),
            is_native: is_native.is_some(),
            delegated_amount: u64::from_le_bytes(token_array(
                &data[TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET..TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET],
            )?),
            has_close_authority: close_authority.is_some(),
        })
    }

    fn require_token_owned_account(account: &AccountInfo, writable: bool) -> Result<(), ProgramError> {
        if account.owner != &LEGACY_SPL_TOKEN_PROGRAM_ID
            || account.executable
            || account.is_signer
            || account.is_writable != writable
        {
            return Err(PoolV1ProgramError::InvalidTokenAccount.into());
        }
        Ok(())
    }

    fn exact_five_accounts<'slice, 'info>(
        accounts: &'slice [AccountInfo<'info>],
    ) -> Result<[&'slice AccountInfo<'info>; 5], ProgramError> {
        let [mint, source, authority, vault, token_program] = accounts else {
            return Err(if accounts.len() < 5 {
                ProgramError::NotEnoughAccountKeys
            } else {
                ProgramError::InvalidArgument
            });
        };
        let values = [mint, source, authority, vault, token_program];
        for left in 0..values.len() {
            for right in left + 1..values.len() {
                if values[left].key == values[right].key {
                    return Err(PoolV1ProgramError::InvalidTokenAccount.into());
                }
            }
        }
        Ok(values)
    }



    /// Pair-forest and legacy-state deposits share the exact vault identity,
    /// token parsing and direct-owner `TransferChecked` semantics.
    pub(crate) fn plan_legacy_deposit_transfer_from_identity_v1(
        program_id: &Pubkey,
        pool: &Pubkey,
        identity: &PoolIdentityV1,
        accounts: &[AccountInfo],
        amount: u32,
    ) -> Result<LegacyDepositTransferPlanV1, ProgramError> {
        let [mint_account, source_account, source_authority, vault_account, token_program] =
            exact_five_accounts(accounts)?;
        if identity.token_program != LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes()
            || token_program.key != &LEGACY_SPL_TOKEN_PROGRAM_ID
            || !token_program.executable
            || token_program.is_signer
            || token_program.is_writable
        {
            return Err(PoolV1ProgramError::InvalidTokenProgram.into());
        }

        let expected_mint = Pubkey::new_from_array(identity.asset_mint);
        if mint_account.key != &expected_mint {
            return Err(PoolV1ProgramError::InvalidMint.into());
        }
        require_token_owned_account(mint_account, false)?;
        let mint = {
            let data = mint_account.try_borrow_data()?;
            parse_legacy_mint_v1(&data)?
        };

        require_token_owned_account(source_account, true)?;
        require_token_owned_account(vault_account, true)?;
        if !source_authority.is_signer || source_authority.is_writable || source_authority.executable {
            return Err(PoolV1ProgramError::InvalidSourceAuthority.into());
        }

        let source = {
            let data = source_account.try_borrow_data()?;
            parse_legacy_token_account_v1(&data)?
        };
        let vault = {
            let data = vault_account.try_borrow_data()?;
            parse_legacy_token_account_v1(&data)?
        };
        if source.mint != expected_mint
            || vault.mint != expected_mint
            || source.authority != *source_authority.key
        {
            return Err(PoolV1ProgramError::InvalidTokenAccount.into());
        }
        let expected_vault = pool_v1_vault_token_account_address(program_id, pool).0;
        if vault_account.key != &expected_vault {
            return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
        }
        let expected_vault_authority = pool_v1_vault_authority_address(program_id, pool).0;
        if vault.authority != expected_vault_authority {
            return Err(PoolV1ProgramError::InvalidVaultAuthority.into());
        }
        // The launch SPL vault has no delegate/close/native side channels.
        if vault.has_delegate
            || vault.is_native
            || vault.delegated_amount != 0
            || vault.has_close_authority
        {
            return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
        }

        // Independent reference of the value unit: 10^(decimals - 3) above 3 decimals, else 1; decimals above 18 rejected.
        if mint.decimals > 18 {
            return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
        }
        let amount = u64::from(amount)
            .checked_mul(10u64.pow(u32::from(mint.decimals.saturating_sub(3))))
            .ok_or(PoolV1ProgramError::ArithmeticOverflow)?;
        let source_after = source
            .amount
            .checked_sub(amount)
            .ok_or(PoolV1ProgramError::InsufficientDepositFunds)?;
        let vault_after = vault
            .amount
            .checked_add(amount)
            .ok_or(PoolV1ProgramError::ArithmeticOverflow)?;
        let mut data = Vec::with_capacity(10);
        data.push(SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT);
        data.extend_from_slice(&amount.to_le_bytes());
        data.push(mint.decimals);
        let instruction = Instruction {
            program_id: LEGACY_SPL_TOKEN_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(*source_account.key, false),
                AccountMeta::new_readonly(*mint_account.key, false),
                AccountMeta::new(*vault_account.key, false),
                AccountMeta::new_readonly(*source_authority.key, true),
            ],
            data,
        };
        Ok(LegacyDepositTransferPlanV1 {
            instruction,
            source: *source_account.key,
            mint: *mint_account.key,
            vault: *vault_account.key,
            authority: *source_authority.key,
            amount,
            source_before: source.amount,
            source_after,
            vault_before: vault.amount,
            vault_after,
            decimals: mint.decimals,
        })
    }

    pub(crate) fn exact_transfer_account_infos_v1<'a>(
        accounts: &[AccountInfo<'a>],
    ) -> Result<[AccountInfo<'a>; 5], ProgramError> {
        let [mint, source, authority, vault, token_program] = exact_five_accounts(accounts)?;
        Ok([
            (*source).clone(),
            (*mint).clone(),
            (*vault).clone(),
            (*authority).clone(),
            (*token_program).clone(),
        ])
    }

    fn exact_five_withdrawal_accounts<'slice, 'info>(
        accounts: &'slice [AccountInfo<'info>],
    ) -> Result<[&'slice AccountInfo<'info>; 5], ProgramError> {
        let [mint, vault, destination, vault_authority, token_program] = accounts else {
            return Err(if accounts.len() < 5 {
                ProgramError::NotEnoughAccountKeys
            } else {
                ProgramError::InvalidArgument
            });
        };
        let values = [mint, vault, destination, vault_authority, token_program];
        for left in 0..values.len() {
            for right in left + 1..values.len() {
                if values[left].key == values[right].key {
                    return Err(PoolV1ProgramError::InvalidTokenAccount.into());
                }
            }
        }
        Ok(values)
    }



    /// Pool-only bump hints for the two constant-seed custody PDAs (pair-forest
    /// R1 withdrawal). They are carried in Pool instruction data only; the master
    /// format and the verifier are unchanged.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub struct VaultBumpHintsV1 {
        pub vault_authority: u8,
        pub vault_token_account: u8,
    }

    /// Pair-state and legacy-state withdrawal paths share the exact vault
    /// identity and custody rules. Keeping the planner on the sealed Pool
    /// identity avoids duplicating token-account parsing or transfer semantics.
    pub(crate) fn plan_legacy_withdrawal_transfer_from_identity_v1(
        program_id: &Pubkey,
        pool: &Pubkey,
        identity: &PoolIdentityV1,
        accounts: &[AccountInfo],
        destination: &Pubkey,
        amount: u32,
        bump_hints: Option<VaultBumpHintsV1>,
    ) -> Result<LegacyWithdrawalTransferPlanV1, ProgramError> {
        let [mint_account, vault_account, destination_account, vault_authority, token_program] =
            exact_five_withdrawal_accounts(accounts)?;
        if amount == 0 {
            return Err(PoolV1ProgramError::InvalidWithdrawalAmount.into());
        }
        if identity.token_program != LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes()
            || token_program.key != &LEGACY_SPL_TOKEN_PROGRAM_ID
            || !token_program.executable
            || token_program.is_signer
            || token_program.is_writable
        {
            return Err(PoolV1ProgramError::InvalidTokenProgram.into());
        }

        let expected_mint = Pubkey::new_from_array(identity.asset_mint);
        if mint_account.key != &expected_mint {
            return Err(PoolV1ProgramError::InvalidMint.into());
        }
        require_token_owned_account(mint_account, false)?;
        let mint = {
            let data = mint_account.try_borrow_data()?;
            parse_legacy_mint_v1(&data)?
        };

        require_token_owned_account(vault_account, true)?;
        require_token_owned_account(destination_account, true)?;
        // With hints (B4-style, Pool-only): one `create_program_address` each.
        // A hinted non-canonical authority cannot pass, because the vault token
        // account (authenticated below) records the canonical authority, and the
        // Pool creates the vault token account only at its canonical bump.
        let (expected_authority, authority_bump) = match bump_hints {
            Some(hints) => (
                if crate::registry::stored_bump_address_matches(
                    &[
                        POOL_V1_VAULT_AUTHORITY_SEED,
                        pool.as_ref(),
                        &[hints.vault_authority],
                    ],
                    program_id,
                    vault_authority.key,
                ) {
                    *vault_authority.key
                } else {
                    return Err(PoolV1ProgramError::InvalidVaultAuthority.into());
                },
                hints.vault_authority,
            ),
            None => pool_v1_vault_authority_address(program_id, pool),
        };
        if vault_authority.key != &expected_authority
            || vault_authority.owner != &system_program::id()
            || vault_authority.executable
            || vault_authority.is_signer
            || vault_authority.is_writable
            || !vault_authority.data_is_empty()
        {
            return Err(PoolV1ProgramError::InvalidVaultAuthority.into());
        }
        if destination_account.key != destination {
            return Err(PoolV1ProgramError::InvalidDestinationTokenAccount.into());
        }

        let vault = {
            let data = vault_account.try_borrow_data()?;
            parse_legacy_token_account_v1(&data)?
        };
        let destination_state = {
            let data = destination_account.try_borrow_data()?;
            parse_legacy_token_account_v1(&data)?
        };
        let vault_address_ok = match bump_hints {
            Some(hints) => crate::registry::stored_bump_address_matches(
                &[
                    POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,
                    pool.as_ref(),
                    &[hints.vault_token_account],
                ],
                program_id,
                vault_account.key,
            ),
            None => vault_account.key == &pool_v1_vault_token_account_address(program_id, pool).0,
        };
        if !vault_address_ok {
            return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
        }
        if vault.mint != expected_mint
            || destination_state.mint != expected_mint
            || vault.authority != expected_authority
        {
            return Err(PoolV1ProgramError::InvalidTokenAccount.into());
        }
        if vault.has_delegate
            || vault.is_native
            || vault.delegated_amount != 0
            || vault.has_close_authority
            || destination_state.is_native
        {
            return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
        }

        // Independent reference of the value unit: 10^(decimals - 3) above 3 decimals, else 1; decimals above 18 rejected.
        if mint.decimals > 18 {
            return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
        }
        let amount = u64::from(amount)
            .checked_mul(10u64.pow(u32::from(mint.decimals.saturating_sub(3))))
            .ok_or(PoolV1ProgramError::ArithmeticOverflow)?;
        let vault_after = vault
            .amount
            .checked_sub(amount)
            .ok_or(PoolV1ProgramError::InsufficientVaultFunds)?;
        let destination_after = destination_state
            .amount
            .checked_add(amount)
            .ok_or(PoolV1ProgramError::ArithmeticOverflow)?;
        let mut data = Vec::with_capacity(10);
        data.push(SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT);
        data.extend_from_slice(&amount.to_le_bytes());
        data.push(mint.decimals);
        let instruction = Instruction {
            program_id: LEGACY_SPL_TOKEN_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(*vault_account.key, false),
                AccountMeta::new_readonly(*mint_account.key, false),
                AccountMeta::new(*destination_account.key, false),
                AccountMeta::new_readonly(*vault_authority.key, true),
            ],
            data,
        };
        Ok(LegacyWithdrawalTransferPlanV1 {
            instruction,
            mint: *mint_account.key,
            vault: *vault_account.key,
            destination: *destination_account.key,
            authority: *vault_authority.key,
            amount,
            vault_before: vault.amount,
            vault_after,
            destination_before: destination_state.amount,
            destination_after,
            decimals: mint.decimals,
            authority_bump,
        })
    }

    pub(crate) fn exact_withdrawal_transfer_account_infos_v1<'a>(
        accounts: &[AccountInfo<'a>],
    ) -> Result<[AccountInfo<'a>; 5], ProgramError> {
        let [mint, vault, destination, vault_authority, token_program] =
            exact_five_withdrawal_accounts(accounts)?;
        Ok([
            (*vault).clone(),
            (*mint).clone(),
            (*destination).clone(),
            (*vault_authority).clone(),
            (*token_program).clone(),
        ])
    }

    /// Re-read both balances after the withdrawal CPI.  The Pool state and
    /// nullifier marker are not persisted until this exact delta has authenticated.
    pub(crate) fn validate_exact_withdrawal_delta_v1(
        accounts: &[AccountInfo],
        plan: &LegacyWithdrawalTransferPlanV1,
    ) -> Result<(), ProgramError> {
        let [mint_account, vault_account, destination_account, vault_authority, token_program] =
            exact_five_withdrawal_accounts(accounts)?;
        if mint_account.key != &plan.mint
            || vault_account.key != &plan.vault
            || destination_account.key != &plan.destination
            || vault_authority.key != &plan.authority
            || token_program.key != &LEGACY_SPL_TOKEN_PROGRAM_ID
        {
            return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
        }
        let vault = {
            let data = vault_account.try_borrow_data()?;
            parse_legacy_token_account_v1(&data)?
        };
        let destination = {
            let data = destination_account.try_borrow_data()?;
            parse_legacy_token_account_v1(&data)?
        };
        if vault.mint != plan.mint
            || destination.mint != plan.mint
            || vault.authority != plan.authority
            || vault.amount != plan.vault_after
            || destination.amount != plan.destination_after
        {
            return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
        }
        Ok(())
    }

    /// Re-read balances after CPI and require the exact requested debit/credit.
    /// Any mismatch returns before the Pool state/history bytes are persisted.
    pub(crate) fn validate_exact_deposit_delta_v1(
        accounts: &[AccountInfo],
        plan: &LegacyDepositTransferPlanV1,
    ) -> Result<(), ProgramError> {
        let [mint_account, source_account, source_authority, vault_account, token_program] =
            exact_five_accounts(accounts)?;
        if mint_account.key != &plan.mint
            || source_account.key != &plan.source
            || source_authority.key != &plan.authority
            || vault_account.key != &plan.vault
            || token_program.key != &LEGACY_SPL_TOKEN_PROGRAM_ID
        {
            return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
        }
        let source = {
            let data = source_account.try_borrow_data()?;
            parse_legacy_token_account_v1(&data)?
        };
        let vault = {
            let data = vault_account.try_borrow_data()?;
            parse_legacy_token_account_v1(&data)?
        };
        if source.mint != plan.mint
            || vault.mint != plan.mint
            || source.authority != plan.authority
            || source.amount != plan.source_after
            || vault.amount != plan.vault_after
        {
            return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
        }
        Ok(())
    }

    }

    pub(crate) mod history {
    //! Zero-copy validation and mutation helpers for Pool V1 root pages.

    use aspis_core::field::P;
    use aspis_statement::{
        decode_digest_canonical, encode_digest_canonical,
        pool_v1::{
            root_history_location, POOL_V1_DIGEST_ENCODING_VERSION, POOL_V1_ROOT_HISTORY_CAPACITY,
            POOL_V1_ROOT_HISTORY_CAPACITY_LOG2, POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
            POOL_V1_ROOT_HISTORY_PAGE_MAGIC, POOL_V1_ROOT_HISTORY_PAGE_SEED,
            POOL_V1_ROOT_HISTORY_PAGE_VERSION,
        },
        poseidon2::Digest,
    };
    use solana_program::{account_info::AccountInfo, program_error::ProgramError, pubkey::Pubkey};

    use crate::error::PoolV1ProgramError;

    const PAGE_POOL_OFFSET: usize = 8;
    const PAGE_NUMBER_OFFSET: usize = 40;
    const PAGE_FIRST_SEQUENCE_OFFSET: usize = 48;
    const PAGE_FILLED_OFFSET: usize = 56;
    const PAGE_ROOTS_OFFSET: usize = 64;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct RootPageHeaderV1 {
        pub pool: Pubkey,
        pub page_number: u64,
        pub first_sequence: u64,
        pub filled: u16,
    }

    pub fn pool_v1_root_page_address(
        program_id: &Pubkey,
        pool: &Pubkey,
        page_number: u64,
    ) -> (Pubkey, u8) {
        let page_number_bytes = page_number.to_le_bytes();
        Pubkey::find_program_address(
            &[
                POOL_V1_ROOT_HISTORY_PAGE_SEED,
                pool.as_ref(),
                &page_number_bytes,
            ],
            program_id,
        )
    }

    pub(crate) fn digest_is_canonical(digest: &Digest) -> bool {
        digest.iter().all(|limb| limb.0 < P)
    }

    /// Zero check of a region of a root history page: true iff every byte of
    /// `data` is zero, and true for the empty region. It decides the same
    /// predicate as `data.iter().all(|byte| *byte == 0)`.
    ///
    /// Form: no loop. A non-empty region is all zero iff its first byte is zero
    /// and every byte equals the byte after it, that is, iff the region without
    /// its last byte equals the region without its first byte (slice equality on
    /// two shared borrows of `data`, both of length `len - 1`).
    pub(crate) fn page_bytes_are_zero(data: &[u8]) -> bool {
        data.is_empty() || (data[0] == 0 && data[..data.len() - 1] == data[1..])
    }

    pub(crate) fn require_program_account(
        account: &AccountInfo,
        program_id: &Pubkey,
        writable: bool,
    ) -> Result<(), ProgramError> {
        if account.owner != program_id {
            return Err(ProgramError::IncorrectProgramId);
        }
        if account.executable || account.is_writable != writable {
            return Err(ProgramError::InvalidAccountData);
        }
        Ok(())
    }

    pub(crate) fn require_program_owned(
        account: &AccountInfo,
        program_id: &Pubkey,
    ) -> Result<(), ProgramError> {
        if account.owner != program_id {
            return Err(ProgramError::IncorrectProgramId);
        }
        if account.executable {
            return Err(ProgramError::InvalidAccountData);
        }
        Ok(())
    }

    pub(crate) fn require_root_page_address(
        program_id: &Pubkey,
        pool: &Pubkey,
        page_number: u64,
        account: &AccountInfo,
    ) -> Result<(), ProgramError> {
        let expected = pool_v1_root_page_address(program_id, pool, page_number).0;
        if account.key != &expected {
            return Err(PoolV1ProgramError::InvalidRootPageAddress.into());
        }
        Ok(())
    }

    /// B4: authenticate an existing root page by a caller-supplied bump hint
    /// with one `create_program_address`. Sound for pages that already exist,
    /// because the Pool creates every page at the canonical bump (F6 of the PDA
    /// study); a mismatch is the same `InvalidRootPageAddress` as before.
    pub(crate) fn require_root_page_address_with_bump(
        program_id: &Pubkey,
        pool: &Pubkey,
        page_number: u64,
        bump: u8,
        account: &AccountInfo,
    ) -> Result<(), ProgramError> {
        let page_number_bytes = page_number.to_le_bytes();
        if !crate::registry::stored_bump_address_matches(
            &[
                POOL_V1_ROOT_HISTORY_PAGE_SEED,
                pool.as_ref(),
                &page_number_bytes,
                &[bump],
            ],
            program_id,
            account.key,
        ) {
            return Err(PoolV1ProgramError::InvalidRootPageAddress.into());
        }
        Ok(())
    }

    pub(crate) fn validate_root_page_bytes(
        data: &[u8],
        expected_pool: &Pubkey,
        expected_page_number: u64,
    ) -> Result<RootPageHeaderV1, ProgramError> {
        if data.len() != POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES
            || data[..4] != POOL_V1_ROOT_HISTORY_PAGE_MAGIC
            || data[4] != POOL_V1_ROOT_HISTORY_PAGE_VERSION
            || data[5] != POOL_V1_ROOT_HISTORY_CAPACITY_LOG2
            || data[6] != POOL_V1_DIGEST_ENCODING_VERSION
            || data[7] != 0
            || data[58..64] != [0u8; 6]
        {
            return Err(PoolV1ProgramError::InvalidAccountType.into());
        }
        let pool = Pubkey::new_from_array(
            data[PAGE_POOL_OFFSET..PAGE_NUMBER_OFFSET]
                .try_into()
                .unwrap(),
        );
        let page_number = u64::from_le_bytes(
            data[PAGE_NUMBER_OFFSET..PAGE_FIRST_SEQUENCE_OFFSET]
                .try_into()
                .unwrap(),
        );
        let first_sequence = u64::from_le_bytes(
            data[PAGE_FIRST_SEQUENCE_OFFSET..PAGE_FILLED_OFFSET]
                .try_into()
                .unwrap(),
        );
        let filled = u16::from_le_bytes(data[PAGE_FILLED_OFFSET..58].try_into().unwrap());
        let expected_first = page_number
            .checked_mul(POOL_V1_ROOT_HISTORY_CAPACITY as u64)
            .ok_or(PoolV1ProgramError::ArithmeticOverflow)?;
        if pool != *expected_pool
            || page_number != expected_page_number
            || first_sequence != expected_first
            || usize::from(filled) > POOL_V1_ROOT_HISTORY_CAPACITY
        {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        for slot in 0..usize::from(filled) {
            let start = PAGE_ROOTS_OFFSET + slot * 32;
            decode_digest_canonical(data[start..start + 32].try_into().unwrap())
                .map_err(|_| ProgramError::InvalidAccountData)?;
        }
        let unused_start = PAGE_ROOTS_OFFSET + usize::from(filled) * 32;
        if !page_bytes_are_zero(&data[unused_start..]) {
            return Err(ProgramError::InvalidAccountData);
        }
        Ok(RootPageHeaderV1 {
            pool,
            page_number,
            first_sequence,
            filled,
        })
    }

    /// Audit-only hot decoder for a root page created and exclusively extended by
    /// this Pool release. The ordinary decoder above remains mandatory for
    /// untrusted/migration inputs. This retains the complete header/canonical
    /// current-root checks at the caller; it omits only rescanning prior roots and
    /// untouched zero capacity, which are inductive properties of the Pool's
    /// initialize/append writers.
    #[cfg(feature = "pair-forest-history-page-invariant-audit")]
    pub(crate) fn validate_root_page_bytes_from_program_invariant(
        data: &[u8],
        expected_pool: &Pubkey,
        expected_page_number: u64,
    ) -> Result<RootPageHeaderV1, ProgramError> {
        if data.len() != POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES
            || data[..4] != POOL_V1_ROOT_HISTORY_PAGE_MAGIC
            || data[4] != POOL_V1_ROOT_HISTORY_PAGE_VERSION
            || data[5] != POOL_V1_ROOT_HISTORY_CAPACITY_LOG2
            || data[6] != POOL_V1_DIGEST_ENCODING_VERSION
            || data[7] != 0
            || data[58..64] != [0u8; 6]
        {
            return Err(PoolV1ProgramError::InvalidAccountType.into());
        }
        let pool = Pubkey::new_from_array(
            data[PAGE_POOL_OFFSET..PAGE_NUMBER_OFFSET]
                .try_into()
                .unwrap(),
        );
        let page_number = u64::from_le_bytes(
            data[PAGE_NUMBER_OFFSET..PAGE_FIRST_SEQUENCE_OFFSET]
                .try_into()
                .unwrap(),
        );
        let first_sequence = u64::from_le_bytes(
            data[PAGE_FIRST_SEQUENCE_OFFSET..PAGE_FILLED_OFFSET]
                .try_into()
                .unwrap(),
        );
        let filled = u16::from_le_bytes(data[PAGE_FILLED_OFFSET..58].try_into().unwrap());
        let expected_first = page_number
            .checked_mul(POOL_V1_ROOT_HISTORY_CAPACITY as u64)
            .ok_or(PoolV1ProgramError::ArithmeticOverflow)?;
        if pool != *expected_pool
            || page_number != expected_page_number
            || first_sequence != expected_first
            || usize::from(filled) > POOL_V1_ROOT_HISTORY_CAPACITY
        {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        Ok(RootPageHeaderV1 {
            pool,
            page_number,
            first_sequence,
            filled,
        })
    }

    pub(crate) fn read_retained_root(
        data: &[u8],
        header: RootPageHeaderV1,
        sequence: u64,
    ) -> Result<Digest, ProgramError> {
        let location = root_history_location(sequence);
        if location.page_number != header.page_number || location.slot >= header.filled {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        let start = PAGE_ROOTS_OFFSET + usize::from(location.slot) * 32;
        decode_digest_canonical(data[start..start + 32].try_into().unwrap())
            .map_err(|_| ProgramError::InvalidAccountData)
    }

    pub(crate) fn write_new_page_unchecked(
        data: &mut [u8],
        pool: &Pubkey,
        page_number: u64,
        first_sequence: u64,
        roots: &[Digest],
    ) {
        debug_assert_eq!(data.len(), POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES);
        debug_assert!(roots.len() <= POOL_V1_ROOT_HISTORY_CAPACITY);
        data.fill(0);
        data[..4].copy_from_slice(&POOL_V1_ROOT_HISTORY_PAGE_MAGIC);
        data[4] = POOL_V1_ROOT_HISTORY_PAGE_VERSION;
        data[5] = POOL_V1_ROOT_HISTORY_CAPACITY_LOG2;
        data[6] = POOL_V1_DIGEST_ENCODING_VERSION;
        data[PAGE_POOL_OFFSET..PAGE_NUMBER_OFFSET].copy_from_slice(pool.as_ref());
        data[PAGE_NUMBER_OFFSET..PAGE_FIRST_SEQUENCE_OFFSET]
            .copy_from_slice(&page_number.to_le_bytes());
        data[PAGE_FIRST_SEQUENCE_OFFSET..PAGE_FILLED_OFFSET]
            .copy_from_slice(&first_sequence.to_le_bytes());
        data[PAGE_FILLED_OFFSET..58].copy_from_slice(&(roots.len() as u16).to_le_bytes());
        for (slot, root) in roots.iter().enumerate() {
            let start = PAGE_ROOTS_OFFSET + slot * 32;
            data[start..start + 32].copy_from_slice(&encode_digest_canonical(root));
        }
    }

    pub(crate) fn append_roots_unchecked(data: &mut [u8], header: RootPageHeaderV1, roots: &[Digest]) {
        debug_assert!(usize::from(header.filled) + roots.len() <= POOL_V1_ROOT_HISTORY_CAPACITY);
        for (offset, root) in roots.iter().enumerate() {
            let slot = usize::from(header.filled) + offset;
            let start = PAGE_ROOTS_OFFSET + slot * 32;
            data[start..start + 32].copy_from_slice(&encode_digest_canonical(root));
        }
        let filled = header.filled + roots.len() as u16;
        data[PAGE_FILLED_OFFSET..58].copy_from_slice(&filled.to_le_bytes());
    }

    pub(crate) fn validate_new_page_account(
        program_id: &Pubkey,
        pool: &Pubkey,
        page_number: u64,
        account: &AccountInfo,
    ) -> Result<(), ProgramError> {
        require_program_account(account, program_id, true)?;
        require_root_page_address(program_id, pool, page_number, account)?;
        let data = account.try_borrow_data()?;
        if data.len() != POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES || !page_bytes_are_zero(&data) {
            return Err(ProgramError::InvalidAccountData);
        }
        Ok(())
    }

    #[cfg(all(test, feature = "pair-forest-history-page-invariant-audit"))]
    mod invariant_tests {
        use super::*;
        use aspis_core::field::{M31, P};
        use aspis_statement::pool_v1::root_history::initialize_root_history_page_bytes_v1;
        use std::vec;
        use std::vec::Vec;

        fn root(seed: u32) -> Digest {
            core::array::from_fn(|index| M31(seed + index as u32))
        }

        #[test]
        fn invariant_header_matches_strict_writer_image_and_retains_current_root_teeth() {
            let pool = Pubkey::new_unique();
            let roots = (0..POOL_V1_ROOT_HISTORY_CAPACITY)
                .map(|index| root(100 + index as u32))
                .collect::<Vec<_>>();
            let mut data = vec![0u8; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES];
            initialize_root_history_page_bytes_v1(&mut data, pool.to_bytes(), 0, &roots).unwrap();
            let strict = validate_root_page_bytes(&data, &pool, 0).unwrap();
            let hot = validate_root_page_bytes_from_program_invariant(&data, &pool, 0).unwrap();
            assert_eq!(hot, strict);
            assert_eq!(read_retained_root(&data, hot, 255).unwrap(), roots[255]);

            let current = PAGE_ROOTS_OFFSET + 255 * 32;
            data[current..current + 4].copy_from_slice(&P.to_le_bytes());
            assert_eq!(
                read_retained_root(&data, hot, 255),
                Err(ProgramError::InvalidAccountData)
            );
        }

        #[test]
        fn invariant_decoder_boundary_is_prior_writer_history() {
            let pool = Pubkey::new_unique();
            let roots = [root(200), root(300)];
            let mut data = vec![0u8; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES];
            initialize_root_history_page_bytes_v1(&mut data, pool.to_bytes(), 0, &roots).unwrap();
            let prior = PAGE_ROOTS_OFFSET;
            data[prior..prior + 4].copy_from_slice(&P.to_le_bytes());
            assert!(validate_root_page_bytes(&data, &pool, 0).is_err());
            assert!(validate_root_page_bytes_from_program_invariant(&data, &pool, 0).is_ok());

            data[4] ^= 1;
            assert!(validate_root_page_bytes_from_program_invariant(&data, &pool, 0).is_err());
        }
    }

    }

    pub(crate) mod nullifier {
    //! Canonical Pool V1 nullifier-marker planning.
    //!
    //! This module validates the exact writable marker PDA and distinguishes the
    //! two admissible fresh account forms from an occupied marker. It performs no
    //! System CPI or account write. The entrypoint's atomic spend composition
    //! rechecks the plan after proof verification, creates/allocates if required,
    //! acquires every Pool/history mutable borrow, and only then copies the
    //! prevalidated fixed marker image.

    use aspis_statement::{
        decode_digest_canonical,
        pool_v1::{
            decode_pool_v1_nullifier_marker, encode_pool_v1_nullifier_marker, PoolV1NullifierMarkerV1,
            POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, POOL_V1_NULLIFIER_MARKER_SEED,
        },
    };
    use solana_program::{account_info::AccountInfo, program_error::ProgramError, pubkey::Pubkey};
    use solana_sdk_ids::system_program;

    use crate::error::PoolV1ProgramError;

    /// Exact third seed validation is part of this address API: arbitrary 32 bytes
    /// that do not decode as eight canonical M31 limbs are rejected before PDA
    /// derivation.
    pub fn pool_v1_nullifier_marker_address(
        program_id: &Pubkey,
        pool: &Pubkey,
        canonical_nullifier_encoding: &[u8; 32],
    ) -> Result<(Pubkey, u8), ProgramError> {
        decode_digest_canonical(canonical_nullifier_encoding)
            .map_err(|_| PoolV1ProgramError::InvalidNullifierMarkerAccount)?;
        Ok(Pubkey::find_program_address(
            &[
                POOL_V1_NULLIFIER_MARKER_SEED,
                pool.as_ref(),
                canonical_nullifier_encoding,
            ],
            program_id,
        ))
    }

    /// Domain tag of the pair-forest (R1) marker seed digest (B1, 2026-10-19).
    pub const POOL_V1_PAIR_FOREST_MARKER_SEED_DOMAIN: &[u8; 20] = b"aspis-marker-seed-v1";
    /// Length of the `create_with_seed` seed string (`MAX_SEED_LEN`).
    pub const POOL_V1_PAIR_FOREST_MARKER_SEED_BYTES: usize = 32;

    /// Pack the first 28 bytes (224 bits) of `digest` into 32 seven-bit bytes.
    ///
    /// The 224 bits are read big-endian (most significant bit of `digest[0]`
    /// first) and cut into 32 consecutive 7-bit groups; group `i` becomes
    /// `seed[i]`, so every byte is in `0x00..=0x7f` and the result is valid
    /// UTF-8 (ASCII) of exactly 32 bytes. Bytes `digest[28..32]` are discarded.
    pub fn pack_pool_v1_pair_forest_marker_seed_v1(digest: &[u8; 32]) -> [u8; 32] {
        let mut seed = [0u8; POOL_V1_PAIR_FOREST_MARKER_SEED_BYTES];
        let mut chunk = 0;
        while chunk < 4 {
            let mut word = 0u64;
            let mut byte = 0;
            while byte < 7 {
                word = (word << 8) | u64::from(digest[7 * chunk + byte]);
                byte += 1;
            }
            let mut group = 0;
            while group < 8 {
                seed[8 * chunk + group] = ((word >> (7 * (7 - group))) & 0x7f) as u8;
                group += 1;
            }
            chunk += 1;
        }
        seed
    }

    /// B1 marker seed: 7-bit packing of the first 28 bytes of
    /// `SHA-256("aspis-marker-seed-v1" || pool || canonical nullifier)`.
    pub fn pool_v1_pair_forest_marker_seed_v1(
        pool: &Pubkey,
        canonical_nullifier_encoding: &[u8; 32],
    ) -> [u8; 32] {
        let digest = solana_program::hash::hashv(&[
            POOL_V1_PAIR_FOREST_MARKER_SEED_DOMAIN,
            pool.as_ref(),
            canonical_nullifier_encoding,
        ])
        .to_bytes();
        pack_pool_v1_pair_forest_marker_seed_v1(&digest)
    }

    /// The packed seed as the `&str` the System program's `*_with_seed`
    /// instructions take. Every byte is below 0x80, so this never fails for a
    /// seed produced by [`pack_pool_v1_pair_forest_marker_seed_v1`].
    pub fn pool_v1_pair_forest_marker_seed_str_v1(seed: &[u8; 32]) -> Result<&str, ProgramError> {
        core::str::from_utf8(seed).map_err(|_| PoolV1ProgramError::InvalidNullifierMarkerAddress.into())
    }

    /// Canonical pair-forest (R1) nullifier-marker address (B1).
    ///
    /// `address = create_with_seed(master, seed, program_id)` with
    /// `seed = pool_v1_pair_forest_marker_seed_v1(master, nullifier)`. The base is
    /// the forest master PDA (`["aspis-pair-forest-master-v1", mint]`, bump stored
    /// at master byte 7), which the Pool authenticates by its stored bump and
    /// signs for with `invoke_signed`. There is no bump and no search. Returns the
    /// address and the 32-byte seed. Non-canonical nullifier encodings are
    /// rejected before hashing, as for the legacy PDA marker.
    pub fn pool_v1_pair_forest_nullifier_marker_address(
        program_id: &Pubkey,
        master: &Pubkey,
        canonical_nullifier_encoding: &[u8; 32],
    ) -> Result<(Pubkey, [u8; 32]), ProgramError> {
        decode_digest_canonical(canonical_nullifier_encoding)
            .map_err(|_| PoolV1ProgramError::InvalidNullifierMarkerAccount)?;
        let seed = pool_v1_pair_forest_marker_seed_v1(master, canonical_nullifier_encoding);
        let address = Pubkey::create_with_seed(
            master,
            pool_v1_pair_forest_marker_seed_str_v1(&seed)?,
            program_id,
        )
        .map_err(|_| PoolV1ProgramError::InvalidNullifierMarkerAddress)?;
        Ok((address, seed))
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum NullifierMarkerPreparationV1 {
        /// A data-empty System-owned PDA. Future composition must perform the
        /// reviewed create/allocate/assign sequence with `invoke_signed`.
        CreateOrAllocateSystemOwned,
        /// An exact-size, program-owned, all-zero account ready for the final copy.
        PopulateProgramOwnedZeroed,
    }

    /// Fully validated but unapplied marker plan.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct PlannedNullifierMarkerV1 {
        preparation: NullifierMarkerPreparationV1,
        address_bump: u8,
        marker: PoolV1NullifierMarkerV1,
        encoded_marker: [u8; POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES],
    }

    impl PlannedNullifierMarkerV1 {
        pub(crate) fn preparation(self) -> NullifierMarkerPreparationV1 {
            self.preparation
        }

        pub(crate) fn address_bump(self) -> u8 {
            self.address_bump
        }

        pub(crate) fn marker(self) -> PoolV1NullifierMarkerV1 {
            self.marker
        }

        pub(crate) fn encoded_marker(self) -> [u8; POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES] {
            self.encoded_marker
        }
    }

    /// Plan consumption of one exact canonical nullifier marker without writing.
    ///
    /// A valid occupied marker always returns `NullifierAlreadyConsumed`, even if
    /// its recorded context differs. This prevents a hypothetical PDA collision
    /// or pre-existing valid marker from being overwritten. Nonzero bytes that do
    /// not decode as the exact Pool V1 marker format are malformed and fail
    /// separately.
    pub fn plan_nullifier_marker_consumption_v1(
        program_id: &Pubkey,
        marker_account: &AccountInfo,
        marker: PoolV1NullifierMarkerV1,
    ) -> Result<PlannedNullifierMarkerV1, ProgramError> {
        let encoded_marker = encode_pool_v1_nullifier_marker(&marker)
            .map_err(|_| PoolV1ProgramError::InvalidNullifierMarkerAccount)?;
        let pool = Pubkey::new_from_array(marker.pool);
        let canonical_nullifier = marker.canonical_nullifier_encoding();
        let (expected_address, address_bump) =
            pool_v1_nullifier_marker_address(program_id, &pool, &canonical_nullifier)?;
        if marker_account.key != &expected_address || marker_account.key == &pool {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAddress.into());
        }
        let preparation = classify_nullifier_marker_account_v1(program_id, marker_account)?;
        Ok(PlannedNullifierMarkerV1 {
            preparation,
            address_bump,
            marker,
            encoded_marker,
        })
    }

    /// Privilege, owner and image classification shared by both marker address
    /// schemes. The caller has already authenticated the account key.
    fn classify_nullifier_marker_account_v1(
        program_id: &Pubkey,
        marker_account: &AccountInfo,
    ) -> Result<NullifierMarkerPreparationV1, ProgramError> {
        if marker_account.executable || marker_account.is_signer || !marker_account.is_writable {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
        }
        if marker_account.owner == program_id {
            let data = marker_account.try_borrow_data()?;
            if data.len() != POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES {
                return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
            }
            if data.iter().all(|byte| *byte == 0) {
                Ok(NullifierMarkerPreparationV1::PopulateProgramOwnedZeroed)
            } else if decode_pool_v1_nullifier_marker(&data).is_ok() {
                Err(PoolV1ProgramError::NullifierAlreadyConsumed.into())
            } else {
                Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into())
            }
        } else if marker_account.owner == &system_program::id() && marker_account.data_is_empty() {
            Ok(NullifierMarkerPreparationV1::CreateOrAllocateSystemOwned)
        } else {
            Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into())
        }
    }

    /// Fully validated but unapplied pair-forest (B1) marker plan.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct PlannedPairForestNullifierMarkerV1 {
        preparation: NullifierMarkerPreparationV1,
        seed: [u8; 32],
        encoded_marker: [u8; POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES],
    }

    impl PlannedPairForestNullifierMarkerV1 {
        pub(crate) fn preparation(self) -> NullifierMarkerPreparationV1 {
            self.preparation
        }

        pub(crate) fn seed(&self) -> &[u8; 32] {
            &self.seed
        }

        pub(crate) fn encoded_marker(self) -> [u8; POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES] {
            self.encoded_marker
        }
    }

    /// Plan consumption of the one pair-forest marker of `marker.nullifier`.
    ///
    /// The address is `pool_v1_pair_forest_nullifier_marker_address(program_id,
    /// marker.pool, nullifier)`: one SHA-256 for the seed and one for the address,
    /// no curve test and no bump. Replay detection, the error codes and the image
    /// checks are those of the legacy PDA marker: a valid occupied marker returns
    /// `NullifierAlreadyConsumed`.
    pub fn plan_pair_forest_nullifier_marker_consumption_v1(
        program_id: &Pubkey,
        marker_account: &AccountInfo,
        marker: PoolV1NullifierMarkerV1,
    ) -> Result<PlannedPairForestNullifierMarkerV1, ProgramError> {
        let encoded_marker = encode_pool_v1_nullifier_marker(&marker)
            .map_err(|_| PoolV1ProgramError::InvalidNullifierMarkerAccount)?;
        let pool = Pubkey::new_from_array(marker.pool);
        let (expected_address, seed) = pool_v1_pair_forest_nullifier_marker_address(
            program_id,
            &pool,
            &marker.canonical_nullifier_encoding(),
        )?;
        if marker_account.key != &expected_address || marker_account.key == &pool {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAddress.into());
        }
        let preparation = classify_nullifier_marker_account_v1(program_id, marker_account)?;
        Ok(PlannedPairForestNullifierMarkerV1 {
            preparation,
            seed,
            encoded_marker,
        })
    }

    /// Re-classify the already address-authenticated marker after the System
    /// CPI. The key cannot change, so no address is derived again.
    pub(crate) fn recheck_pair_forest_nullifier_marker_v1(
        program_id: &Pubkey,
        marker_account: &AccountInfo,
    ) -> Result<NullifierMarkerPreparationV1, ProgramError> {
        classify_nullifier_marker_account_v1(program_id, marker_account)
    }

    }

    pub(crate) mod deposit_transport {
    //! Shared pair-forest deposit wire helpers; no standalone ASDI entrypoint.

    use aspis_core::field::P;
    use aspis_statement::{
        decode_digest_canonical, encode_digest_canonical,
        pool_v1::POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES,
        VALUE_LIMIT,
    };

    use crate::deposit::DepositRequestV1;

    pub const POOL_V1_DEPOSIT_INSTRUCTION_MAGIC: [u8; 4] = *b"ASDI";
    pub const POOL_V1_DEPOSIT_INSTRUCTION_VERSION: u8 = 1;
    pub const POOL_V1_DEPOSIT_INSTRUCTION_HEADER_BYTES: usize = 80;
    pub const POOL_V1_DEPOSIT_INSTRUCTION_MAX_BYTES: usize =
        match POOL_V1_DEPOSIT_INSTRUCTION_HEADER_BYTES
            .checked_add(POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES)
        {
            Some(length) => length,
            None => panic!("Pool V1 deposit instruction size overflow"),
        };

    const INSTRUCTION_OWNER_KEY_OFFSET: usize = 8;
    const INSTRUCTION_AMOUNT_OFFSET: usize = 40;
    const INSTRUCTION_SALT_OFFSET: usize = 48;
    const INSTRUCTION_PAYLOAD_OFFSET: usize = POOL_V1_DEPOSIT_INSTRUCTION_HEADER_BYTES;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum DepositInstructionFormatErrorV1 {
        WrongLength,
        WrongMagic,
        WrongVersion,
        NonZeroReserved,
        InvalidAmount,
        InvalidPayloadLength,
        NonCanonicalDigest,
    }

    /// Fixed-capacity canonical instruction image. Only [`Self::as_bytes`] is part
    /// of the wire; unused capacity is never serialized.
    pub struct DepositInstructionDataV1 {
        bytes: [u8; POOL_V1_DEPOSIT_INSTRUCTION_MAX_BYTES],
        length: usize,
    }

    impl DepositInstructionDataV1 {
        pub fn as_bytes(&self) -> &[u8] {
            &self.bytes[..self.length]
        }
    }

    fn digest_is_canonical(digest: &aspis_statement::Digest) -> bool {
        digest.iter().all(|limb| limb.0 < P)
    }

    /// Encode the only accepted V1 deposit instruction image.
    ///
    /// ```text
    /// 0..4    magic ASDI
    /// 4       version 1
    /// 5       flags 0
    /// 6..8    encrypted payload length u16 LE
    /// 8..40   owner-key digest (canonical LE M31 limbs)
    /// 40..44  amount u32 LE
    /// 44..48  zero reserved
    /// 48..80  salt digest (canonical LE M31 limbs)
    /// 80..N   exact opaque encrypted-note payload
    /// ```
    pub fn encode_deposit_instruction_v1(
        request: &DepositRequestV1<'_>,
    ) -> Result<DepositInstructionDataV1, DepositInstructionFormatErrorV1> {
        if request.amount == 0 || request.amount >= VALUE_LIMIT {
            return Err(DepositInstructionFormatErrorV1::InvalidAmount);
        }
        if request.encrypted_note_payload.len() > POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES {
            return Err(DepositInstructionFormatErrorV1::InvalidPayloadLength);
        }
        if !digest_is_canonical(&request.owner_key) || !digest_is_canonical(&request.salt) {
            return Err(DepositInstructionFormatErrorV1::NonCanonicalDigest);
        }

        let length = INSTRUCTION_PAYLOAD_OFFSET
            .checked_add(request.encrypted_note_payload.len())
            .ok_or(DepositInstructionFormatErrorV1::WrongLength)?;
        let payload_length = u16::try_from(request.encrypted_note_payload.len())
            .map_err(|_| DepositInstructionFormatErrorV1::InvalidPayloadLength)?;
        let mut bytes = [0u8; POOL_V1_DEPOSIT_INSTRUCTION_MAX_BYTES];
        bytes[..4].copy_from_slice(&POOL_V1_DEPOSIT_INSTRUCTION_MAGIC);
        bytes[4] = POOL_V1_DEPOSIT_INSTRUCTION_VERSION;
        bytes[6..8].copy_from_slice(&payload_length.to_le_bytes());
        bytes[INSTRUCTION_OWNER_KEY_OFFSET..INSTRUCTION_AMOUNT_OFFSET]
            .copy_from_slice(&encode_digest_canonical(&request.owner_key));
        bytes[INSTRUCTION_AMOUNT_OFFSET..44].copy_from_slice(&request.amount.to_le_bytes());
        bytes[INSTRUCTION_SALT_OFFSET..INSTRUCTION_PAYLOAD_OFFSET]
            .copy_from_slice(&encode_digest_canonical(&request.salt));
        bytes[INSTRUCTION_PAYLOAD_OFFSET..length].copy_from_slice(request.encrypted_note_payload);
        Ok(DepositInstructionDataV1 { bytes, length })
    }

    /// Crate-private strict decoder shared by versioned Pool deposit transports.
    /// Only the four-byte domain separator varies; the remaining frozen request
    /// grammar is byte-identical.
    pub(crate) fn decode_deposit_instruction_with_magic_v1(
        bytes: &[u8],
        expected_magic: [u8; 4],
    ) -> Result<DepositRequestV1<'_>, DepositInstructionFormatErrorV1> {
        if bytes.len() < POOL_V1_DEPOSIT_INSTRUCTION_HEADER_BYTES
            || bytes.len() > POOL_V1_DEPOSIT_INSTRUCTION_MAX_BYTES
        {
            return Err(DepositInstructionFormatErrorV1::WrongLength);
        }
        if bytes[..4] != expected_magic {
            return Err(DepositInstructionFormatErrorV1::WrongMagic);
        }
        if bytes[4] != POOL_V1_DEPOSIT_INSTRUCTION_VERSION {
            return Err(DepositInstructionFormatErrorV1::WrongVersion);
        }
        if bytes[5] != 0 || bytes[44..48] != [0u8; 4] {
            return Err(DepositInstructionFormatErrorV1::NonZeroReserved);
        }

        let declared_payload_length = usize::from(u16::from_le_bytes(
            bytes[6..8]
                .try_into()
                .map_err(|_| DepositInstructionFormatErrorV1::WrongLength)?,
        ));
        if declared_payload_length > POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES {
            return Err(DepositInstructionFormatErrorV1::InvalidPayloadLength);
        }
        let expected_length = INSTRUCTION_PAYLOAD_OFFSET
            .checked_add(declared_payload_length)
            .ok_or(DepositInstructionFormatErrorV1::WrongLength)?;
        if bytes.len() != expected_length {
            return Err(DepositInstructionFormatErrorV1::WrongLength);
        }

        let owner_key_bytes: &[u8; 32] = bytes[INSTRUCTION_OWNER_KEY_OFFSET..INSTRUCTION_AMOUNT_OFFSET]
            .try_into()
            .map_err(|_| DepositInstructionFormatErrorV1::WrongLength)?;
        let salt_bytes: &[u8; 32] = bytes[INSTRUCTION_SALT_OFFSET..INSTRUCTION_PAYLOAD_OFFSET]
            .try_into()
            .map_err(|_| DepositInstructionFormatErrorV1::WrongLength)?;
        let owner_key = decode_digest_canonical(owner_key_bytes)
            .map_err(|_| DepositInstructionFormatErrorV1::NonCanonicalDigest)?;
        let salt = decode_digest_canonical(salt_bytes)
            .map_err(|_| DepositInstructionFormatErrorV1::NonCanonicalDigest)?;
        let amount = u32::from_le_bytes(
            bytes[INSTRUCTION_AMOUNT_OFFSET..44]
                .try_into()
                .map_err(|_| DepositInstructionFormatErrorV1::WrongLength)?,
        );
        if amount == 0 || amount >= VALUE_LIMIT {
            return Err(DepositInstructionFormatErrorV1::InvalidAmount);
        }

        Ok(DepositRequestV1 {
            owner_key,
            amount,
            salt,
            encrypted_note_payload: &bytes[INSTRUCTION_PAYLOAD_OFFSET..],
        })
    }

    }

    pub(crate) mod pair_forest_dispatch {
    //! Compact selected-verifier dispatch for the inactive eight-lane terminal.
    //!
    //! ASQ8 deliberately carries only registry identity, the Pool program id and
    //! the 216-byte payment public input.  The verifier reconstructs the exact
    //! ASF8 statement from the canonical read-only master/checkpoint/lane account
    //! bytes and the proof-carried candidate afterstate, then returns exact ASR8.

    extern crate alloc;

    use alloc::{boxed::Box, vec, vec::Vec};

    use aspis_statement::pool_v1::{
        decode_pool_v1_pair_forest_terminal_result_v1, encode_pool_v1_pair_forest_terminal_request_v1,
        encode_pool_v1_pair_forest_terminal_result_v1, PoolV1PairForestTerminalRequestV1,
        PoolV1PairForestTerminalResultV1, POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES,
        POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
    };
    use solana_program::{
        account_info::AccountInfo,
        entrypoint::ProgramResult,
        instruction::{AccountMeta, Instruction},
        program,
        program_error::ProgramError,
        pubkey::Pubkey,
    };
    use solana_sdk_ids::{bpf_loader, bpf_loader_upgradeable, loader_v4};

    #[cfg(not(feature = "r1-split-checkpoint"))]
    use crate::pair_dispatch::derive_pair_verifier_account_claim_v1;
    use crate::{
        error::PoolV1ProgramError,
        registry::{authenticate_verifier_selection_v1, VerifierSelectionV1},
    };

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct AuthenticatedPairForestResultV1 {
        value: Box<PoolV1PairForestTerminalResultV1>,
        exact_bytes: Box<[u8]>,
    }

    impl AuthenticatedPairForestResultV1 {
        pub(crate) fn value(&self) -> &PoolV1PairForestTerminalResultV1 {
            &self.value
        }

        pub(crate) fn exact_bytes(&self) -> &[u8] {
            &self.exact_bytes
        }

        #[cfg(test)]
        pub(crate) fn for_test(value: PoolV1PairForestTerminalResultV1) -> Self {
            let exact_bytes =
                aspis_statement::pool_v1::encode_pool_v1_pair_forest_terminal_result_v1(&value)
                    .expect("test result must be canonical")
                    .to_vec()
                    .into_boxed_slice();
            Self {
                value: Box::new(value),
                exact_bytes,
            }
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct PlannedPairForestDispatchV1 {
        selected_verifier: Pubkey,
        request_bytes: Vec<u8>,
    }

    fn supported_loader(owner: &Pubkey) -> bool {
        owner == &bpf_loader::id()
            || owner == &bpf_loader_upgradeable::id()
            || owner == &loader_v4::id()
    }

    fn require_verifier_program(account: &AccountInfo<'_>, selected: &Pubkey) -> ProgramResult {
        if account.key != selected
            || !account.executable
            || account.is_signer
            || account.is_writable
            || !supported_loader(account.owner)
        {
            return Err(PoolV1ProgramError::InvalidVerifierProgramAccount.into());
        }
        Ok(())
    }

    /// R1 buffer ownership does not authenticate the selected verifier. Registry
    /// selection still does that; only its separate checkpoint must be owned by it.
    fn proof_transport_verifier(
        verifier_program: &AccountInfo<'_>,
        proof: &AccountInfo<'_>,
        verifier_checkpoint: Option<&AccountInfo<'_>>,
    ) -> Result<Pubkey, ProgramError> {
        #[cfg(feature = "r1-split-checkpoint")]
        {
            let checkpoint = verifier_checkpoint.ok_or(ProgramError::NotEnoughAccountKeys)?;
            if proof.key == verifier_program.key
                || proof.executable
                || proof.is_signer
                || proof.is_writable
                || checkpoint.owner != verifier_program.key
                || checkpoint.executable
                || checkpoint.is_signer
                || checkpoint.is_writable
                || checkpoint.key == proof.key
                || checkpoint.key == verifier_program.key
            {
                return Err(PoolV1ProgramError::InvalidVerifierProofAccount.into());
            }
            // The verifier checks the exact checkpoint size and authenticated bytes.
            Ok(*verifier_program.key)
        }
        #[cfg(not(feature = "r1-split-checkpoint"))]
        {
            if verifier_checkpoint.is_some() {
                return Err(ProgramError::InvalidArgument);
            }
            let claim = derive_pair_verifier_account_claim_v1(verifier_program, proof)?;
            Ok(Pubkey::new_from_array(claim.verifier_program))
        }
    }

    fn require_checkpoint_distinct(
        verifier_checkpoint: Option<&AccountInfo<'_>>,
        master: &AccountInfo<'_>,
        forest_checkpoint: &AccountInfo<'_>,
        lane: &AccountInfo<'_>,
        registry_accounts: &[AccountInfo<'_>],
    ) -> ProgramResult {
        if let Some(checkpoint) = verifier_checkpoint {
            if [master.key, forest_checkpoint.key, lane.key].contains(&checkpoint.key)
                || registry_accounts
                    .iter()
                    .any(|account| account.key == checkpoint.key)
            {
                return Err(ProgramError::InvalidArgument);
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn plan_pair_forest_terminal_dispatch_v1(
        pool_program: &Pubkey,
        master: &AccountInfo<'_>,
        checkpoint: &AccountInfo<'_>,
        lane: &AccountInfo<'_>,
        policy: &aspis_statement::pool_v1::VerifierPolicyV1,
        registry_accounts: &[AccountInfo<'_>],
        verifier_program: &AccountInfo<'_>,
        proof: &AccountInfo<'_>,
        verifier_checkpoint: Option<&AccountInfo<'_>>,
        request: &PoolV1PairForestTerminalRequestV1,
        current_slot: u64,
    ) -> Result<PlannedPairForestDispatchV1, ProgramError> {
        let request_bytes = encode_pool_v1_pair_forest_terminal_request_v1(request)
            .map_err(|_| ProgramError::InvalidInstructionData)?
            .to_vec();
        plan_pair_forest_terminal_dispatch_with_bytes_v1(
            pool_program,
            master,
            checkpoint,
            lane,
            policy,
            registry_accounts,
            verifier_program,
            proof,
            verifier_checkpoint,
            request,
            current_slot,
            request_bytes,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn plan_pair_forest_terminal_dispatch_with_bytes_v1(
        pool_program: &Pubkey,
        master: &AccountInfo<'_>,
        checkpoint: &AccountInfo<'_>,
        lane: &AccountInfo<'_>,
        policy: &aspis_statement::pool_v1::VerifierPolicyV1,
        registry_accounts: &[AccountInfo<'_>],
        verifier_program: &AccountInfo<'_>,
        proof: &AccountInfo<'_>,
        verifier_checkpoint: Option<&AccountInfo<'_>>,
        request: &PoolV1PairForestTerminalRequestV1,
        current_slot: u64,
        request_bytes: Vec<u8>,
    ) -> Result<PlannedPairForestDispatchV1, ProgramError> {
        if request.pool_program != pool_program.to_bytes() {
            return Err(PoolV1ProgramError::VerifierDispatchIdentityMismatch.into());
        }
        let selected = proof_transport_verifier(verifier_program, proof, verifier_checkpoint)?;
        require_verifier_program(verifier_program, &selected)?;
        require_checkpoint_distinct(
            verifier_checkpoint,
            master,
            checkpoint,
            lane,
            registry_accounts,
        )?;
        let authenticated = authenticate_verifier_selection_v1(
            master.key,
            policy,
            registry_accounts,
            VerifierSelectionV1 {
                verifier_program: selected.to_bytes(),
                profile_binding: request.verifier_profile,
                release_binding: request.verifier_release,
                statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
            },
            current_slot,
        )?;
        if !authenticated.matches_verifier_owner(verifier_program.owner) {
            return Err(PoolV1ProgramError::InvalidVerifierProgramAccount.into());
        }
        if !authenticated.matches(
            master.key.to_bytes(),
            selected.to_bytes(),
            request.verifier_profile,
            request.verifier_release,
            POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        ) {
            return Err(PoolV1ProgramError::VerifierSelectionMismatch.into());
        }
        let account_keys = [proof.key, master.key, checkpoint.key, lane.key];
        for (index, key) in account_keys.iter().enumerate() {
            if account_keys[..index].iter().any(|previous| previous == key) {
                return Err(ProgramError::InvalidArgument);
            }
        }
        if master.owner != pool_program
            || master.executable
            || master.is_signer
            || checkpoint.owner != pool_program
            || checkpoint.executable
            || checkpoint.is_signer
            || lane.owner != pool_program
            || lane.executable
            || lane.is_signer
        {
            return Err(ProgramError::InvalidAccountData);
        }
        Ok(PlannedPairForestDispatchV1 {
            selected_verifier: selected,
            request_bytes,
        })
    }

    trait PairForestVerifierRuntimeV1 {
        fn clear_return_data(&mut self);
        fn invoke(
            &mut self,
            instruction: &Instruction,
            account_infos: &[AccountInfo<'_>],
        ) -> ProgramResult;
        fn get_return_data(&mut self) -> Option<(Pubkey, Vec<u8>)>;
    }

    struct SolanaPairForestVerifierRuntimeV1;

    impl PairForestVerifierRuntimeV1 for SolanaPairForestVerifierRuntimeV1 {
        fn clear_return_data(&mut self) {
            program::set_return_data(&[]);
        }

        fn invoke(
            &mut self,
            instruction: &Instruction,
            account_infos: &[AccountInfo<'_>],
        ) -> ProgramResult {
            program::invoke(instruction, account_infos)
        }

        fn get_return_data(&mut self) -> Option<(Pubkey, Vec<u8>)> {
            program::get_return_data()
        }
    }

    fn invoke_pair_forest_terminal_with_runtime_v1<'info, R: PairForestVerifierRuntimeV1>(
        plan: PlannedPairForestDispatchV1,
        proof: &AccountInfo<'info>,
        master: &AccountInfo<'info>,
        checkpoint: &AccountInfo<'info>,
        lane: &AccountInfo<'info>,
        registry_accounts: &[AccountInfo<'info>],
        verifier_program: &AccountInfo<'info>,
        verifier_checkpoint: Option<&AccountInfo<'info>>,
        runtime: &mut R,
    ) -> Result<AuthenticatedPairForestResultV1, ProgramError> {
        require_verifier_program(verifier_program, &plan.selected_verifier)?;
        #[cfg(feature = "r1-split-checkpoint")]
        proof_transport_verifier(verifier_program, proof, verifier_checkpoint)?;
        #[cfg(not(feature = "r1-split-checkpoint"))]
        {
            if proof.owner != &plan.selected_verifier || proof.is_writable || proof.is_signer {
                return Err(PoolV1ProgramError::InvalidVerifierProofAccount.into());
            }
            if verifier_checkpoint.is_some() {
                return Err(ProgramError::InvalidArgument);
            }
        }
        require_checkpoint_distinct(
            verifier_checkpoint,
            master,
            checkpoint,
            lane,
            registry_accounts,
        )?;
        #[cfg(feature = "pair-forest-verifier-lane-invariant-audit")]
        let [registry, entry] = registry_accounts
        else {
            return Err(if registry_accounts.len() < 2 {
                ProgramError::NotEnoughAccountKeys
            } else {
                ProgramError::InvalidArgument
            });
        };
        #[cfg(feature = "pair-forest-verifier-lane-invariant-audit")]
        let mut cpi_accounts = vec![
            AccountMeta::new_readonly(*proof.key, false),
            AccountMeta::new_readonly(*master.key, false),
            AccountMeta::new_readonly(*checkpoint.key, false),
            AccountMeta::new_readonly(*lane.key, false),
            AccountMeta::new_readonly(*registry.key, false),
            AccountMeta::new_readonly(*entry.key, false),
        ];
        #[cfg(not(feature = "pair-forest-verifier-lane-invariant-audit"))]
        let mut cpi_accounts = vec![
            AccountMeta::new_readonly(*proof.key, false),
            AccountMeta::new_readonly(*master.key, false),
            AccountMeta::new_readonly(*checkpoint.key, false),
            AccountMeta::new_readonly(*lane.key, false),
        ];
        if let Some(checkpoint) = verifier_checkpoint {
            cpi_accounts.push(AccountMeta::new_readonly(*checkpoint.key, false));
        }
        let instruction = Instruction {
            program_id: plan.selected_verifier,
            accounts: cpi_accounts,
            data: plan.request_bytes,
        };
        #[cfg(feature = "pair-forest-verifier-lane-invariant-audit")]
        let mut infos = vec![
            proof.clone(),
            master.clone(),
            checkpoint.clone(),
            lane.clone(),
            registry.clone(),
            entry.clone(),
            verifier_program.clone(),
        ];
        #[cfg(not(feature = "pair-forest-verifier-lane-invariant-audit"))]
        let mut infos = vec![
            proof.clone(),
            master.clone(),
            checkpoint.clone(),
            lane.clone(),
            verifier_program.clone(),
        ];
        if let Some(checkpoint) = verifier_checkpoint {
            infos.insert(infos.len() - 1, checkpoint.clone());
        }
        runtime.clear_return_data();
        runtime.invoke(&instruction, &infos)?;
        let (returned_program, returned_data) = runtime
            .get_return_data()
            .ok_or(PoolV1ProgramError::MissingVerifierReturnData)?;
        if returned_program != plan.selected_verifier {
            return Err(PoolV1ProgramError::InvalidVerifierReturnProgram.into());
        }
        if returned_data.len() != POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES {
            return Err(PoolV1ProgramError::InvalidVerifierReturnData.into());
        }
        let result = decode_pool_v1_pair_forest_terminal_result_v1(&returned_data)
            .map_err(|_| PoolV1ProgramError::InvalidVerifierReturnData)?;
        Ok(AuthenticatedPairForestResultV1 {
            value: Box::new(result),
            exact_bytes: returned_data.into_boxed_slice(),
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn dispatch_pair_forest_terminal_readonly_v1<'info>(
        pool_program: &Pubkey,
        master: &AccountInfo<'info>,
        checkpoint: &AccountInfo<'info>,
        lane: &AccountInfo<'info>,
        policy: &aspis_statement::pool_v1::VerifierPolicyV1,
        registry_accounts: &[AccountInfo<'info>],
        verifier_program: &AccountInfo<'info>,
        proof: &AccountInfo<'info>,
        verifier_checkpoint: Option<&AccountInfo<'info>>,
        request: &PoolV1PairForestTerminalRequestV1,
        current_slot: u64,
    ) -> Result<AuthenticatedPairForestResultV1, ProgramError> {
        let plan = plan_pair_forest_terminal_dispatch_v1(
            pool_program,
            master,
            checkpoint,
            lane,
            policy,
            registry_accounts,
            verifier_program,
            proof,
            verifier_checkpoint,
            request,
            current_slot,
        )?;
        let mut runtime = SolanaPairForestVerifierRuntimeV1;
        invoke_pair_forest_terminal_with_runtime_v1(
            plan,
            proof,
            master,
            checkpoint,
            lane,
            registry_accounts,
            verifier_program,
            verifier_checkpoint,
            &mut runtime,
        )
    }

    /// Audit-only full-statement CPI transport. Registry/profile/release and all
    /// account checks are identical to ASQ8; only the exact verifier instruction
    /// bytes differ.
    #[cfg(feature = "pair-forest-full-asf8-audit")]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn dispatch_pair_forest_terminal_full_asf8_readonly_v1<'info>(
        pool_program: &Pubkey,
        master: &AccountInfo<'info>,
        checkpoint: &AccountInfo<'info>,
        lane: &AccountInfo<'info>,
        policy: &aspis_statement::pool_v1::VerifierPolicyV1,
        registry_accounts: &[AccountInfo<'info>],
        verifier_program: &AccountInfo<'info>,
        proof: &AccountInfo<'info>,
        verifier_checkpoint: Option<&AccountInfo<'info>>,
        request: &PoolV1PairForestTerminalRequestV1,
        current_slot: u64,
        statement_bytes: &[u8],
    ) -> Result<AuthenticatedPairForestResultV1, ProgramError> {
        if statement_bytes.len()
            != aspis_statement::pool_v1::POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES
            || !statement_bytes
                .starts_with(&aspis_statement::pool_v1::POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_MAGIC)
        {
            return Err(ProgramError::InvalidInstructionData);
        }
        let plan = plan_pair_forest_terminal_dispatch_with_bytes_v1(
            pool_program,
            master,
            checkpoint,
            lane,
            policy,
            registry_accounts,
            verifier_program,
            proof,
            verifier_checkpoint,
            request,
            current_slot,
            statement_bytes.to_vec(),
        )?;
        let mut runtime = SolanaPairForestVerifierRuntimeV1;
        invoke_pair_forest_terminal_with_runtime_v1(
            plan,
            proof,
            master,
            checkpoint,
            lane,
            registry_accounts,
            verifier_program,
            verifier_checkpoint,
            &mut runtime,
        )
    }

    }

    pub(crate) mod pair_forest {
    //! Production-inactive Solana account plumbing for the eight-lane pair forest.
    //!
    //! This module is compiled only under the explicit
    //! `pair-forest-account-evidence` feature. It defines exact initialization and
    //! permissionless checkpoint instructions plus a vault-backed deterministic
    //! lane deposit and a compact one-terminal spend caller. The spend caller is
    //! still inactive by default and requires a separately reviewed selected
    //! verifier ASQ8 handler. The checkpoint reads all eight lane PDAs in one
    //! invocation and computes the seven frozen Pool Poseidon parents internally.

    extern crate alloc;

    use alloc::{boxed::Box, vec::Vec};
    use aspis_core::field::M31;

    use aspis_statement::{
        decode_digest_canonical, encode_digest_canonical,
        pool_v1::{
            decode_pool_v1_pair_forest_checkpoint_v1, decode_pool_v1_pair_forest_lane_state_v1,
            decode_pool_v1_pair_forest_master_v1, decode_pool_v1_pair_forest_terminal_request_v1,
            decode_pool_v1_pair_forest_terminal_statement_v1, encode_pool_v1_pair_forest_checkpoint_v1,
            encode_pool_v1_pair_forest_lane_state_v1, encode_pool_v1_pair_forest_master_v1,
            encode_pool_v1_pair_forest_terminal_request_v1,
            encode_pool_v1_pair_forest_terminal_result_v1, plan_pool_v1_pair_forest_checkpoint_v1,
            pool_v1_note_commitment, pool_v1_pair_forest_deposit_lane_v1, pool_v1_tree_parent,
            root_history_location, validate_pool_v1_pair_forest_terminal_result_against_statement_v1,
            AppendOneV1, IncrementalMerkleTreeV1, PoolIdentityV1, PoolV1NullifierMarkerV1,
            PoolV1PairForestCheckpointV1, PoolV1PairForestLaneStateV1, PoolV1PairForestMasterV1,
            PoolV1PairForestTerminalCommonV1, PoolV1PairForestTerminalPaymentV1,
            PoolV1PairForestTerminalRequestV1, PoolV1PairForestTerminalStatementV1,
            PoolV1PairLeafWitnessV1, POOL_V1_DIGEST_ENCODING_VERSION, POOL_V1_PAIR_CAPACITY,
            POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
            POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_LANE_COUNT,
            POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES, POOL_V1_PAIR_FOREST_LANE_MAGIC,
            POOL_V1_PAIR_FOREST_LANE_VERSION, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
            POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES, POOL_V1_PAIR_TREE_DEPTH,
            POOL_V1_ROOT_HISTORY_CAPACITY, POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
            POOL_V1_ROOT_HISTORY_PAGE_SEED, POOL_V1_TREE_HASH_VERSION, POOL_V1_TREE_STATE_MAGIC,
            POOL_V1_TREE_STATE_VERSION,
        },
        poseidon2::Digest,
    };
    use solana_program::{
        account_info::AccountInfo, entrypoint::ProgramResult, program_error::ProgramError,
        pubkey::Pubkey, rent::Rent,
    };

    use crate::{deposit::DepositRequestV1, empty_roots::POOL_V1_PAIR_EMPTY_ROOTS, error::PoolV1ProgramError, instruction::{
            decode_initialize_instruction_v1, encode_initialize_instruction_v1,
            PoolInstructionFormatErrorV1, POOL_V1_INITIALIZE_INSTRUCTION_BYTES,
            POOL_V1_INITIALIZE_INSTRUCTION_MAGIC, POOL_V1_INSTRUCTION_VERSION,
        }, state::PoolInitializationV1};
    use super::{deposit_transport::{
            decode_deposit_instruction_with_magic_v1, encode_deposit_instruction_v1,
            DepositInstructionFormatErrorV1,
        }, history::{
            append_roots_unchecked, pool_v1_root_page_address, read_retained_root,
            require_program_account, validate_root_page_bytes, write_new_page_unchecked,
            RootPageHeaderV1,
        }, nullifier::plan_pair_forest_nullifier_marker_consumption_v1, pair_forest_dispatch::{
            dispatch_pair_forest_terminal_readonly_v1, AuthenticatedPairForestResultV1,
        }, processor::{
            create_or_allocate_pda, create_pair_forest_nullifier_marker_if_needed_v1,
            initialize_vault_account,
            plan_fresh_program_pda, plan_vault_initialization, require_payer_and_system_program,
            require_token_program_account, require_unique_accounts, FreshPdaPreparationV1,
            PoolCpiRuntimeV1,
        }, vault::{
            exact_transfer_account_infos_v1, exact_withdrawal_transfer_account_infos_v1,
            parse_legacy_mint_v1, plan_legacy_deposit_transfer_from_identity_v1,
            plan_legacy_withdrawal_transfer_from_identity_v1, validate_exact_deposit_delta_v1,
            validate_exact_withdrawal_delta_v1, LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES,
            LEGACY_SPL_TOKEN_PROGRAM_ID, POOL_V1_VAULT_AUTHORITY_SEED, VaultBumpHintsV1,
        }};

    pub const POOL_V1_PAIR_FOREST_MASTER_SEED: &[u8] = b"aspis-pair-forest-master-v1";
    pub const POOL_V1_PAIR_FOREST_LANE_SEED: &[u8] = b"aspis-pair-forest-lane-v1";
    pub const POOL_V1_PAIR_FOREST_CHECKPOINT_SEED: &[u8] = b"aspis-pair-forest-checkpoint-v1";

    pub const POOL_V1_PAIR_FOREST_INITIALIZE_INSTRUCTION_MAGIC: [u8; 4] = *b"AS8I";
    pub const POOL_V1_PAIR_FOREST_CHECKPOINT_INSTRUCTION_MAGIC: [u8; 4] = *b"AS8C";
    pub const POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC: [u8; 4] = *b"AS8D";
    pub const POOL_V1_PAIR_FOREST_CHECKPOINT_INSTRUCTION_BYTES: usize = 8;
    pub const POOL_V1_PAIR_FOREST_INITIALIZE_ACCOUNT_COUNT: usize = 14;
    pub const POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_COUNT: usize = 12;

    /// B4 bump hints appended to the terminal (ASQ8 / audit ASF8) instruction
    /// data: `[current_page, next_page, vault_authority, vault_token_account]`.
    ///
    /// The Pool instruction data is `request || hints`; the verifier still
    /// receives only the re-encoded request (or, on the ASF8 audit route, the
    /// exact statement without the suffix). `current_page` authenticates the
    /// lane's current root page (page 0 in genesis mode); `next_page` the zeroed
    /// next page on rollover; the two vault bytes the withdrawal custody PDAs.
    /// Each is checked with one `create_program_address`; a byte the route does
    /// not use (next page without rollover, vault bytes on a transfer) must be
    /// zero. Bump 0 is never a canonical bump (`find_program_address` stops at 1),
    /// so zero is unambiguous.
    pub const POOL_V1_PAIR_FOREST_TERMINAL_BUMP_HINT_BYTES: usize = 4;

    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub struct PoolV1PairForestTerminalBumpHintsV1 {
        pub current_page: u8,
        pub next_page: u8,
        pub vault_authority: u8,
        pub vault_token_account: u8,
    }

    impl PoolV1PairForestTerminalBumpHintsV1 {
        pub fn encode(self) -> [u8; POOL_V1_PAIR_FOREST_TERMINAL_BUMP_HINT_BYTES] {
            [
                self.current_page,
                self.next_page,
                self.vault_authority,
                self.vault_token_account,
            ]
        }

        fn vault(self) -> VaultBumpHintsV1 {
            VaultBumpHintsV1 {
                vault_authority: self.vault_authority,
                vault_token_account: self.vault_token_account,
            }
        }
    }

    /// Split `body || hints`. The body keeps its own exact-length decoder.
    pub fn split_pair_forest_terminal_bump_hints_v1(
        instruction_data: &[u8],
    ) -> Result<(&[u8], PoolV1PairForestTerminalBumpHintsV1), ProgramError> {
        let split = instruction_data
            .len()
            .checked_sub(POOL_V1_PAIR_FOREST_TERMINAL_BUMP_HINT_BYTES)
            .ok_or(ProgramError::InvalidInstructionData)?;
        let (body, hints) = instruction_data.split_at(split);
        Ok((
            body,
            PoolV1PairForestTerminalBumpHintsV1 {
                current_page: hints[0],
                next_page: hints[1],
                vault_authority: hints[2],
                vault_token_account: hints[3],
            },
        ))
    }

    /// Client-side derivation of the canonical hints for one terminal spend on a
    /// lane whose tree holds `next_leaf_index` leaves. Off chain only: it runs the
    /// canonical searches that the Pool no longer performs.
    #[cfg(not(target_os = "solana"))]
    pub fn pool_v1_pair_forest_terminal_bump_hints_v1(
        program_id: &Pubkey,
        master: &Pubkey,
        lane: &Pubkey,
        next_leaf_index: u64,
        withdrawal: bool,
    ) -> PoolV1PairForestTerminalBumpHintsV1 {
        let current = root_history_location(next_leaf_index);
        let next = root_history_location(next_leaf_index + 1);
        let current_page = pool_v1_root_page_address(program_id, lane, current.page_number).1;
        let next_page = if current.page_number == next.page_number {
            0
        } else {
            pool_v1_root_page_address(program_id, lane, next.page_number).1
        };
        let (vault_authority, vault_token_account) = if withdrawal {
            (
                super::vault::pool_v1_vault_authority_address(program_id, master).1,
                super::vault::pool_v1_vault_token_account_address(program_id, master).1,
            )
        } else {
            (0, 0)
        };
        PoolV1PairForestTerminalBumpHintsV1 {
            current_page,
            next_page,
            vault_authority,
            vault_token_account,
        }
    }

    /// Exact terminal instruction data `request || hints` (client side).
    pub fn encode_pair_forest_terminal_instruction_data_v1(
        request: &[u8],
        hints: PoolV1PairForestTerminalBumpHintsV1,
    ) -> Vec<u8> {
        let mut data = Vec::with_capacity(request.len() + POOL_V1_PAIR_FOREST_TERMINAL_BUMP_HINT_BYTES);
        data.extend_from_slice(request);
        data.extend_from_slice(&hints.encode());
        data
    }

    const FOREST_MASTER_ACCOUNT_INDEX: usize = 0;
    const FOREST_FIRST_LANE_ACCOUNT_INDEX: usize = 1;
    const FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX: usize = 9;
    const FOREST_INIT_VAULT_ACCOUNT_INDEX: usize = 10;
    const FOREST_INIT_TOKEN_PROGRAM_ACCOUNT_INDEX: usize = 11;
    const FOREST_INIT_PAYER_ACCOUNT_INDEX: usize = 12;
    const FOREST_INIT_SYSTEM_ACCOUNT_INDEX: usize = 13;
    const FOREST_CHECKPOINT_PAYER_ACCOUNT_INDEX: usize = 10;
    const FOREST_CHECKPOINT_SYSTEM_ACCOUNT_INDEX: usize = 11;

    const FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX: usize = 0;
    const FOREST_DEPOSIT_LANE_ACCOUNT_INDEX: usize = 1;
    const FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX: usize = 2;
    const FOREST_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT: usize = 8;
    const FOREST_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT: usize = 10;
    const FOREST_DEPOSIT_ROLLOVER_ACCOUNT_COUNT: usize = 11;

    pub fn encode_pair_forest_initialize_instruction_v1(
        initialization: &PoolInitializationV1,
    ) -> Result<[u8; POOL_V1_INITIALIZE_INSTRUCTION_BYTES], PoolInstructionFormatErrorV1> {
        let mut encoded = encode_initialize_instruction_v1(initialization)?;
        encoded[..4].copy_from_slice(&POOL_V1_PAIR_FOREST_INITIALIZE_INSTRUCTION_MAGIC);
        encoded[5] = POOL_V1_PAIR_FOREST_LANE_COUNT as u8;
        encoded[6] = POOL_V1_DIGEST_ENCODING_VERSION;
        Ok(encoded)
    }

    pub fn decode_pair_forest_initialize_instruction_v1(
        bytes: &[u8],
    ) -> Result<PoolInitializationV1, PoolInstructionFormatErrorV1> {
        if bytes.len() != POOL_V1_INITIALIZE_INSTRUCTION_BYTES {
            return Err(PoolInstructionFormatErrorV1::WrongLength);
        }
        if bytes[..4] != POOL_V1_PAIR_FOREST_INITIALIZE_INSTRUCTION_MAGIC {
            return Err(PoolInstructionFormatErrorV1::WrongMagic);
        }
        if bytes[4] != POOL_V1_INSTRUCTION_VERSION {
            return Err(PoolInstructionFormatErrorV1::WrongVersion);
        }
        if bytes[5] != POOL_V1_PAIR_FOREST_LANE_COUNT as u8
            || bytes[6] != POOL_V1_DIGEST_ENCODING_VERSION
        {
            return Err(PoolInstructionFormatErrorV1::NonCanonicalField);
        }
        if bytes[7] != 0 {
            return Err(PoolInstructionFormatErrorV1::NonZeroReserved);
        }
        let mut legacy = [0u8; POOL_V1_INITIALIZE_INSTRUCTION_BYTES];
        legacy.copy_from_slice(bytes);
        legacy[..4].copy_from_slice(&POOL_V1_INITIALIZE_INSTRUCTION_MAGIC);
        legacy[5..8].fill(0);
        decode_initialize_instruction_v1(&legacy)
    }

    pub fn encode_pair_forest_checkpoint_instruction_v1(
    ) -> [u8; POOL_V1_PAIR_FOREST_CHECKPOINT_INSTRUCTION_BYTES] {
        [
            POOL_V1_PAIR_FOREST_CHECKPOINT_INSTRUCTION_MAGIC[0],
            POOL_V1_PAIR_FOREST_CHECKPOINT_INSTRUCTION_MAGIC[1],
            POOL_V1_PAIR_FOREST_CHECKPOINT_INSTRUCTION_MAGIC[2],
            POOL_V1_PAIR_FOREST_CHECKPOINT_INSTRUCTION_MAGIC[3],
            POOL_V1_INSTRUCTION_VERSION,
            POOL_V1_PAIR_FOREST_LANE_COUNT as u8,
            POOL_V1_DIGEST_ENCODING_VERSION,
            0,
        ]
    }

    pub fn decode_pair_forest_checkpoint_instruction_v1(bytes: &[u8]) -> ProgramResult {
        if bytes != encode_pair_forest_checkpoint_instruction_v1() {
            return Err(ProgramError::InvalidInstructionData);
        }
        Ok(())
    }

    pub fn encode_pair_forest_deposit_instruction_v1(
        request: &DepositRequestV1<'_>,
    ) -> Result<Vec<u8>, DepositInstructionFormatErrorV1> {
        let mut encoded = encode_deposit_instruction_v1(request)?.as_bytes().to_vec();
        encoded[..4].copy_from_slice(&POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC);
        Ok(encoded)
    }

    pub fn decode_pair_forest_deposit_instruction_v1(
        bytes: &[u8],
    ) -> Result<DepositRequestV1<'_>, DepositInstructionFormatErrorV1> {
        decode_deposit_instruction_with_magic_v1(bytes, POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC)
    }

    /// Exact frozen binary tree over lanes 0 through 7. The order is part of the
    /// checkpoint ABI and uses the existing Pool parent primitive seven times.
    pub fn pool_v1_pair_forest_global_root_v1(
        lane_roots: &[Digest; POOL_V1_PAIR_FOREST_LANE_COUNT],
    ) -> Digest {
        let level_one = [
            pool_v1_tree_parent(&lane_roots[0], &lane_roots[1]),
            pool_v1_tree_parent(&lane_roots[2], &lane_roots[3]),
            pool_v1_tree_parent(&lane_roots[4], &lane_roots[5]),
            pool_v1_tree_parent(&lane_roots[6], &lane_roots[7]),
        ];
        let level_two = [
            pool_v1_tree_parent(&level_one[0], &level_one[1]),
            pool_v1_tree_parent(&level_one[2], &level_one[3]),
        ];
        pool_v1_tree_parent(&level_two[0], &level_two[1])
    }

    pub fn pool_v1_pair_forest_master_address(
        program_id: &Pubkey,
        asset_mint: &Pubkey,
    ) -> (Pubkey, u8) {
        Pubkey::find_program_address(
            &[POOL_V1_PAIR_FOREST_MASTER_SEED, asset_mint.as_ref()],
            program_id,
        )
    }

    pub fn pool_v1_pair_forest_lane_address(
        program_id: &Pubkey,
        master: &Pubkey,
        lane_id: u8,
    ) -> Result<(Pubkey, u8), ProgramError> {
        if usize::from(lane_id) >= POOL_V1_PAIR_FOREST_LANE_COUNT {
            return Err(ProgramError::InvalidSeeds);
        }
        Ok(Pubkey::find_program_address(
            &[POOL_V1_PAIR_FOREST_LANE_SEED, master.as_ref(), &[lane_id]],
            program_id,
        ))
    }

    pub fn pool_v1_pair_forest_checkpoint_address(
        program_id: &Pubkey,
        master: &Pubkey,
        checkpoint_sequence: u64,
    ) -> (Pubkey, u8) {
        Pubkey::find_program_address(
            &[
                POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
                master.as_ref(),
                &checkpoint_sequence.to_le_bytes(),
            ],
            program_id,
        )
    }

    /// Lane-local root-history identity. Existing root-page bytes remain unchanged:
    /// their `pool` field is the canonical lane-state PDA, not the forest master.
    pub fn pool_v1_pair_forest_lane_root_page_address(
        program_id: &Pubkey,
        master: &Pubkey,
        lane_id: u8,
        page_number: u64,
    ) -> Result<(Pubkey, u8), ProgramError> {
        let lane = pool_v1_pair_forest_lane_address(program_id, master, lane_id)?.0;
        Ok(pool_v1_root_page_address(program_id, &lane, page_number))
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct PlannedPairForestCheckpointAccountsV1 {
        pub master: Pubkey,
        pub checkpoint: Pubkey,
        pub lane_sequences: [u64; POOL_V1_PAIR_FOREST_LANE_COUNT],
        pub next_master_image: [u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES],
        pub checkpoint_image: [u8; POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES],
    }

    fn require_exact_account_count(accounts: &[AccountInfo<'_>], expected: usize) -> ProgramResult {
        if accounts.len() != expected {
            return Err(if accounts.len() < expected {
                ProgramError::NotEnoughAccountKeys
            } else {
                ProgramError::InvalidArgument
            });
        }
        Ok(())
    }

    fn require_forest_mint_account(
        initialization: &PoolInitializationV1,
        mint: &AccountInfo<'_>,
    ) -> ProgramResult {
        if mint.key.to_bytes() != initialization.asset_mint
            || initialization.token_program != LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes()
            || mint.owner != &LEGACY_SPL_TOKEN_PROGRAM_ID
            || mint.executable
            || mint.is_signer
            || mint.is_writable
            || mint.data_len() != LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES
        {
            return Err(PoolV1ProgramError::InvalidMint.into());
        }
        parse_legacy_mint_v1(&mint.try_borrow_data()?)?;
        Ok(())
    }

    fn require_program_owned_zeroed(
        account: &AccountInfo<'_>,
        program_id: &Pubkey,
        exact_bytes: usize,
        rent: &Rent,
    ) -> ProgramResult {
        require_program_account(account, program_id, true)?;
        let data = account.try_borrow_data()?;
        if data.len() != exact_bytes
            || !super::history::page_bytes_are_zero(&data)
            || !rent.is_exempt(account.lamports(), exact_bytes)
        {
            return Err(PoolV1ProgramError::InvalidFreshAccount.into());
        }
        Ok(())
    }

    fn genesis_lane_state(master: &Pubkey, lane_id: u8, bump: u8) -> PoolV1PairForestLaneStateV1 {
        PoolV1PairForestLaneStateV1 {
            bump,
            master: master.to_bytes(),
            lane_id,
            tree: IncrementalMerkleTreeV1 {
                next_leaf_index: 0,
                root: POOL_V1_PAIR_EMPTY_ROOTS[POOL_V1_PAIR_TREE_DEPTH],
                frontier: core::array::from_fn(|level| POOL_V1_PAIR_EMPTY_ROOTS[level]),
            },
        }
    }

    fn decode_master_account(
        program_id: &Pubkey,
        account: &AccountInfo<'_>,
        writable: bool,
    ) -> Result<PoolV1PairForestMasterV1, ProgramError> {
        require_program_account(account, program_id, writable)?;
        if account.is_signer {
            return Err(ProgramError::InvalidAccountData);
        }
        let master = decode_pool_v1_pair_forest_master_v1(&account.try_borrow_data()?)
            .map_err(|_| PoolV1ProgramError::InvalidAccountType)?;
        // Stored canonical bump (G_R1.8): initialization persists the canonical
        // `find_program_address` bump and the Pool signs only with canonical bumps,
        // so one derivation authenticates this Pool-owned image without a search.
        if !master_address_matches(program_id, &master, account.key)
            || master.identity.pool != account.key.to_bytes()
        {
            return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
        }
        Ok(master)
    }

    /// `key == create_program_address(master seeds || stored bump)`.
    fn master_address_matches(
        program_id: &Pubkey,
        master: &PoolV1PairForestMasterV1,
        key: &Pubkey,
    ) -> bool {
        crate::registry::stored_bump_address_matches(
            &[
                POOL_V1_PAIR_FOREST_MASTER_SEED,
                &master.identity.asset_mint,
                &[master.bump],
            ],
            program_id,
            key,
        )
    }

    /// `key == create_program_address(lane seeds || stored bump)`.
    fn lane_address_matches(
        program_id: &Pubkey,
        master: &Pubkey,
        lane_id: u8,
        bump: u8,
        key: &Pubkey,
    ) -> Result<bool, ProgramError> {
        if usize::from(lane_id) >= POOL_V1_PAIR_FOREST_LANE_COUNT {
            return Err(ProgramError::InvalidSeeds);
        }
        Ok(crate::registry::stored_bump_address_matches(
            &[
                POOL_V1_PAIR_FOREST_LANE_SEED,
                master.as_ref(),
                &[lane_id],
                &[bump],
            ],
            program_id,
            key,
        ))
    }

    /// The stored lane bump byte of an exact-size image, if any. Used before the
    /// full decode so that the address check keeps its place ahead of the image
    /// checks.
    fn stored_lane_bump(account: &AccountInfo<'_>) -> Result<Option<u8>, ProgramError> {
        let data = account.try_borrow_data()?;
        Ok((data.len() == POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES).then(|| data[72]))
    }

    fn decode_lane_account(
        program_id: &Pubkey,
        master: &Pubkey,
        expected_lane: u8,
        account: &AccountInfo<'_>,
        writable: bool,
    ) -> Result<PoolV1PairForestLaneStateV1, ProgramError> {
        require_program_account(account, program_id, writable)?;
        // Stored canonical bump (G_R1.8). On a mismatch the canonical search runs
        // only to reproduce the previous rejection codes: a non-canonical key is
        // an address error, a canonical key with a wrong stored bump is a state
        // error after decoding.
        let stored = stored_lane_bump(account)?;
        let fast = match stored {
            Some(bump) => lane_address_matches(program_id, master, expected_lane, bump, account.key)?,
            None => false,
        };
        let (expected, bump) = if fast {
            (*account.key, stored.unwrap_or_default())
        } else {
            pool_v1_pair_forest_lane_address(program_id, master, expected_lane)?
        };
        if account.is_signer || account.key != &expected {
            return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
        }
        let lane = decode_pool_v1_pair_forest_lane_state_v1(
            &account.try_borrow_data()?,
            &POOL_V1_PAIR_EMPTY_ROOTS,
        )
        .map_err(|_| PoolV1ProgramError::InvalidAccountType)?;
        if lane.master != master.to_bytes() || lane.lane_id != expected_lane || lane.bump != bump {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        Ok(lane)
    }

    /// Decode the complete canonical lane byte image while treating only the
    /// persisted active root/frontier relation as an inductive Pool-owned state
    /// invariant. This remains private and is used only by named default-off
    /// terminal or deposit audit features. Checkpoint keeps the generic strict
    /// codec, and each caller must independently authenticate the retained
    /// history root before any CPI or persistence.
    fn decode_lane_account_from_program_invariant_v1(
        program_id: &Pubkey,
        master: &Pubkey,
        expected_lane: u8,
        account: &AccountInfo<'_>,
        writable: bool,
    ) -> Result<PoolV1PairForestLaneStateV1, ProgramError> {
        require_program_account(account, program_id, writable)?;
        // Stored canonical bump (G_R1.8); see `decode_lane_account`.
        let stored = stored_lane_bump(account)?;
        let fast = match stored {
            Some(bump) => lane_address_matches(program_id, master, expected_lane, bump, account.key)?,
            None => false,
        };
        let (expected, bump) = if fast {
            (*account.key, stored.unwrap_or_default())
        } else {
            pool_v1_pair_forest_lane_address(program_id, master, expected_lane)?
        };
        if account.is_signer || account.key != &expected {
            return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
        }
        let data = account.try_borrow_data()?;
        if data.len() != POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
            || data[..4] != POOL_V1_PAIR_FOREST_LANE_MAGIC
            || data[4] != POOL_V1_PAIR_FOREST_LANE_VERSION
            || usize::from(data[5]) >= POOL_V1_PAIR_FOREST_LANE_COUNT
            || data[6] != POOL_V1_PAIR_FOREST_LANE_COUNT as u8
            || data[7] != POOL_V1_PAIR_TREE_DEPTH as u8
            || data[8..40] != POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING
            || data[73..POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES]
                .iter()
                .any(|byte| *byte != 0)
        {
            return Err(PoolV1ProgramError::InvalidAccountType.into());
        }
        let encoded_master: [u8; 32] = data[40..72].try_into().unwrap();
        if encoded_master == [0u8; 32]
            || encoded_master != master.to_bytes()
            || data[5] != expected_lane
            || data[72] != bump
        {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        let tree = &data[POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES..];
        if tree[..4] != POOL_V1_TREE_STATE_MAGIC
            || tree[4] != POOL_V1_TREE_STATE_VERSION
            || tree[5] != POOL_V1_PAIR_TREE_DEPTH as u8
            || tree[6] != POOL_V1_TREE_HASH_VERSION
            || tree[7] != POOL_V1_DIGEST_ENCODING_VERSION
        {
            return Err(PoolV1ProgramError::InvalidAccountType.into());
        }
        let next_leaf_index = u64::from_le_bytes(tree[8..16].try_into().unwrap());
        if next_leaf_index > POOL_V1_PAIR_CAPACITY {
            return Err(PoolV1ProgramError::InvalidAccountType.into());
        }
        let root = decode_digest_canonical(tree[16..48].try_into().unwrap())
            .map_err(|_| PoolV1ProgramError::InvalidAccountType)?;
        let mut frontier = [[M31::ZERO; 8]; POOL_V1_PAIR_TREE_DEPTH];
        for (level, node) in frontier.iter_mut().enumerate() {
            let start = 48 + 32 * level;
            *node = decode_digest_canonical(tree[start..start + 32].try_into().unwrap())
                .map_err(|_| PoolV1ProgramError::InvalidAccountType)?;
            if (next_leaf_index >> level) & 1 == 0 && *node != POOL_V1_PAIR_EMPTY_ROOTS[level] {
                return Err(PoolV1ProgramError::StateHistoryMismatch.into());
            }
        }
        if next_leaf_index == 0 && root != POOL_V1_PAIR_EMPTY_ROOTS[POOL_V1_PAIR_TREE_DEPTH] {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        Ok(PoolV1PairForestLaneStateV1 {
            bump: data[72],
            master: encoded_master,
            lane_id: expected_lane,
            tree: IncrementalMerkleTreeV1 {
                next_leaf_index,
                root,
                frontier,
            },
        })
    }

    /// Byte-exact encoder for an authenticated Pool transition output. It retains
    /// all canonical field, capacity, inactive-frontier and genesis checks,
    /// omitting only a second root/frontier Poseidon reconstruction already
    /// enforced either by the selected verifier relation or by the Pool's checked
    /// deposit append construction.
    #[cfg(any(
        feature = "pair-forest-source-result-invariant-audit",
        feature = "pair-forest-deposit-invariant-audit"
    ))]
    fn encode_lane_from_authenticated_result_v1(
        lane: &PoolV1PairForestLaneStateV1,
    ) -> Result<[u8; POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES], ProgramError> {
        if usize::from(lane.lane_id) >= POOL_V1_PAIR_FOREST_LANE_COUNT
            || lane.master == [0u8; 32]
            || lane.tree.next_leaf_index > POOL_V1_PAIR_CAPACITY
        {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        for (level, node) in lane.tree.frontier.iter().enumerate() {
            if (lane.tree.next_leaf_index >> level) & 1 == 0 && *node != POOL_V1_PAIR_EMPTY_ROOTS[level]
            {
                return Err(PoolV1ProgramError::StateHistoryMismatch.into());
            }
        }
        if lane.tree.next_leaf_index == 0
            && lane.tree.root != POOL_V1_PAIR_EMPTY_ROOTS[POOL_V1_PAIR_TREE_DEPTH]
        {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        let mut output = [0u8; POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES];
        output[..4].copy_from_slice(&POOL_V1_PAIR_FOREST_LANE_MAGIC);
        output[4] = POOL_V1_PAIR_FOREST_LANE_VERSION;
        output[5] = lane.lane_id;
        output[6] = POOL_V1_PAIR_FOREST_LANE_COUNT as u8;
        output[7] = POOL_V1_PAIR_TREE_DEPTH as u8;
        output[8..40].copy_from_slice(&POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING);
        output[40..72].copy_from_slice(&lane.master);
        output[72] = lane.bump;
        let tree = &mut output[POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES..];
        tree[..4].copy_from_slice(&POOL_V1_TREE_STATE_MAGIC);
        tree[4] = POOL_V1_TREE_STATE_VERSION;
        tree[5] = POOL_V1_PAIR_TREE_DEPTH as u8;
        tree[6] = POOL_V1_TREE_HASH_VERSION;
        tree[7] = POOL_V1_DIGEST_ENCODING_VERSION;
        tree[8..16].copy_from_slice(&lane.tree.next_leaf_index.to_le_bytes());
        tree[16..48].copy_from_slice(&encode_digest_canonical(&lane.tree.root));
        for (level, node) in lane.tree.frontier.iter().enumerate() {
            let start = 48 + 32 * level;
            tree[start..start + 32].copy_from_slice(&encode_digest_canonical(node));
        }
        Ok(output)
    }

    fn require_alias_free(
        master: &AccountInfo<'_>,
        lanes: &[AccountInfo<'_>],
        checkpoint: &AccountInfo<'_>,
    ) -> Result<(), ProgramError> {
        if master.key == checkpoint.key {
            return Err(ProgramError::InvalidArgument);
        }
        for (index, lane) in lanes.iter().enumerate() {
            if lane.key == master.key
                || lane.key == checkpoint.key
                || lanes[..index]
                    .iter()
                    .any(|previous| previous.key == lane.key)
            {
                return Err(ProgramError::InvalidArgument);
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn decode_checkpoint_master_box_v1(
        program_id: &Pubkey,
        master_account: &AccountInfo<'_>,
    ) -> Result<Box<PoolV1PairForestMasterV1>, ProgramError> {
        Ok(Box::new(decode_master_account(
            program_id,
            master_account,
            true,
        )?))
    }

    /// Decode the fixed lane snapshot in a separate SBF frame.  Each decoded lane
    /// is a large value (root plus the complete depth-20 frontier); keeping the
    /// loop in the checkpoint planner made the compiler retain its by-value
    /// decode scratch alongside the planner's pure plan and two output images.
    /// The returned allocation and the accepted bytes are unchanged.
    #[inline(never)]
    fn decode_checkpoint_lanes_box_v1(
        program_id: &Pubkey,
        master: &Pubkey,
        lane_accounts: &[AccountInfo<'_>],
    ) -> Result<Box<[PoolV1PairForestLaneStateV1; POOL_V1_PAIR_FOREST_LANE_COUNT]>, ProgramError> {
        let mut lane_states = Vec::with_capacity(POOL_V1_PAIR_FOREST_LANE_COUNT);
        for lane in 0..POOL_V1_PAIR_FOREST_LANE_COUNT {
            lane_states.push(decode_lane_account_from_program_invariant_v1(
                program_id,
                master,
                lane as u8,
                &lane_accounts[lane],
                false,
            )?);
        }
        lane_states
            .into_boxed_slice()
            .try_into()
            .map_err(|_| ProgramError::InvalidAccountData)
    }

    /// Authenticate the exact fixed-order account snapshot and prepare, without
    /// mutation, one master update plus one immutable checkpoint image.
    pub fn plan_pair_forest_checkpoint_accounts_v1(
        program_id: &Pubkey,
        master_account: &AccountInfo<'_>,
        lane_accounts: &[AccountInfo<'_>],
        checkpoint_account: &AccountInfo<'_>,
    ) -> Result<PlannedPairForestCheckpointAccountsV1, ProgramError> {
        if lane_accounts.len() != POOL_V1_PAIR_FOREST_LANE_COUNT {
            return Err(if lane_accounts.len() < POOL_V1_PAIR_FOREST_LANE_COUNT {
                ProgramError::NotEnoughAccountKeys
            } else {
                ProgramError::InvalidArgument
            });
        }
        require_alias_free(master_account, lane_accounts, checkpoint_account)?;
        let master = decode_checkpoint_master_box_v1(program_id, master_account)?;
        let lane_states =
            decode_checkpoint_lanes_box_v1(program_id, master_account.key, lane_accounts)?;
        let lane_roots = lane_states.each_ref().map(|lane| lane.tree.root);
        let global_root = pool_v1_pair_forest_global_root_v1(&lane_roots);
        let (expected_checkpoint, checkpoint_bump) = pool_v1_pair_forest_checkpoint_address(
            program_id,
            master_account.key,
            master.next_checkpoint_sequence,
        );
        let pure =
            plan_pool_v1_pair_forest_checkpoint_v1(&master, &lane_states, global_root, checkpoint_bump)
                .map_err(|_| PoolV1ProgramError::StateHistoryMismatch)?;
        plan_fresh_program_pda(
            checkpoint_account,
            program_id,
            &expected_checkpoint,
            POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
        )?;
        let next_master_image = encode_pool_v1_pair_forest_master_v1(&pure.next_master)
            .map_err(|_| PoolV1ProgramError::StateHistoryMismatch)?;
        let checkpoint_image = encode_pool_v1_pair_forest_checkpoint_v1(&pure.checkpoint)
            .map_err(|_| PoolV1ProgramError::StateHistoryMismatch)?;
        Ok(PlannedPairForestCheckpointAccountsV1 {
            master: *master_account.key,
            checkpoint: expected_checkpoint,
            lane_sequences: pure.checkpoint.lane_sequences,
            next_master_image,
            checkpoint_image,
        })
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum PairForestDepositPageModeV1 {
        FreshGenesis {
            preparation: FreshPdaPreparationV1,
            bump: u8,
        },
        ExistingSamePage {
            header: RootPageHeaderV1,
        },
        FreshRollover {
            preparation: FreshPdaPreparationV1,
            next_page_number: u64,
            bump: u8,
        },
    }

    fn account_is_zeroed_program_page(
        account: &AccountInfo<'_>,
        program_id: &Pubkey,
    ) -> Result<bool, ProgramError> {
        if account.owner != program_id || account.data_len() != POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES
        {
            return Ok(false);
        }
        Ok(super::history::page_bytes_are_zero(&account.try_borrow_data()?))
    }

    fn validate_lane_current_page(
        program_id: &Pubkey,
        lane_account: &AccountInfo<'_>,
        page: &AccountInfo<'_>,
        lane: &PoolV1PairForestLaneStateV1,
        writable: bool,
        bump_hint: Option<u8>,
    ) -> Result<RootPageHeaderV1, ProgramError> {
        let location = root_history_location(lane.tree.next_leaf_index);
        require_program_account(page, program_id, writable)?;
        if page.is_signer {
            return Err(ProgramError::InvalidAccountData);
        }
        match bump_hint {
            Some(bump) => super::history::require_root_page_address_with_bump(
                program_id,
                lane_account.key,
                location.page_number,
                bump,
                page,
            )?,
            None => super::history::require_root_page_address(
                program_id,
                lane_account.key,
                location.page_number,
                page,
            )?,
        }
        let data = page.try_borrow_data()?;
        #[cfg(not(feature = "pair-forest-history-page-invariant-audit"))]
        let header = validate_root_page_bytes(&data, lane_account.key, location.page_number)?;
        #[cfg(feature = "pair-forest-history-page-invariant-audit")]
        let header = super::history::validate_root_page_bytes_from_program_invariant(
            &data,
            lane_account.key,
            location.page_number,
        )?;
        if header.filled != location.slot + 1
            || read_retained_root(&data, header, lane.tree.next_leaf_index)? != lane.tree.root
        {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        Ok(header)
    }

    /// Apply the pair-state module's established binary-carry construction using
    /// the pair-leaf empty-root domain. The source root/frontier relation is the
    /// one inductive Pool-owned lane invariant; capacity, canonical inactive
    /// slots and the retained current root are checked by the deposit caller
    /// before this helper's result can be persisted.
    #[cfg(feature = "pair-forest-deposit-invariant-audit")]
    fn append_pair_leaf_from_program_invariant_v1(
        source: &IncrementalMerkleTreeV1,
        pair_leaf: Digest,
    ) -> Result<(IncrementalMerkleTreeV1, AppendOneV1), ProgramError> {
        if source.next_leaf_index >= POOL_V1_PAIR_CAPACITY {
            return Err(PoolV1ProgramError::TreeFull.into());
        }
        if pair_leaf.iter().any(|limb| limb.0 >= aspis_core::field::P) {
            return Err(PoolV1ProgramError::NonCanonicalLeaf.into());
        }
        let leaf_index = source.next_leaf_index;
        let mut frontier = source.frontier;
        let mut carry = pair_leaf;
        let mut carry_level = 0usize;
        while carry_level < POOL_V1_PAIR_TREE_DEPTH && (leaf_index >> carry_level) & 1 == 1 {
            carry = pool_v1_tree_parent(&frontier[carry_level], &carry);
            frontier[carry_level] = POOL_V1_PAIR_EMPTY_ROOTS[carry_level];
            carry_level += 1;
        }
        let next_leaf_index = leaf_index
            .checked_add(1)
            .ok_or(PoolV1ProgramError::ArithmeticOverflow)?;
        let root = if carry_level == POOL_V1_PAIR_TREE_DEPTH {
            carry
        } else {
            frontier[carry_level] = carry;
            let mut node = POOL_V1_PAIR_EMPTY_ROOTS[carry_level];
            for level in carry_level..POOL_V1_PAIR_TREE_DEPTH {
                node = if (next_leaf_index >> level) & 1 == 0 {
                    pool_v1_tree_parent(&node, &POOL_V1_PAIR_EMPTY_ROOTS[level])
                } else {
                    pool_v1_tree_parent(&frontier[level], &node)
                };
            }
            node
        };
        let next = IncrementalMerkleTreeV1 {
            next_leaf_index,
            root,
            frontier,
        };
        let receipt = AppendOneV1 {
            leaf_index,
            root_sequence: next_leaf_index,
            root,
            history: root_history_location(next_leaf_index),
        };
        Ok((next, receipt))
    }

    #[inline(never)]
    fn prepare_deposit_append_v1(
        lane: &PoolV1PairForestLaneStateV1,
        lane_id: u8,
        pair_leaf: Digest,
    ) -> Result<
        (
            AppendOneV1,
            Box<[u8; POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES]>,
        ),
        ProgramError,
    > {
        #[cfg(not(feature = "pair-forest-deposit-invariant-audit"))]
        let (next_tree, append) = lane
            .tree
            .append_one_with_empty_roots(pair_leaf, &POOL_V1_PAIR_EMPTY_ROOTS)
            .map_err(|_| PoolV1ProgramError::StateHistoryMismatch)?;
        #[cfg(feature = "pair-forest-deposit-invariant-audit")]
        let (next_tree, append) = append_pair_leaf_from_program_invariant_v1(&lane.tree, pair_leaf)?;
        let next_lane = Box::new(PoolV1PairForestLaneStateV1 {
            bump: lane.bump,
            master: lane.master,
            lane_id,
            tree: next_tree,
        });
        #[cfg(not(feature = "pair-forest-deposit-invariant-audit"))]
        let next_lane_image = Box::new(
            encode_pool_v1_pair_forest_lane_state_v1(&next_lane, &POOL_V1_PAIR_EMPTY_ROOTS)
                .map_err(|_| PoolV1ProgramError::StateHistoryMismatch)?,
        );
        #[cfg(feature = "pair-forest-deposit-invariant-audit")]
        let next_lane_image = Box::new(encode_lane_from_authenticated_result_v1(&next_lane)?);
        Ok((append, next_lane_image))
    }

    #[inline(never)]
    fn decode_deposit_lane_box_v1(
        program_id: &Pubkey,
        master: &Pubkey,
        lane_id: u8,
        lane_account: &AccountInfo<'_>,
    ) -> Result<Box<PoolV1PairForestLaneStateV1>, ProgramError> {
        #[cfg(feature = "pair-forest-deposit-invariant-audit")]
        return Ok(Box::new(decode_lane_account_from_program_invariant_v1(
            program_id,
            master,
            lane_id,
            lane_account,
            true,
        )?));

        #[cfg(not(feature = "pair-forest-deposit-invariant-audit"))]
        Ok(Box::new(decode_lane_account(
            program_id,
            master,
            lane_id,
            lane_account,
            true,
        )?))
    }

    /// Apply one vault-backed public deposit to its deterministic pair-forest
    /// lane. The first pair slot is the occupied note commitment and the second
    /// slot is the relation's algebraic empty `(occupied = 0, commitment = 0)`.
    ///
    /// Existing-page accounts are
    /// `[master, lane, current_page, mint, source, authority, vault, token]`.
    /// A fresh genesis page additionally appends `[payer, system]`. Rollover uses
    /// `[master, lane, current_page, next_page, mint, source, authority, vault,
    /// token, payer, system]`.
    pub(crate) fn process_pair_forest_deposit_with_runtime_v1<'info, R: PoolCpiRuntimeV1>(
        program_id: &Pubkey,
        accounts: &[AccountInfo<'info>],
        instruction_data: &[u8],
        rent: &Rent,
        runtime: &mut R,
    ) -> ProgramResult {
        let request = decode_pair_forest_deposit_instruction_v1(instruction_data)
            .map_err(|_| ProgramError::InvalidInstructionData)?;
        let master_account = accounts
            .get(FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX)
            .ok_or(ProgramError::NotEnoughAccountKeys)?;
        let lane_account = accounts
            .get(FOREST_DEPOSIT_LANE_ACCOUNT_INDEX)
            .ok_or(ProgramError::NotEnoughAccountKeys)?;
        let current_page = accounts
            .get(FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX)
            .ok_or(ProgramError::NotEnoughAccountKeys)?;
        let master = decode_terminal_master_box_v1(program_id, master_account)?;
        let commitment = pool_v1_note_commitment(
            &request.owner_key,
            request.amount,
            master.identity.asset_id,
            &request.salt,
        );
        let lane_id = pool_v1_pair_forest_deposit_lane_v1(&commitment)
            .map_err(|_| PoolV1ProgramError::NonCanonicalLeaf)?;
        if master.initialized_lane_mask & (1u8 << lane_id) == 0 {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        let lane = decode_deposit_lane_box_v1(program_id, master_account.key, lane_id, lane_account)?;
        if lane.tree.next_leaf_index >= POOL_V1_PAIR_CAPACITY {
            return Err(PoolV1ProgramError::TreeFull.into());
        }
        let pair_leaf = PoolV1PairLeafWitnessV1::single_output(commitment)
            .and_then(|witness| witness.leaf_digest())
            .map_err(|_| PoolV1ProgramError::NonCanonicalLeaf)?;
        let (append, next_lane_image) = prepare_deposit_append_v1(&lane, lane_id, pair_leaf)?;

        let current_location = root_history_location(lane.tree.next_leaf_index);
        let next_location = root_history_location(append.root_sequence);
        let fresh_genesis = lane.tree.next_leaf_index == 0
            && ((current_page.owner == &solana_sdk_ids::system_program::id()
                && current_page.data_is_empty())
                || account_is_zeroed_program_page(current_page, program_id)?);
        let (mode, token_start, expected_accounts) = if fresh_genesis {
            let (expected, bump) = pool_v1_root_page_address(program_id, lane_account.key, 0);
            let preparation = plan_fresh_program_pda(
                current_page,
                program_id,
                &expected,
                POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
            )?;
            (
                PairForestDepositPageModeV1::FreshGenesis { preparation, bump },
                3,
                FOREST_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT,
            )
        } else if next_location.page_number == current_location.page_number {
            let header =
                validate_lane_current_page(program_id, lane_account, current_page, &lane, true, None)?;
            (
                PairForestDepositPageModeV1::ExistingSamePage { header },
                3,
                FOREST_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT,
            )
        } else {
            let current_header =
                validate_lane_current_page(program_id, lane_account, current_page, &lane, false, None)?;
            if usize::from(current_header.filled) != POOL_V1_ROOT_HISTORY_CAPACITY {
                return Err(PoolV1ProgramError::StateHistoryMismatch.into());
            }
            let next_page = accounts.get(3).ok_or(ProgramError::NotEnoughAccountKeys)?;
            let (expected, bump) =
                pool_v1_root_page_address(program_id, lane_account.key, next_location.page_number);
            let preparation = plan_fresh_program_pda(
                next_page,
                program_id,
                &expected,
                POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
            )?;
            (
                PairForestDepositPageModeV1::FreshRollover {
                    preparation,
                    next_page_number: next_location.page_number,
                    bump,
                },
                4,
                FOREST_DEPOSIT_ROLLOVER_ACCOUNT_COUNT,
            )
        };

        require_exact_account_count(accounts, expected_accounts)?;
        require_unique_accounts(accounts)?;
        let token_accounts = &accounts[token_start..token_start + 5];
        require_token_program_account(&token_accounts[4])?;
        let transfer_plan = plan_legacy_deposit_transfer_from_identity_v1(
            program_id,
            master_account.key,
            &master.identity,
            token_accounts,
            request.amount,
        )?;
        let transfer_infos = exact_transfer_account_infos_v1(token_accounts)?;

        let writable_page = match mode {
            PairForestDepositPageModeV1::FreshGenesis { preparation, bump } => {
                let payer = &accounts[8];
                let system_program = &accounts[9];
                require_payer_and_system_program(payer, system_program)?;
                if preparation == FreshPdaPreparationV1::CreateOrAllocateSystemOwned {
                    let page_number = 0u64.to_le_bytes();
                    let bump = [bump];
                    let seeds: &[&[u8]] = &[
                        POOL_V1_ROOT_HISTORY_PAGE_SEED,
                        lane_account.key.as_ref(),
                        &page_number,
                        &bump,
                    ];
                    create_or_allocate_pda(
                        runtime,
                        payer,
                        current_page,
                        system_program,
                        POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
                        program_id,
                        seeds,
                    )?;
                }
                require_program_owned_zeroed(
                    current_page,
                    program_id,
                    POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
                    rent,
                )?;
                current_page
            }
            PairForestDepositPageModeV1::ExistingSamePage { .. } => current_page,
            PairForestDepositPageModeV1::FreshRollover {
                preparation,
                next_page_number,
                bump,
                ..
            } => {
                let next_page = &accounts[3];
                let payer = &accounts[9];
                let system_program = &accounts[10];
                require_payer_and_system_program(payer, system_program)?;
                if preparation == FreshPdaPreparationV1::CreateOrAllocateSystemOwned {
                    let page_number = next_page_number.to_le_bytes();
                    let bump = [bump];
                    let seeds: &[&[u8]] = &[
                        POOL_V1_ROOT_HISTORY_PAGE_SEED,
                        lane_account.key.as_ref(),
                        &page_number,
                        &bump,
                    ];
                    create_or_allocate_pda(
                        runtime,
                        payer,
                        next_page,
                        system_program,
                        POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
                        program_id,
                        seeds,
                    )?;
                }
                require_program_owned_zeroed(
                    next_page,
                    program_id,
                    POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
                    rent,
                )?;
                next_page
            }
        };

        // Acquire every Pool-owned mutable borrow before the token CPI. A failed
        // CPI or post-CPI balance check therefore leaves writes to Solana's outer
        // transaction rollback boundary, with no partial Pool persistence.
        let mut lane_data = lane_account.try_borrow_mut_data()?;
        let mut page_data = writable_page.try_borrow_mut_data()?;
        runtime.invoke(&transfer_plan.instruction, &transfer_infos)?;
        validate_exact_deposit_delta_v1(token_accounts, &transfer_plan)?;

        lane_data.copy_from_slice(next_lane_image.as_ref());
        match mode {
            PairForestDepositPageModeV1::FreshGenesis { .. } => write_new_page_unchecked(
                &mut page_data,
                lane_account.key,
                0,
                0,
                &[lane.tree.root, append.root],
            ),
            PairForestDepositPageModeV1::ExistingSamePage { header } => {
                append_roots_unchecked(&mut page_data, header, &[append.root]);
            }
            PairForestDepositPageModeV1::FreshRollover {
                next_page_number, ..
            } => write_new_page_unchecked(
                &mut page_data,
                lane_account.key,
                next_page_number,
                append.root_sequence,
                &[append.root],
            ),
        }
        Ok(())
    }

    #[derive(Clone, Copy)]
    enum PairForestSpendPageV1 {
        Genesis,
        SamePage(RootPageHeaderV1),
        Rollover { next_index: usize, page_number: u64 },
    }

    #[derive(Clone, Copy)]
    struct PairForestSpendLayoutV1 {
        page: PairForestSpendPageV1,
        marker_index: usize,
        payer_index: usize,
        system_program_index: usize,
        registry_start: usize,
        verifier_index: usize,
        proof_index: usize,
        verifier_checkpoint_index: Option<usize>,
        delivery_sysvar_index: usize,
        token_start: usize,
    }

    fn plan_pair_forest_spend_layout_v1(
        program_id: &Pubkey,
        accounts: &[AccountInfo<'_>],
        lane: &PoolV1PairForestLaneStateV1,
        withdrawal: bool,
        hints: PoolV1PairForestTerminalBumpHintsV1,
    ) -> Result<PairForestSpendLayoutV1, ProgramError> {
        if lane.tree.next_leaf_index >= POOL_V1_PAIR_CAPACITY {
            return Err(PoolV1ProgramError::TreeFull.into());
        }
        let lane_account = accounts.get(2).ok_or(ProgramError::NotEnoughAccountKeys)?;
        let current = accounts.get(3).ok_or(ProgramError::NotEnoughAccountKeys)?;
        let current_location = root_history_location(lane.tree.next_leaf_index);
        let next_location = root_history_location(lane.tree.next_leaf_index + 1);
        let (page, cursor) = if lane.tree.next_leaf_index == 0
            && account_is_zeroed_program_page(current, program_id)?
        {
            super::history::require_root_page_address_with_bump(
                program_id,
                lane_account.key,
                0,
                hints.current_page,
                current,
            )?;
            require_program_account(current, program_id, true)?;
            (PairForestSpendPageV1::Genesis, 4)
        } else if current_location.page_number == next_location.page_number {
            let header = validate_lane_current_page(
                program_id,
                lane_account,
                current,
                lane,
                true,
                Some(hints.current_page),
            )?;
            (PairForestSpendPageV1::SamePage(header), 4)
        } else {
            let header = validate_lane_current_page(
                program_id,
                lane_account,
                current,
                lane,
                false,
                Some(hints.current_page),
            )?;
            if usize::from(header.filled) != POOL_V1_ROOT_HISTORY_CAPACITY {
                return Err(PoolV1ProgramError::StateHistoryMismatch.into());
            }
            let next_index = 4;
            let next = accounts
                .get(next_index)
                .ok_or(ProgramError::NotEnoughAccountKeys)?;
            super::history::require_root_page_address_with_bump(
                program_id,
                lane_account.key,
                next_location.page_number,
                hints.next_page,
                next,
            )?;
            if !account_is_zeroed_program_page(next, program_id)? || !next.is_writable {
                return Err(PoolV1ProgramError::InvalidFreshAccount.into());
            }
            (
                PairForestSpendPageV1::Rollover {
                    next_index,
                    page_number: next_location.page_number,
                },
                5,
            )
        };
        if cursor == 4 && hints.next_page != 0 {
            // Canonical encoding: an unused hint byte is zero.
            return Err(ProgramError::InvalidInstructionData);
        }
        let marker_index = cursor;
        let payer_index = cursor + 1;
        let system_program_index = cursor + 2;
        let registry_start = cursor + 3;
        let verifier_index = cursor + 5;
        let proof_index = cursor + 6;
        let token_start: usize = cursor + 7;
        let expected = token_start
            .checked_add(if withdrawal { 5 } else { 0 })
            .ok_or(PoolV1ProgramError::ArithmeticOverflow)?;
        // Append the R1 verifier checkpoint after the complete legacy layout,
        // including withdrawal custody accounts. Proof and token indices stay fixed.
        let verifier_checkpoint_index = cfg!(feature = "r1-split-checkpoint").then_some(expected);
        let expected = expected + usize::from(verifier_checkpoint_index.is_some());
        // The Instructions sysvar is the final account (the delivery-carrier binding).
        let delivery_sysvar_index = expected;
        let expected = expected + 1;
        require_exact_account_count(accounts, expected)?;
        require_unique_accounts(accounts)?;
        Ok(PairForestSpendLayoutV1 {
            page,
            marker_index,
            payer_index,
            system_program_index,
            registry_start,
            verifier_index,
            proof_index,
            verifier_checkpoint_index,
            delivery_sysvar_index,
            token_start,
        })
    }

    fn validate_pair_forest_request_accounts_v1(
        program_id: &Pubkey,
        master_account: &AccountInfo<'_>,
        checkpoint_account: &AccountInfo<'_>,
        lane_account: &AccountInfo<'_>,
        master: &PoolV1PairForestMasterV1,
        checkpoint: &PoolV1PairForestCheckpointV1,
        lane: &PoolV1PairForestLaneStateV1,
        request: &PoolV1PairForestTerminalRequestV1,
    ) -> ProgramResult {
        if request.pool_program != program_id.to_bytes() {
            return Err(PoolV1ProgramError::VerifierDispatchIdentityMismatch.into());
        }
        let (pool, deployment, anchor_sequence, anchor_root, asset_id, destination) =
            match request.public {
                PoolV1PairForestTerminalPaymentV1::PrivateTransfer(public) => (
                    public.pool,
                    public.deployment_domain,
                    public.anchor_sequence,
                    public.anchor_root,
                    public.asset_id,
                    [0u8; 32],
                ),
                PoolV1PairForestTerminalPaymentV1::Withdrawal(public) => (
                    public.pool,
                    public.deployment_domain,
                    public.anchor_sequence,
                    public.anchor_root,
                    public.asset_id,
                    public.destination_token_account,
                ),
            };
        let output_lane =
            aspis_statement::pool_v1::pool_v1_pair_forest_output_lane_v1(request.public.nullifier())
                .map_err(|_| PoolV1ProgramError::NonCanonicalLeaf)?;
        if pool != master_account.key.to_bytes()
            || master.identity.pool != pool
            || deployment != master.identity.deployment_domain
            || asset_id != master.identity.asset_id
            || checkpoint_account.key.to_bytes() == [0u8; 32]
            || checkpoint.master != pool
            || checkpoint.deployment_domain != deployment
            || checkpoint.checkpoint_sequence != anchor_sequence
            || checkpoint.global_root != anchor_root
            || !lane_address_matches(
                program_id,
                master_account.key,
                output_lane,
                lane.bump,
                lane_account.key,
            )?
            || lane.master != pool
            || lane.lane_id != output_lane
            || master.initialized_lane_mask & (1u8 << output_lane) == 0
            || (request.public.transition_kind()
                == aspis_statement::pool_v1::PoolV1TransitionKind::Withdrawal
                && destination == [0u8; 32])
        {
            return Err(PoolV1ProgramError::VerifierDispatchIdentityMismatch.into());
        }
        Ok(())
    }

    fn next_pair_forest_lane_v1(
        lane: &PoolV1PairForestLaneStateV1,
        result: &aspis_statement::pool_v1::PoolV1PairForestTerminalResultV1,
    ) -> Result<PoolV1PairForestLaneStateV1, ProgramError> {
        let afterstate = result.verified_afterstate;
        if lane.tree.next_leaf_index.checked_add(1) != Some(afterstate.next_pair_index) {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        for (level, node) in afterstate.next_frontier.iter().enumerate() {
            if (afterstate.next_pair_index >> level) & 1 == 0
                && *node != POOL_V1_PAIR_EMPTY_ROOTS[level]
            {
                return Err(PoolV1ProgramError::StateHistoryMismatch.into());
            }
        }
        Ok(PoolV1PairForestLaneStateV1 {
            master: lane.master,
            bump: lane.bump,
            lane_id: lane.lane_id,
            tree: IncrementalMerkleTreeV1 {
                next_leaf_index: afterstate.next_pair_index,
                root: afterstate.next_root,
                frontier: afterstate.next_frontier,
            },
        })
    }

    #[inline(never)]
    fn decode_terminal_request_box_v1(
        instruction_data: &[u8],
    ) -> Result<Box<PoolV1PairForestTerminalRequestV1>, ProgramError> {
        Ok(Box::new(
            decode_pool_v1_pair_forest_terminal_request_v1(instruction_data)
                .map_err(|_| ProgramError::InvalidInstructionData)?,
        ))
    }

    #[inline(never)]
    fn decode_terminal_master_box_v1(
        program_id: &Pubkey,
        master_account: &AccountInfo<'_>,
    ) -> Result<Box<PoolV1PairForestMasterV1>, ProgramError> {
        Ok(Box::new(decode_master_account(
            program_id,
            master_account,
            false,
        )?))
    }

    #[inline(never)]
    fn decode_terminal_checkpoint_box_v1(
        program_id: &Pubkey,
        master: &Pubkey,
        checkpoint_account: &AccountInfo<'_>,
    ) -> Result<Box<PoolV1PairForestCheckpointV1>, ProgramError> {
        Ok(Box::new(decode_retained_pair_forest_checkpoint_account_v1(
            program_id,
            master,
            checkpoint_account,
        )?))
    }

    #[inline(never)]
    fn decode_terminal_lane_box_v1(
        program_id: &Pubkey,
        master: &Pubkey,
        lane_id: u8,
        lane_account: &AccountInfo<'_>,
    ) -> Result<Box<PoolV1PairForestLaneStateV1>, ProgramError> {
        #[cfg(feature = "pair-forest-source-invariant-audit")]
        return Ok(Box::new(decode_lane_account_from_program_invariant_v1(
            program_id,
            master,
            lane_id,
            lane_account,
            true,
        )?));

        #[cfg(not(feature = "pair-forest-source-invariant-audit"))]
        Ok(Box::new(decode_lane_account(
            program_id,
            master,
            lane_id,
            lane_account,
            true,
        )?))
    }

    #[inline(never)]
    fn terminal_common_box_v1(
        master_account: &Pubkey,
        checkpoint_account: &Pubkey,
        lane_account: &Pubkey,
        master: &PoolV1PairForestMasterV1,
        checkpoint: &PoolV1PairForestCheckpointV1,
        lane: &PoolV1PairForestLaneStateV1,
        output_lane: u8,
        result: &aspis_statement::pool_v1::PoolV1PairForestTerminalResultV1,
    ) -> Box<PoolV1PairForestTerminalCommonV1> {
        Box::new(PoolV1PairForestTerminalCommonV1 {
            master_account: master_account.to_bytes(),
            checkpoint_account: checkpoint_account.to_bytes(),
            selected_lane_account: lane_account.to_bytes(),
            output_lane,
            checkpoint_sequence: checkpoint.checkpoint_sequence,
            historical_global_anchor: checkpoint.global_root,
            lane_transition: aspis_statement::pool_v1::PoolV1PairLatePublicStatementV1 {
                live_snapshot: aspis_statement::pool_v1::PoolV1PairLiveSnapshotV1 {
                    pool: master_account.to_bytes(),
                    deployment_domain: master.identity.deployment_domain,
                    sequence: lane.tree.next_leaf_index,
                    next_pair_index: lane.tree.next_leaf_index,
                    current_root: lane.tree.root,
                    frontier: lane.tree.frontier,
                },
                candidate_afterstate: result.verified_afterstate,
            },
        })
    }

    #[inline(never)]
    fn transfer_terminal_statement_box_v1(
        common: Box<PoolV1PairForestTerminalCommonV1>,
        public: aspis_statement::pool_v1::PoolV1PrivateTransferPublicV1,
    ) -> Box<PoolV1PairForestTerminalStatementV1> {
        Box::new(PoolV1PairForestTerminalStatementV1::PrivateTransfer {
            common: *common,
            public,
        })
    }

    #[inline(never)]
    fn withdrawal_terminal_statement_box_v1(
        common: Box<PoolV1PairForestTerminalCommonV1>,
        public: aspis_statement::pool_v1::PoolV1WithdrawalPublicV1,
    ) -> Box<PoolV1PairForestTerminalStatementV1> {
        Box::new(PoolV1PairForestTerminalStatementV1::Withdrawal {
            common: *common,
            public,
        })
    }

    #[inline(never)]
    fn validate_authenticated_terminal_result_v1(
        master_account: &Pubkey,
        checkpoint_account: &Pubkey,
        lane_account: &Pubkey,
        master: &PoolV1PairForestMasterV1,
        checkpoint: &PoolV1PairForestCheckpointV1,
        lane: &PoolV1PairForestLaneStateV1,
        output_lane: u8,
        request: &PoolV1PairForestTerminalRequestV1,
        result: &aspis_statement::pool_v1::PoolV1PairForestTerminalResultV1,
    ) -> ProgramResult {
        let common = terminal_common_box_v1(
            master_account,
            checkpoint_account,
            lane_account,
            master,
            checkpoint,
            lane,
            output_lane,
            result,
        );
        let statement = match request.public {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(public) => {
                transfer_terminal_statement_box_v1(common, public)
            }
            PoolV1PairForestTerminalPaymentV1::Withdrawal(public) => {
                withdrawal_terminal_statement_box_v1(common, public)
            }
        };
        validate_pool_v1_pair_forest_terminal_result_against_statement_v1(&statement, result)
            .map_err(|_| PoolV1ProgramError::InvalidVerifierReturnData.into())
    }

    /// Exact field-wise form of the same result/statement binding after the Pool
    /// has authenticated the request, master, checkpoint, lane, verifier release
    /// and canonical ASR8 return bytes. It avoids allocating and validating a
    /// second ASF8 object while retaining every equality used by
    /// `validate_pool_v1_pair_forest_terminal_result_against_statement_v1`.
    #[cfg(feature = "pair-forest-direct-result-audit")]
    #[inline(never)]
    fn validate_pair_forest_terminal_result_direct_v1(
        request: &PoolV1PairForestTerminalRequestV1,
        master_account: &Pubkey,
        lane_account: &Pubkey,
        output_lane: u8,
        lane: &PoolV1PairForestLaneStateV1,
        result: &aspis_statement::pool_v1::PoolV1PairForestTerminalResultV1,
    ) -> ProgramResult {
        if result.transition_kind != request.public.transition_kind()
            || result.master_account != master_account.to_bytes()
            || result.selected_lane_account != lane_account.to_bytes()
            || result.output_lane != output_lane
            || result.nullifier != *request.public.nullifier()
            || lane.tree.next_leaf_index.checked_add(1)
                != Some(result.verified_afterstate.next_pair_index)
        {
            return Err(PoolV1ProgramError::InvalidVerifierReturnData.into());
        }
        Ok(())
    }

    #[inline(never)]
    fn next_lane_image_box_v1(
        lane: &PoolV1PairForestLaneStateV1,
        result: &aspis_statement::pool_v1::PoolV1PairForestTerminalResultV1,
    ) -> Result<Box<[u8; POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES]>, ProgramError> {
        let next_lane = Box::new(next_pair_forest_lane_v1(lane, result)?);
        #[cfg(feature = "pair-forest-source-result-invariant-audit")]
        let image = Box::new(encode_lane_from_authenticated_result_v1(&next_lane)?);
        #[cfg(not(feature = "pair-forest-source-result-invariant-audit"))]
        let image = Box::new(
            encode_pool_v1_pair_forest_lane_state_v1(&next_lane, &POOL_V1_PAIR_EMPTY_ROOTS)
                .map_err(|_| PoolV1ProgramError::StateHistoryMismatch)?,
        );
        Ok(image)
    }

    #[inline(never)]
    fn terminal_result_bytes_box_v1(
        result: &aspis_statement::pool_v1::PoolV1PairForestTerminalResultV1,
    ) -> Result<Box<[u8; POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES]>, ProgramError> {
        Ok(Box::new(
            encode_pool_v1_pair_forest_terminal_result_v1(result)
                .map_err(|_| PoolV1ProgramError::InvalidVerifierReturnData)?,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn process_pair_forest_terminal_with_verifier_v1<'info, R, V, S>(
        program_id: &Pubkey,
        accounts: &[AccountInfo<'info>],
        instruction_data: &[u8],
        current_slot: u64,
        rent: &Rent,
        runtime: &mut R,
        verify: V,
        set_return_data: S,
    ) -> ProgramResult
    where
        R: PoolCpiRuntimeV1,
        V: FnOnce(
            &Pubkey,
            &AccountInfo<'info>,
            &AccountInfo<'info>,
            &AccountInfo<'info>,
            &aspis_statement::pool_v1::VerifierPolicyV1,
            &[AccountInfo<'info>],
            &AccountInfo<'info>,
            &AccountInfo<'info>,
            Option<&AccountInfo<'info>>,
            &PoolV1PairForestTerminalRequestV1,
            u64,
        ) -> Result<AuthenticatedPairForestResultV1, ProgramError>,
        S: FnOnce(&[u8]),
    {
        let (request_bytes, hints) = split_pair_forest_terminal_bump_hints_v1(instruction_data)?;
        let request = decode_terminal_request_box_v1(request_bytes)?;
        let master_account = accounts.first().ok_or(ProgramError::NotEnoughAccountKeys)?;
        let checkpoint_account = accounts.get(1).ok_or(ProgramError::NotEnoughAccountKeys)?;
        let lane_account = accounts.get(2).ok_or(ProgramError::NotEnoughAccountKeys)?;
        let master = decode_terminal_master_box_v1(program_id, master_account)?;
        let checkpoint =
            decode_terminal_checkpoint_box_v1(program_id, master_account.key, checkpoint_account)?;
        let output_lane =
            aspis_statement::pool_v1::pool_v1_pair_forest_output_lane_v1(request.public.nullifier())
                .map_err(|_| PoolV1ProgramError::NonCanonicalLeaf)?;
        let lane =
            decode_terminal_lane_box_v1(program_id, master_account.key, output_lane, lane_account)?;
        validate_pair_forest_request_accounts_v1(
            program_id,
            master_account,
            checkpoint_account,
            lane_account,
            &master,
            &checkpoint,
            &lane,
            &request,
        )?;
        let withdrawal = matches!(
            request.public,
            PoolV1PairForestTerminalPaymentV1::Withdrawal(_)
        );
        if !withdrawal && (hints.vault_authority != 0 || hints.vault_token_account != 0) {
            // Canonical encoding: a transfer carries no custody hints.
            return Err(ProgramError::InvalidInstructionData);
        }
        let layout = plan_pair_forest_spend_layout_v1(program_id, accounts, &lane, withdrawal, hints)?;
        let payer = &accounts[layout.payer_index];
        let system_program_account = &accounts[layout.system_program_index];
        require_payer_and_system_program(payer, system_program_account)?;
        crate::pair_forest::require_delivery_carrier_v1(program_id, &accounts[layout.delivery_sysvar_index], &request)?;

        let marker = &accounts[layout.marker_index];
        let marker_payload = PoolV1NullifierMarkerV1 {
            transition_kind: request.public.transition_kind(),
            pool: master_account.key.to_bytes(),
            deployment_domain: master.identity.deployment_domain,
            nullifier: *request.public.nullifier(),
            retained_anchor_sequence: checkpoint.checkpoint_sequence,
            retained_anchor_root: checkpoint.global_root,
            verifier_profile: request.verifier_profile,
            verifier_release: request.verifier_release,
        };
        // B1: one seed hash and one address hash; no bump search.
        let planned_marker =
            plan_pair_forest_nullifier_marker_consumption_v1(program_id, marker, marker_payload)?;

        let withdrawal_plan =
            if let PoolV1PairForestTerminalPaymentV1::Withdrawal(public) = request.public {
                let token_accounts = &accounts[layout.token_start..layout.token_start + 5];
                require_token_program_account(&token_accounts[4])?;
                Some(plan_legacy_withdrawal_transfer_from_identity_v1(
                    program_id,
                    master_account.key,
                    &master.identity,
                    token_accounts,
                    &Pubkey::new_from_array(public.destination_token_account),
                    public.amount,
                    Some(hints.vault()),
                )?)
            } else {
                None
            };

        // Reserve the exact nullifier marker immediately before verifier CPI.
        // Solana rolls this System CPI back with every later write if
        // verification or settlement fails. The master PDA (authenticated by its
        // stored bump) is the `create_with_seed` base and signs; the re-check
        // authenticates the resulting owner, size, zero image and rent reserve.
        let master_bump = [master.bump];
        let master_signer_seeds: &[&[u8]] = &[
            POOL_V1_PAIR_FOREST_MASTER_SEED,
            &master.identity.asset_mint,
            &master_bump,
        ];
        let ready_marker = create_pair_forest_nullifier_marker_if_needed_v1(
            runtime,
            program_id,
            master_account,
            master_signer_seeds,
            marker,
            payer,
            system_program_account,
            planned_marker,
            rent,
        )?;

        let authenticated = verify(
            program_id,
            master_account,
            checkpoint_account,
            lane_account,
            &master.verifier_policy,
            &accounts[layout.registry_start..layout.registry_start + 2],
            &accounts[layout.verifier_index],
            &accounts[layout.proof_index],
            layout
                .verifier_checkpoint_index
                .map(|index| &accounts[index]),
            &request,
            current_slot,
        )?;
        let result = authenticated.value();
        #[cfg(not(feature = "pair-forest-direct-result-audit"))]
        validate_authenticated_terminal_result_v1(
            master_account.key,
            checkpoint_account.key,
            lane_account.key,
            &master,
            &checkpoint,
            &lane,
            output_lane,
            &request,
            result,
        )?;
        #[cfg(feature = "pair-forest-direct-result-audit")]
        validate_pair_forest_terminal_result_direct_v1(
            &request,
            master_account.key,
            lane_account.key,
            output_lane,
            &lane,
            result,
        )?;
        let next_lane_image = next_lane_image_box_v1(&lane, result)?;
        #[cfg(not(feature = "pair-forest-direct-result-audit"))]
        let result_bytes = terminal_result_bytes_box_v1(result)?;
        #[cfg(feature = "pair-forest-direct-result-audit")]
        let result_bytes = authenticated.exact_bytes();

        let writable_page = match layout.page {
            PairForestSpendPageV1::Genesis | PairForestSpendPageV1::SamePage(_) => &accounts[3],
            PairForestSpendPageV1::Rollover { next_index, .. } => &accounts[next_index],
        };
        let mut lane_data = lane_account.try_borrow_mut_data()?;
        let mut page_data = writable_page.try_borrow_mut_data()?;
        let mut marker_data = marker.try_borrow_mut_data()?;
        if let Some(plan) = withdrawal_plan {
            let token_accounts = &accounts[layout.token_start..layout.token_start + 5];
            let infos = exact_withdrawal_transfer_account_infos_v1(token_accounts)?;
            let bump = [plan.authority_bump];
            let seeds: &[&[u8]] = &[
                POOL_V1_VAULT_AUTHORITY_SEED,
                master_account.key.as_ref(),
                &bump,
            ];
            runtime.invoke_signed(&plan.instruction, &infos, &[seeds])?;
            validate_exact_withdrawal_delta_v1(token_accounts, &plan)?;
        }

        lane_data.copy_from_slice(next_lane_image.as_ref());
        match layout.page {
            PairForestSpendPageV1::Genesis => write_new_page_unchecked(
                &mut page_data,
                lane_account.key,
                0,
                0,
                &[lane.tree.root, result.verified_afterstate.next_root],
            ),
            PairForestSpendPageV1::SamePage(header) => append_roots_unchecked(
                &mut page_data,
                header,
                &[result.verified_afterstate.next_root],
            ),
            PairForestSpendPageV1::Rollover { page_number, .. } => write_new_page_unchecked(
                &mut page_data,
                lane_account.key,
                page_number,
                result.verified_afterstate.next_pair_index,
                &[result.verified_afterstate.next_root],
            ),
        }
        marker_data.copy_from_slice(&ready_marker.encoded_marker());
        set_return_data(result_bytes.as_ref());
        Ok(())
    }

    pub(crate) fn process_pair_forest_terminal_v1<'info, R: PoolCpiRuntimeV1>(
        program_id: &Pubkey,
        accounts: &[AccountInfo<'info>],
        instruction_data: &[u8],
        current_slot: u64,
        rent: &Rent,
        runtime: &mut R,
    ) -> ProgramResult {
        process_pair_forest_terminal_with_verifier_v1(
            program_id,
            accounts,
            instruction_data,
            current_slot,
            rent,
            runtime,
            dispatch_pair_forest_terminal_readonly_v1,
            solana_program::program::set_return_data,
        )
    }

    /// Audit-only Pool top-level ASF8 route. The supplied statement is decoded
    /// canonically to recover the compact registry/payment request, while the
    /// exact original 1,880 bytes are forwarded to the selected verifier. The
    /// selected verifier independently authenticates and reconstructs ASF8 before
    /// running the same proof and returning the same exact ASR8 settlement token.
    #[cfg(feature = "pair-forest-full-asf8-audit")]
    #[inline(never)]
    fn decode_terminal_statement_box_v1(
        instruction_data: &[u8],
    ) -> Result<Box<PoolV1PairForestTerminalStatementV1>, ProgramError> {
        Ok(Box::new(
            decode_pool_v1_pair_forest_terminal_statement_v1(instruction_data)
                .map_err(|_| ProgramError::InvalidInstructionData)?,
        ))
    }

    #[cfg(feature = "pair-forest-full-asf8-audit")]
    #[inline(never)]
    fn compact_request_from_terminal_statement_box_v1(
        program_id: &Pubkey,
        statement: &PoolV1PairForestTerminalStatementV1,
    ) -> Result<
        Box<[u8; aspis_statement::pool_v1::POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES]>,
        ProgramError,
    > {
        let public = match statement {
            PoolV1PairForestTerminalStatementV1::PrivateTransfer { public, .. } => {
                PoolV1PairForestTerminalPaymentV1::PrivateTransfer(*public)
            }
            PoolV1PairForestTerminalStatementV1::Withdrawal { public, .. } => {
                PoolV1PairForestTerminalPaymentV1::Withdrawal(*public)
            }
        };
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: aspis_statement::pool_v1::V7_POOL_PAIR_FOREST_TAG73_PROFILE_BINDING,
            verifier_release: aspis_statement::pool_v1::V7_POOL_PAIR_FOREST_TAG73_RELEASE_BINDING,
            pool_program: program_id.to_bytes(),
            public,
        };
        Ok(Box::new(
            encode_pool_v1_pair_forest_terminal_request_v1(&request)
                .map_err(|_| ProgramError::InvalidInstructionData)?,
        ))
    }

    #[cfg(feature = "pair-forest-full-asf8-audit")]
    #[inline(never)]
    pub(crate) fn process_pair_forest_terminal_full_asf8_v1<'info, R: PoolCpiRuntimeV1>(
        program_id: &Pubkey,
        accounts: &[AccountInfo<'info>],
        instruction_data: &[u8],
        current_slot: u64,
        rent: &Rent,
        runtime: &mut R,
    ) -> ProgramResult {
        // `statement || hints`: the verifier receives the exact statement only.
        let (statement_bytes, hints) = split_pair_forest_terminal_bump_hints_v1(instruction_data)?;
        let statement = decode_terminal_statement_box_v1(statement_bytes)?;
        let compact = compact_request_from_terminal_statement_box_v1(program_id, &statement)?;
        let compact_with_hints = encode_pair_forest_terminal_instruction_data_v1(compact.as_ref(), hints);
        process_pair_forest_terminal_with_verifier_v1(
            program_id,
            accounts,
            &compact_with_hints,
            current_slot,
            rent,
            runtime,
            |pool_program,
             master,
             checkpoint,
             lane,
             policy,
             registry_accounts,
             verifier_program,
             proof,
             verifier_checkpoint,
             request,
             slot| {
                super::pair_forest_dispatch::dispatch_pair_forest_terminal_full_asf8_readonly_v1(
                    pool_program,
                    master,
                    checkpoint,
                    lane,
                    policy,
                    registry_accounts,
                    verifier_program,
                    proof,
                    verifier_checkpoint,
                    request,
                    slot,
                    statement_bytes,
                )
            },
            solana_program::program::set_return_data,
        )
    }

    #[inline(never)]
    fn decode_forest_initialization_box_v1(
        instruction_data: &[u8],
    ) -> Result<Box<PoolInitializationV1>, ProgramError> {
        Ok(Box::new(decode_pair_forest_initialize_instruction_v1(
            instruction_data,
        )?))
    }

    #[inline(never)]
    fn forest_master_image_box_v1(
        expected_master: &Pubkey,
        initialization: &PoolInitializationV1,
        master_bump: u8,
    ) -> Result<Box<[u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES]>, ProgramError> {
        let master_state = Box::new(PoolV1PairForestMasterV1 {
            bump: master_bump,
            identity: PoolIdentityV1 {
                pool: expected_master.to_bytes(),
                asset_mint: initialization.asset_mint,
                token_program: initialization.token_program,
                asset_id: initialization.asset_id,
                deployment_domain: initialization.deployment_domain,
            },
            verifier_policy: initialization.verifier_policy,
            initialized_lane_mask: aspis_statement::pool_v1::POOL_V1_PAIR_FOREST_ALL_LANES_MASK,
            has_checkpoint: false,
            next_checkpoint_sequence: 0,
            last_checkpoint_lane_sequences: [0u64; POOL_V1_PAIR_FOREST_LANE_COUNT],
        });
        Ok(Box::new(
            encode_pool_v1_pair_forest_master_v1(&master_state)
                .map_err(|_| PoolV1ProgramError::StateHistoryMismatch)?,
        ))
    }

    #[inline(never)]
    fn genesis_lane_image_box_v1(
        expected_master: &Pubkey,
        lane_id: u8,
        lane_bump: u8,
    ) -> Result<Box<[u8; POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES]>, ProgramError> {
        let lane = Box::new(genesis_lane_state(expected_master, lane_id, lane_bump));
        Ok(Box::new(
            encode_pool_v1_pair_forest_lane_state_v1(&lane, &POOL_V1_PAIR_EMPTY_ROOTS)
                .map_err(|_| PoolV1ProgramError::StateHistoryMismatch)?,
        ))
    }

    /// Initialize
    /// `[master, lane_0, ..., lane_7, mint, vault, token_program, payer,
    /// system_program]`.
    /// Every program account is either a fresh System account at its canonical PDA
    /// or an exactly sized, zeroed, precreated Pool-owned account.
    pub(crate) fn process_pair_forest_initialize_with_runtime_v1<'info, R: PoolCpiRuntimeV1>(
        program_id: &Pubkey,
        accounts: &[AccountInfo<'info>],
        instruction_data: &[u8],
        rent: &Rent,
        runtime: &mut R,
    ) -> ProgramResult {
        require_exact_account_count(accounts, POOL_V1_PAIR_FOREST_INITIALIZE_ACCOUNT_COUNT)?;
        require_unique_accounts(accounts)?;
        let initialization = decode_forest_initialization_box_v1(instruction_data)?;
        let master = &accounts[FOREST_MASTER_ACCOUNT_INDEX];
        let lanes = &accounts[FOREST_FIRST_LANE_ACCOUNT_INDEX
            ..FOREST_FIRST_LANE_ACCOUNT_INDEX + POOL_V1_PAIR_FOREST_LANE_COUNT];
        let mint = &accounts[FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX];
        let vault = &accounts[FOREST_INIT_VAULT_ACCOUNT_INDEX];
        let token_program = &accounts[FOREST_INIT_TOKEN_PROGRAM_ACCOUNT_INDEX];
        let payer = &accounts[FOREST_INIT_PAYER_ACCOUNT_INDEX];
        let system_program_account = &accounts[FOREST_INIT_SYSTEM_ACCOUNT_INDEX];
        require_payer_and_system_program(payer, system_program_account)?;
        require_token_program_account(token_program)?;
        require_forest_mint_account(&initialization, mint)?;

        let (expected_master, master_bump) = pool_v1_pair_forest_master_address(program_id, mint.key);
        let master_preparation = plan_fresh_program_pda(
            master,
            program_id,
            &expected_master,
            POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
        )?;
        let vault_preparation =
            plan_vault_initialization(program_id, &expected_master, mint.key, vault)?;
        let mut lane_preparations =
            [FreshPdaPreparationV1::ProgramOwnedZeroed; POOL_V1_PAIR_FOREST_LANE_COUNT];
        let mut lane_bumps = [0u8; POOL_V1_PAIR_FOREST_LANE_COUNT];
        for lane in 0..POOL_V1_PAIR_FOREST_LANE_COUNT {
            let (expected_lane, bump) =
                pool_v1_pair_forest_lane_address(program_id, &expected_master, lane as u8)?;
            lane_preparations[lane] = plan_fresh_program_pda(
                &lanes[lane],
                program_id,
                &expected_lane,
                aspis_statement::pool_v1::POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES,
            )?;
            lane_bumps[lane] = bump;
        }

        // Freeze every program-owned output image before the first CPI.
        let master_image = forest_master_image_box_v1(&expected_master, &initialization, master_bump)?;
        let mut lane_images = Vec::with_capacity(POOL_V1_PAIR_FOREST_LANE_COUNT);
        for lane in 0..POOL_V1_PAIR_FOREST_LANE_COUNT {
            lane_images.push(genesis_lane_image_box_v1(
                &expected_master,
                lane as u8,
                lane_bumps[lane],
            )?);
        }

        if master_preparation == FreshPdaPreparationV1::CreateOrAllocateSystemOwned {
            let bump = [master_bump];
            let seeds: &[&[u8]] = &[POOL_V1_PAIR_FOREST_MASTER_SEED, mint.key.as_ref(), &bump];
            create_or_allocate_pda(
                runtime,
                payer,
                master,
                system_program_account,
                POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
                program_id,
                seeds,
            )?;
        }
        for lane in 0..POOL_V1_PAIR_FOREST_LANE_COUNT {
            if lane_preparations[lane] == FreshPdaPreparationV1::CreateOrAllocateSystemOwned {
                let lane_id = [lane as u8];
                let bump = [lane_bumps[lane]];
                let seeds: &[&[u8]] = &[
                    POOL_V1_PAIR_FOREST_LANE_SEED,
                    expected_master.as_ref(),
                    &lane_id,
                    &bump,
                ];
                create_or_allocate_pda(
                    runtime,
                    payer,
                    &lanes[lane],
                    system_program_account,
                    aspis_statement::pool_v1::POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES,
                    program_id,
                    seeds,
                )?;
            }
        }
        initialize_vault_account(
            runtime,
            program_id,
            &expected_master,
            mint,
            vault,
            token_program,
            payer,
            system_program_account,
            vault_preparation,
        )?;

        require_program_owned_zeroed(
            master,
            program_id,
            POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
            rent,
        )?;
        for lane in lanes {
            require_program_owned_zeroed(
                lane,
                program_id,
                aspis_statement::pool_v1::POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES,
                rent,
            )?;
        }

        // Acquire every mutable borrow before the first write. Runtime rollback
        // remains the outer atomicity boundary for preceding System CPIs.
        let mut master_data = master.try_borrow_mut_data()?;
        let mut lane_data = Vec::with_capacity(POOL_V1_PAIR_FOREST_LANE_COUNT);
        for lane in lanes {
            lane_data.push(lane.try_borrow_mut_data()?);
        }
        master_data.copy_from_slice(master_image.as_ref());
        for lane in 0..POOL_V1_PAIR_FOREST_LANE_COUNT {
            lane_data[lane].copy_from_slice(lane_images[lane].as_ref());
        }
        Ok(())
    }

    /// Create one permissionless coherent checkpoint from
    /// `[master, lane_0, ..., lane_7, checkpoint, payer, system_program]`.
    /// Lane accounts are read-only. Only the fresh immutable checkpoint and the
    /// master's checkpoint metadata are written.
    pub(crate) fn process_pair_forest_checkpoint_with_runtime_v1<'info, R: PoolCpiRuntimeV1>(
        program_id: &Pubkey,
        accounts: &[AccountInfo<'info>],
        instruction_data: &[u8],
        rent: &Rent,
        runtime: &mut R,
    ) -> ProgramResult {
        decode_pair_forest_checkpoint_instruction_v1(instruction_data)?;
        require_exact_account_count(accounts, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_COUNT)?;
        require_unique_accounts(accounts)?;
        let master = &accounts[FOREST_MASTER_ACCOUNT_INDEX];
        let lanes = &accounts[FOREST_FIRST_LANE_ACCOUNT_INDEX
            ..FOREST_FIRST_LANE_ACCOUNT_INDEX + POOL_V1_PAIR_FOREST_LANE_COUNT];
        let checkpoint = &accounts[FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX];
        let payer = &accounts[FOREST_CHECKPOINT_PAYER_ACCOUNT_INDEX];
        let system_program_account = &accounts[FOREST_CHECKPOINT_SYSTEM_ACCOUNT_INDEX];
        require_payer_and_system_program(payer, system_program_account)?;

        let planned = plan_pair_forest_checkpoint_accounts_v1(program_id, master, lanes, checkpoint)?;
        let preparation = plan_fresh_program_pda(
            checkpoint,
            program_id,
            &planned.checkpoint,
            POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
        )?;
        if preparation == FreshPdaPreparationV1::CreateOrAllocateSystemOwned {
            let checkpoint_state = decode_pool_v1_pair_forest_checkpoint_v1(&planned.checkpoint_image)
                .map_err(|_| PoolV1ProgramError::StateHistoryMismatch)?;
            let sequence_bytes = checkpoint_state.checkpoint_sequence.to_le_bytes();
            let bump_bytes = [checkpoint_state.bump];
            let seeds: &[&[u8]] = &[
                POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
                master.key.as_ref(),
                &sequence_bytes,
                &bump_bytes,
            ];
            create_or_allocate_pda(
                runtime,
                payer,
                checkpoint,
                system_program_account,
                POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
                program_id,
                seeds,
            )?;
        }
        require_program_owned_zeroed(
            checkpoint,
            program_id,
            POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
            rent,
        )?;

        let mut master_data = master.try_borrow_mut_data()?;
        let mut checkpoint_data = checkpoint.try_borrow_mut_data()?;
        checkpoint_data.copy_from_slice(&planned.checkpoint_image);
        master_data.copy_from_slice(&planned.next_master_image);
        Ok(())
    }

    /// Authenticate one retained immutable checkpoint account. Historical records
    /// remain valid after later checkpoints; no comparison to a mutable "latest"
    /// value is made here.
    pub fn decode_retained_pair_forest_checkpoint_account_v1(
        program_id: &Pubkey,
        expected_master: &Pubkey,
        account: &AccountInfo<'_>,
    ) -> Result<PoolV1PairForestCheckpointV1, ProgramError> {
        require_program_account(account, program_id, false)?;
        if account.is_signer {
            return Err(ProgramError::InvalidAccountData);
        }
        let checkpoint = decode_pool_v1_pair_forest_checkpoint_v1(&account.try_borrow_data()?)
            .map_err(|_| PoolV1ProgramError::InvalidAccountType)?;
        // B4: the checkpoint stores its canonical bump at byte 7 (as the R1
        // verifier adapter reads it); one `create_program_address` authenticates
        // this existing Pool-owned image (F6). A mismatch keeps the old error.
        if checkpoint.master != expected_master.to_bytes()
            || !crate::registry::stored_bump_address_matches(
                &[
                    POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
                    expected_master.as_ref(),
                    &checkpoint.checkpoint_sequence.to_le_bytes(),
                    &[checkpoint.bump],
                ],
                program_id,
                account.key,
            )
        {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        Ok(checkpoint)
    }

    }
}


// ---------------------------------------------------------------------------------------------------------------
// Withdrawal plan: `plan_legacy_withdrawal_transfer_from_identity_v1`
// ---------------------------------------------------------------------------------------------------------------
//
// Head: vault.rs `plan_legacy_withdrawal_transfer_from_identity_v1`, which calls the helpers
// `withdrawal_vault_authority_v1`, `withdrawal_vault_address_ok_v1` and `withdrawal_plan_from_checked_values_v1`
// (all private to vault.rs, so tested only through this composition, in the head's order).
// Frozen: the whole function `plan_legacy_withdrawal_transfer_from_identity_v1`, frozen vault.rs (see the mirror).

mod withdrawal {
    use super::*;
    use crate::vault::{pool_v1_vault_authority_address, pool_v1_vault_token_account_address, VaultBumpHintsV1};
    use aspis_core::field::M31;
    use aspis_statement::pool_v1::PoolIdentityV1;

    struct Case {
        program_id: Pubkey,
        pool: Pubkey,
        identity: PoolIdentityV1,
        fixtures: Vec<Fixture>,
        destination: Pubkey,
        amount: u32,
        hints: Option<VaultBumpHintsV1>,
        /// hold a mutable data borrow of this account across the call
        borrow_mut: Option<usize>,
    }

    fn token_data(mint: &Pubkey, authority: &Pubkey, amount: u64) -> Vec<u8> {
        let mut data = vec![0u8; LEGACY_SPL_TOKEN_ACCOUNT_BYTES];
        data[..32].copy_from_slice(mint.as_ref());
        data[32..64].copy_from_slice(authority.as_ref());
        data[64..72].copy_from_slice(&amount.to_le_bytes());
        data[108] = 1;
        data
    }

    fn mint_data(decimals: u8) -> Vec<u8> {
        let mut data = vec![0u8; LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES];
        data[44] = decimals;
        data[45] = 1;
        data
    }

    /// [mint, vault, destination, vault_authority, token_program], all as the planner accepts them.
    fn base(state: &mut u64, program_id: Pubkey, pda: &(Pubkey, u8, Pubkey, u8)) -> Case {
        let pool = pk(state);
        let (authority_key, authority_bump, vault_key, vault_bump) = *pda;
        let _ = (authority_key, authority_bump, vault_key, vault_bump);
        // the PDAs depend on the pool: recompute for this pool
        let (authority_key, authority_bump) = pool_v1_vault_authority_address(&program_id, &pool);
        let (vault_key, vault_bump) = pool_v1_vault_token_account_address(&program_id, &pool);
        let mint = pk(state);
        let destination = pk(state);
        let vault_amount = 1 + next(state) % 1_000_000;
        let identity = PoolIdentityV1 {
            pool: pool.to_bytes(),
            asset_mint: mint.to_bytes(),
            token_program: LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes(),
            asset_id: M31(4),
            deployment_domain: [5u8; 32],
        };
        let mut mint_fx = Fixture::new(mint, LEGACY_SPL_TOKEN_PROGRAM_ID, 1, mint_data((next(state) % 10) as u8));
        mint_fx.writable = false;
        let vault_fx = Fixture::new(vault_key, LEGACY_SPL_TOKEN_PROGRAM_ID, 1, token_data(&mint, &authority_key, vault_amount));
        let dest_fx = Fixture::new(
            destination,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            1,
            token_data(&mint, &pk(state), next(state) % 1_000),
        );
        let mut authority_fx = Fixture::new(authority_key, system_program::id(), 0, Vec::new());
        authority_fx.writable = false;
        let mut token_fx = Fixture::new(LEGACY_SPL_TOKEN_PROGRAM_ID, bpf_loader::id(), 1, Vec::new());
        token_fx.writable = false;
        token_fx.executable = true;
        let amount = 1 + (next(state) % (vault_amount.min(u32::MAX as u64))) as u32;
        let hints = match next(state) % 3 {
            0 => None,
            _ => Some(VaultBumpHintsV1 { vault_authority: authority_bump, vault_token_account: vault_bump }),
        };
        Case {
            program_id,
            pool,
            identity,
            fixtures: vec![mint_fx, vault_fx, dest_fx, authority_fx, token_fx],
            destination,
            amount,
            hints,
            borrow_mut: None,
        }
    }

    const TOKEN_OFFSETS: [usize; 12] = [0, 31, 32, 63, 64, 71, 72, 73, 108, 109, 121, 129];

    fn mutate_case(c: &mut Case, state: &mut u64, kind: usize, which: usize) {
        let keys: Vec<Pubkey> = c.fixtures.iter().map(|f| f.key).collect();
        let kind = if c.fixtures.is_empty() && kind % 24 <= 14 { 15 } else { kind };
        match kind % 24 {
            0..=13 => {
                let a = which % c.fixtures.len();
                mutate_fixture(&mut c.fixtures[a], next(state) as usize, state, &keys, &TOKEN_OFFSETS);
            }
            14 => {
                // a mutation of one account chosen by `which`, with a given op
                let a = which % c.fixtures.len();
                mutate_fixture(&mut c.fixtures[a], which / 5, state, &keys, &TOKEN_OFFSETS);
            }
            15 => c.amount = [0, 1, u32::MAX, next(state) as u32][(next(state) % 4) as usize],
            16 => c.destination = pk(state),
            17 => c.hints = None,
            18 => {
                c.hints = Some(VaultBumpHintsV1 {
                    vault_authority: (next(state) % 256) as u8,
                    vault_token_account: (next(state) % 256) as u8,
                })
            }
            19 => {
                if let Some(h) = c.hints.as_mut() {
                    h.vault_authority = h.vault_authority.wrapping_add(1)
                }
            }
            20 => {
                if let Some(h) = c.hints.as_mut() {
                    h.vault_token_account = h.vault_token_account.wrapping_sub(1)
                }
            }
            21 => c.identity.token_program = pk(state).to_bytes(),
            22 => c.identity.asset_mint = pk(state).to_bytes(),
            _ => {
                // balances at the boundary: vault amount around the amount; destination near u64::MAX
                let which_acc = if next(state) % 2 == 0 { 1 } else { 2 };
                let value = match next(state) % 5 {
                    0 => u64::from(c.amount),
                    1 => u64::from(c.amount).wrapping_sub(1),
                    2 => u64::MAX,
                    3 => u64::MAX - u64::from(c.amount) + 1,
                    _ => u64::MAX - u64::from(c.amount),
                };
                if which_acc < c.fixtures.len() && c.fixtures[which_acc].data.len() >= 72 {
                    c.fixtures[which_acc].data[64..72].copy_from_slice(&value.to_le_bytes());
                }
            }
        }
        if next(state) % 16 == 0 && !c.fixtures.is_empty() {
            c.borrow_mut = Some((next(state) as usize) % c.fixtures.len());
        }
        // slice length changes
        match next(state) % 40 {
            0 => {
                c.fixtures.pop();
            }
            1 => {
                if let Some(f) = c.fixtures.first().cloned() {
                    c.fixtures.push(f);
                }
            }
            2 => c.fixtures.clear(),
            3 => {
                let n = (next(state) % 5) as usize;
                c.fixtures.truncate(n)
            }
            4 => {
                let a = (next(state) % 5) as usize;
                let b = (next(state) % 5) as usize;
                if a < c.fixtures.len() && b < c.fixtures.len() {
                    c.fixtures.swap(a, b)
                }
            }
            _ => {}
        }
    }

    fn run_head(c: &Case) -> Run {
        let mut fixtures = c.fixtures.clone();
        let infos = infos_of(&mut fixtures);
        let _held = c.borrow_mut.filter(|i| *i < infos.len()).map(|i| infos[i].try_borrow_mut_data());
        let outcome = quiet(|| {
            crate::vault::plan_legacy_withdrawal_transfer_from_identity_v1(
                &c.program_id,
                &c.pool,
                &c.identity,
                &infos,
                &c.destination,
                c.amount,
                c.hints,
            )
        });
        drop(_held);
        Run { outcome: outcome.map(|r| format!("{r:?}")), accounts: snapshot(&infos), calls: Vec::new() }
    }

    fn run_frozen(c: &Case) -> Run {
        let mut fixtures = c.fixtures.clone();
        let infos = infos_of(&mut fixtures);
        let _held = c.borrow_mut.filter(|i| *i < infos.len()).map(|i| infos[i].try_borrow_mut_data());
        let hints = c.hints;
        let frozen_hints = hints.map(|h| frozen::vault::VaultBumpHintsV1 {
            vault_authority: h.vault_authority,
            vault_token_account: h.vault_token_account,
        });
        let outcome = quiet(|| {
            frozen::vault::plan_legacy_withdrawal_transfer_from_identity_v1(
                &c.program_id,
                &c.pool,
                &c.identity,
                &infos,
                &c.destination,
                c.amount,
                frozen_hints,
            )
        });
        drop(_held);
        Run { outcome: outcome.map(|r| format!("{r:?}")), accounts: snapshot(&infos), calls: Vec::new() }
    }

    fn label(run: &Run) -> String {
        match &run.outcome {
            Ok(text) if text.starts_with("Ok(") => "Ok".into(),
            Ok(text) => text.clone(),
            Err(p) => (*p).into(),
        }
    }

    #[test]
    fn withdrawal_plan_agrees_with_the_frozen_body() {
        let _gate = gate();
        let program_id = Pubkey::new_from_array([42u8; 32]);
        let dummy = (Pubkey::default(), 0u8, Pubkey::default(), 0u8);
        let mut state = 0x5eed_0001u64;
        let mut tally = Tally::default();
        let mut cases = 0usize;
        let mut known: Vec<String> = Vec::new();
        let mut check = |c: &Case, tally: &mut Tally, cases: &mut usize| {
            let (h, f) = (run_head(c), run_frozen(c));
            if h != f {
                // FINDING W1 (recorded, not hidden): with a MUTABLE data borrow held on the vault authority account,
                // the head's `data_is_empty()` read, moved before the helper's checks (its comment says it "cannot
                // fail"), panics (RefCell) where the frozen chain returns InvalidVaultAuthority from an earlier
                // disjunct. Anything else that differs fails the test.
                let authority_error = format!("Ok(\"Err({})\")", code(PoolV1ProgramError::InvalidVaultAuthority));
                let is_w1 = c.borrow_mut == Some(3)
                    && h.outcome == Err("panic")
                    && format!("{:?}", f.outcome).contains(&code(PoolV1ProgramError::InvalidVaultAuthority))
                    && h.accounts == f.accounts;
                let _ = authority_error;
                assert!(
                    is_w1,
                    "withdrawal plan differs from the frozen body\nhints={:?} amount={} borrow_mut={:?}\nhead={:?}\nfrozen={:?}",
                    c.hints, c.amount, c.borrow_mut, h.outcome, f.outcome
                );
                known.push(format!("hints={:?} amount={} authority borrowed mutably: head panic, frozen {:?}", c.hints, c.amount, f.outcome));
            }
            tally.add(label(&f));
            *cases += 1;
        };
        // 1. systematic sweep: every single mutation kind on every account, on 6 fresh bases.
        for round in 0..6 {
            for kind in 0..24 {
                for which in 0..5 * 19 {
                    let mut c = base(&mut state, program_id, &dummy);
                    if round % 2 == 1 {
                        c.hints = None
                    }
                    mutate_case(&mut c, &mut state, kind, which);
                    check(&c, &mut tally, &mut cases);
                }
            }
        }
        // 2. random compositions of one to four mutations
        for _ in 0..4_000 {
            let mut c = base(&mut state, program_id, &dummy);
            for _ in 0..1 + (next(&mut state) % 4) {
                let kind = next(&mut state) as usize;
                let which = next(&mut state) as usize;
                mutate_case(&mut c, &mut state, kind, which);
            }
            check(&c, &mut tally, &mut cases);
        }
        // 3. unmutated bases (accepted)
        for _ in 0..200 {
            let c = base(&mut state, program_id, &dummy);
            check(&c, &mut tally, &mut cases);
        }
        tally.show("withdrawal plan");
        std::println!("withdrawal plan: {} cases differ (finding W1), first: {:?}", known.len(), known.first());
        assert!(!known.is_empty(), "W1 not reproduced (expected: authority borrowed mutably, an earlier disjunct fails)");
        assert_eq!(cases, 6 * 24 * 95 + 4_000 + 200);
        for e in [
            PoolV1ProgramError::InvalidWithdrawalAmount,
            PoolV1ProgramError::InvalidTokenProgram,
            PoolV1ProgramError::InvalidMint,
            PoolV1ProgramError::InvalidTokenAccount,
            PoolV1ProgramError::InvalidVaultAuthority,
            PoolV1ProgramError::InvalidDestinationTokenAccount,
            PoolV1ProgramError::InvalidVaultTokenAddress,
            PoolV1ProgramError::UnsupportedTokenConfiguration,
            PoolV1ProgramError::InsufficientVaultFunds,
            PoolV1ProgramError::ArithmeticOverflow,
        ] {
            let needle = format!("Err({})", code(e));
            assert!(tally.0.keys().any(|k| *k == needle), "rejection path not exercised: {needle}");
        }
        assert!(tally.count("Ok") >= 150);
        assert!(tally.0.keys().any(|k| k.contains("NotEnoughAccountKeys")));
        assert!(tally.0.keys().any(|k| k.contains("InvalidArgument")));
        assert!(tally.count("panic") > 0, "no borrowed-account panic case reached");
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Handler scaffolding shared by the initialize, deposit, checkpoint and settlement differentials
// ---------------------------------------------------------------------------------------------------------------

mod handlers {
    use super::*;

    /// One handler input: accounts, instruction data, the CPI model's failing call, and an optional held borrow.
    #[derive(Clone)]
    pub(super) struct Hcase {
        pub fixtures: Vec<Fixture>,
        pub data: Vec<u8>,
        pub fail_at: Option<usize>,
        /// (account index, mutable): hold a data borrow of this account across the call
        pub hold: Option<(usize, bool)>,
        pub slot: u64,
    }

    /// Which implementation to run. A handler is a closure over the infos, the data and the model CPI.
    pub(super) fn run(
        c: &Hcase,
        f: impl FnOnce(&[AccountInfo<'_>], &[u8], &mut Sim) -> ProgramResult,
    ) -> Run {
        let mut fixtures = c.fixtures.clone();
        let infos = infos_of(&mut fixtures);
        let mut sim = Sim::new(c.fail_at);
        let held_mut;
        let held_shared;
        match c.hold {
            Some((i, true)) if i < infos.len() => {
                held_mut = infos[i].try_borrow_mut_data().ok();
                held_shared = None;
            }
            Some((i, false)) if i < infos.len() => {
                held_mut = None;
                held_shared = infos[i].try_borrow_data().ok();
            }
            _ => {
                held_mut = None;
                held_shared = None;
            }
        }
        let outcome = quiet(|| f(&infos, &c.data, &mut sim));
        drop(held_mut);
        drop(held_shared);
        Run {
            outcome: outcome.map(|r| format!("{r:?}")),
            accounts: snapshot(&infos),
            calls: sim.mock.calls.clone(),
        }
    }

    pub(super) fn label(r: &Run) -> String {
        match &r.outcome {
            Ok(t) => t.clone(),
            Err(p) => (*p).into(),
        }
    }

    pub(super) fn describe(r: &Run) -> String {
        format!("{:?} calls={}", r.outcome, r.calls.len())
    }

    /// First difference between two runs, as text (accounts are compared field by field).
    pub(super) fn diff(h: &Run, f: &Run) -> String {
        let mut out = format!("outcome head={:?} frozen={:?}; calls head={} frozen={}", h.outcome, f.outcome, h.calls.len(), f.calls.len());
        if h.calls != f.calls {
            for (i, (a, b)) in h.calls.iter().zip(f.calls.iter()).enumerate() {
                if a != b {
                    out += &format!("\n first differing call {i}:\n  head  {a}\n  frozen {b}");
                    break;
                }
            }
        }
        for (i, (a, b)) in h.accounts.iter().zip(f.accounts.iter()).enumerate() {
            if a != b {
                let (ka, oa, la, da, sa, wa, ea) = a;
                let (_, ob, lb, db, sb, wb, eb) = b;
                let first = da.iter().zip(db.iter()).position(|(x, y)| x != y);
                out += &format!(
                    "\n account {i} {ka}: owner {}/{} lamports {la}/{lb} data len {}/{} first differing byte {:?} flags {}{}{}/{}{}{}",
                    oa == ob,
                    true,
                    da.len(),
                    db.len(),
                    first,
                    *sa as u8,
                    *wa as u8,
                    *ea as u8,
                    *sb as u8,
                    *wb as u8,
                    *eb as u8
                );
                break;
            }
        }
        out
    }

    /// FINDING class "borrow ordering under a held borrow": with a data borrow held on one account by the caller, the frozen
    /// run returns AccountBorrowFailed, the head run returns an error (the same, or one raised by the later call it made),
    /// the frozen calls are a prefix of the head's calls, and the
    /// runs differ only in the data bytes of accounts (same key, owner, lamports, flags, data length). The frozen
    /// handlers acquired every mutable data borrow before their token CPI and before their first data write; the
    /// head takes each borrow inside the write boundary, after the token CPI and after earlier writes. So the head
    /// can make the token CPI, or write a prefix of its data writes, before the borrow fails. The error is the same,
    /// the Solana runtime discards a failed instruction's account changes, and the Pool holds no borrow of its own
    /// at those points (it is the only code that runs in the invocation).
    pub(super) fn partial_write_only(c: &Hcase, h: &Run, f: &Run) -> bool {
        c.hold.is_some()
            && f.outcome == Ok(format!("{:?}", Err::<(), _>(ProgramError::AccountBorrowFailed)))
            && matches!(&h.outcome, Ok(text) if text.starts_with("Err("))
            && f.calls.len() <= h.calls.len()
            && h.calls[..f.calls.len()] == f.calls[..]
            && h.accounts.len() == f.accounts.len()
            && h.accounts.iter().zip(f.accounts.iter()).all(|(a, b)| {
                a == b || (a.0 == b.0 && a.1 == b.1 && a.2 == b.2 && a.3.len() == b.3.len() && a.4 == b.4 && a.5 == b.5 && a.6 == b.6)
            })
    }

    pub(super) fn tweak_data(data: &mut Vec<u8>, state: &mut u64) {
        match next(state) % 6 {
            0 => {
                data.pop();
            }
            1 => data.push(0),
            2 => {
                if !data.is_empty() {
                    let at = (next(state) as usize) % data.len();
                    data[at] ^= 1 << (next(state) % 8);
                }
            }
            3 => data.truncate((next(state) as usize) % (data.len() + 1)),
            4 => data.clear(),
            _ => {
                if !data.is_empty() {
                    let at = (next(state) as usize) % data.len();
                    data[at] = data[at].wrapping_add(1);
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Initialize: `process_pair_forest_initialize_with_runtime_v1` (head: create stage, zeroed stage, write stage)
// ---------------------------------------------------------------------------------------------------------------
//
// Head: pair_forest.rs `process_pair_forest_initialize_with_runtime_v1`, composing `plan_initialize_accounts_v1`,
// `create_initialize_accounts_v1`, `require_initialize_accounts_zeroed_v1` and `write_initialize_accounts_v1`
// (`initialize_writes_fit_v1`). Frozen: the whole function of the same name in frozen pair_forest.rs.

mod initialize {
    use super::{handlers::*, *};
    use crate::{
        pair_forest::{
            encode_pair_forest_initialize_instruction_v1, pool_v1_pair_forest_lane_address, pool_v1_pair_forest_master_address,
        },
        state::PoolInitializationV1,
        vault::{pool_v1_vault_authority_address, pool_v1_vault_token_account_address},
    };
    use aspis_core::field::M31;
    use aspis_statement::pool_v1::{VerifierPolicyV1, POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES};

    pub(super) fn initialization(mint: Pubkey) -> PoolInitializationV1 {
        PoolInitializationV1 {
            asset_mint: mint.to_bytes(),
            token_program: LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes(),
            asset_id: M31(4),
            deployment_domain: [5u8; 32],
            verifier_policy: VerifierPolicyV1 {
                flags: 1,
                registry_program: [6u8; 32],
                registry_authority: [0u8; 32],
                policy_binding: [7u8; 32],
            },
        }
    }

    pub(super) fn mint_account(mint: Pubkey) -> Fixture {
        let mut data = vec![0u8; LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES];
        data[45] = 1;
        let mut f = Fixture::new(mint, LEGACY_SPL_TOKEN_PROGRAM_ID, 1, data);
        f.writable = false;
        f
    }

    pub(super) fn token_program_account() -> Fixture {
        let mut f = Fixture::new(LEGACY_SPL_TOKEN_PROGRAM_ID, bpf_loader::id(), 1, Vec::new());
        f.writable = false;
        f.executable = true;
        f
    }

    pub(super) fn payer_account(state: &mut u64) -> Fixture {
        let mut f = Fixture::new(pk(state), system_program::id(), 1_000_000_000_000, Vec::new());
        f.signer = true;
        f
    }

    pub(super) fn system_program_account() -> Fixture {
        let mut f = Fixture::new(system_program::id(), native_loader::id(), 1, Vec::new());
        f.writable = false;
        f.executable = true;
        f
    }

    /// One program account in a chosen starting state: fresh (system, empty), prefunded, precreated, or damaged.
    pub(super) fn starting_state(state: &mut u64, key: Pubkey, owner: Pubkey, len: usize, zero_data: Vec<u8>) -> Fixture {
        let rent = rent_for(len);
        match next(state) % 14 {
            0..=5 => Fixture::new(key, system_program::id(), 0, Vec::new()),
            6 => Fixture::new(key, system_program::id(), 1, Vec::new()),
            7 => Fixture::new(key, system_program::id(), rent - 1, Vec::new()),
            8 => Fixture::new(key, system_program::id(), rent, Vec::new()),
            9 => Fixture::new(key, system_program::id(), rent + 1 + next(state) % 5, Vec::new()),
            10 | 11 => Fixture::new(key, owner, rent, zero_data),
            12 => {
                let mut d = zero_data;
                match next(state) % 4 {
                    0 => d.push(0),
                    1 => {
                        d.pop();
                    }
                    2 => {
                        let at = (next(state) as usize) % d.len().max(1);
                        if !d.is_empty() {
                            d[at] = 1;
                        }
                    }
                    _ => {}
                }
                let lamports = if next(state) % 2 == 0 { rent } else { rent - 1 };
                Fixture::new(key, owner, lamports, d)
            }
            _ => Fixture::new(key, if next(state) % 2 == 0 { pk(state) } else { system_program::id() }, rent, zero_data),
        }
    }

    pub(super) fn base(state: &mut u64, program_id: &Pubkey) -> (Vec<Fixture>, Vec<u8>) {
        let mint = pk(state);
        let master = pool_v1_pair_forest_master_address(program_id, &mint).0;
        let mut accounts = Vec::new();
        accounts.push(starting_state(state, master, *program_id, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES, vec![0u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES]));
        for lane in 0..8u8 {
            let key = pool_v1_pair_forest_lane_address(program_id, &master, lane).unwrap().0;
            accounts.push(starting_state(state, key, *program_id, POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES, vec![0u8; POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES]));
        }
        accounts.push(mint_account(mint));
        let vault_key = pool_v1_vault_token_account_address(program_id, &master).0;
        let authority = pool_v1_vault_authority_address(program_id, &master).0;
        let vault = match next(state) % 6 {
            0..=3 => Fixture::new(vault_key, system_program::id(), 0, Vec::new()),
            4 => Fixture::new(vault_key, system_program::id(), 1 + next(state) % rent_for(LEGACY_SPL_TOKEN_ACCOUNT_BYTES), Vec::new()),
            _ => {
                let mut data = vec![0u8; LEGACY_SPL_TOKEN_ACCOUNT_BYTES];
                data[..32].copy_from_slice(mint.as_ref());
                data[32..64].copy_from_slice(authority.as_ref());
                data[108] = 1;
                if next(state) % 4 == 0 {
                    let at = (next(state) as usize) % data.len();
                    data[at] ^= 1;
                }
                Fixture::new(vault_key, LEGACY_SPL_TOKEN_PROGRAM_ID, rent_for(LEGACY_SPL_TOKEN_ACCOUNT_BYTES), data)
            }
        };
        accounts.push(vault);
        accounts.push(token_program_account());
        accounts.push(payer_account(state));
        accounts.push(system_program_account());
        let data = encode_pair_forest_initialize_instruction_v1(&initialization(mint)).unwrap().to_vec();
        (accounts, data)
    }

    pub(super) fn head(program_id: Pubkey) -> impl Fn(&[AccountInfo<'_>], &[u8], &mut Sim) -> ProgramResult {
        move |infos, data, sim| crate::pair_forest::process_pair_forest_initialize_with_runtime_v1(&program_id, infos, data, &Rent::default(), sim)
    }

    pub(super) fn frozen_fn(program_id: Pubkey) -> impl Fn(&[AccountInfo<'_>], &[u8], &mut Sim) -> ProgramResult {
        move |infos, data, sim| frozen::pair_forest::process_pair_forest_initialize_with_runtime_v1(&program_id, infos, data, &Rent::default(), sim)
    }

    fn mutate_case(state: &mut u64, fixtures: &mut Vec<Fixture>, data: &mut Vec<u8>) {
        let keys: Vec<Pubkey> = fixtures.iter().map(|f| f.key).collect();
        match next(state) % 12 {
            0 => tweak_data(data, state),
            1 => {
                fixtures.pop();
            }
            2 => {
                let f = fixtures[(next(state) as usize) % fixtures.len()].clone();
                fixtures.push(f);
            }
            3 => {
                let (a, b) = ((next(state) as usize) % fixtures.len(), (next(state) as usize) % fixtures.len());
                fixtures.swap(a, b);
            }
            _ => {
                let at = (next(state) as usize) % fixtures.len();
                let op = next(state) as usize;
                mutate_fixture(&mut fixtures[at], op, state, &keys, &[0, 1, 32, 33, 64, 108, 4095]);
            }
        }
    }

    #[derive(Default)]
    struct Stats {
        tally: Tally,
        calls_hist: BTreeMap<usize, usize>,
        cases: usize,
        partial: usize,
        first_partial: Option<String>,
        first_det: Option<String>,
    }

    fn check(stats: &mut Stats, program_id: Pubkey, c: &Hcase, what: &str) {
        let (h, f) = (run(c, head(program_id)), run(c, frozen_fn(program_id)));
        if h != f {
            assert!(
                partial_write_only(c, &h, &f),
                "initialize differs from the frozen body ({what}, fail_at {:?}, hold {:?}): {}",
                c.fail_at, c.hold, diff(&h, &f)
            );
            stats.partial += 1;
            if what.starts_with("held borrow") && stats.first_det.is_none() {
                stats.first_det = Some(String::from(what));
            }
            if stats.first_partial.is_none() {
                stats.first_partial = Some(format!("{what}, hold {:?}, fail_at {:?}", c.hold, c.fail_at));
            }
        }
        stats.tally.add(label(&f));
        *stats.calls_hist.entry(f.calls.len()).or_insert(0) += 1;
        stats.cases += 1;
    }

    #[test]
    fn initialize_agrees_with_the_frozen_body() {
        let _gate = gate();
        let _rent = crate::processor::x2f_test_support::rent_stub();
        let program_id = Pubkey::new_from_array([7u8; 32]);
        let mut state = 0x1a17_0001u64;
        let mut stats = Stats::default();
        // 1. random bases with zero to three mutations, a failing CPI in one case of four, a held borrow in one of twenty
        let n1 = 6_000usize;
        for case in 0..n1 {
            let (mut fixtures, mut data) = base(&mut state, &program_id);
            let mutations = if case % 4 == 0 { 0 } else { 1 + (next(&mut state) % 3) as usize };
            for _ in 0..mutations {
                mutate_case(&mut state, &mut fixtures, &mut data);
            }
            let fail_at = if next(&mut state) % 4 == 0 { Some((next(&mut state) % 30) as usize) } else { None };
            let hold = if next(&mut state) % 20 == 0 { Some(((next(&mut state) as usize) % 14, next(&mut state) % 2 == 0)) } else { None };
            check(&mut stats, program_id, &Hcase { fixtures, data, fail_at, hold, slot: 0 }, &format!("random case {case}"));
        }
        // 2. unmutated bases with a borrow held on each of the 14 accounts, shared and mutable
        let n2 = 150usize;
        for case in 0..n2 {
            let (fixtures, data) = base(&mut state, &program_id);
            for account in 0..14 {
                for mutable in [false, true] {
                    check(&mut stats, program_id, &Hcase { fixtures: fixtures.clone(), data: data.clone(), fail_at: None, hold: Some((account, mutable)), slot: 0 }, &format!("held borrow case {case} account {account} mutable {mutable}"));
                }
            }
        }
        // 3. unmutated bases with the CPI model failing at each call index up to 24
        let n3 = 120usize;
        for case in 0..n3 {
            let (fixtures, data) = base(&mut state, &program_id);
            for at in 0..25 {
                check(&mut stats, program_id, &Hcase { fixtures: fixtures.clone(), data: data.clone(), fail_at: Some(at), hold: None, slot: 0 }, &format!("fail case {case} at {at}"));
            }
        }
        stats.tally.show("initialize");
        std::println!(
            "initialize: {} cases differ only as FINDING I1 (borrow ordering under a held borrow), first: {:?}",
            stats.partial, stats.first_partial
        );
        std::println!("initialize: first deterministic reproducer: {:?}", stats.first_det);
        std::println!("initialize: CPI calls per run {:?}", stats.calls_hist);
        assert_eq!(stats.cases, n1 + n2 * 28 + n3 * 25);
        assert!(stats.partial > 0 && stats.first_det.is_some(), "I1 not reproduced");
        assert!(stats.tally.count("Ok(())") >= 300, "too few accepted runs");
        assert!(stats.calls_hist.get(&0).copied().unwrap_or(0) > 0 && stats.calls_hist.keys().any(|k| *k >= 11), "creation paths not covered");
        for e in [
            PoolV1ProgramError::InvalidPayer,
            PoolV1ProgramError::InvalidSystemProgram,
            PoolV1ProgramError::InvalidTokenProgram,
            PoolV1ProgramError::InvalidFreshAccount,
            PoolV1ProgramError::InvalidVaultTokenAddress,
            PoolV1ProgramError::UnsupportedTokenConfiguration,
        ] {
            let needle = format!("Err({})", code(e));
            assert!(stats.tally.0.keys().any(|k| *k == needle), "rejection path not exercised: {needle}");
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Deposit: `process_pair_forest_deposit_with_runtime_v1`
// ---------------------------------------------------------------------------------------------------------------
//
// Head: pair_forest.rs `process_pair_forest_deposit_with_runtime_v1`, composing `load_deposit_inputs_v1`,
// `select_deposit_page_mode_v1`, `plan_deposit_transfer_v1`, `prepare_deposit_writable_page_v1`,
// `settle_deposit_transfer_v1` and `write_deposit_accounts_v1` (with `deposit_page_write_v1`, `write_root_page_v1`,
// `write_range_fits_v1`, `root_page_write_fits_v1`). Frozen: the whole function of the same name in frozen
// pair_forest.rs, which holds the page writes (`write_new_page_unchecked` / `append_roots_unchecked`) inline.

mod deposit {
    use super::{handlers::*, initialize, *};
    use crate::{
        deposit::DepositRequestV1,
        empty_roots::POOL_V1_PAIR_EMPTY_ROOTS,
        history::{pool_v1_root_page_address, write_new_page_unchecked},
        pair_forest::{encode_pair_forest_deposit_instruction_v1, pool_v1_pair_forest_lane_address, pool_v1_pair_forest_master_address},
        vault::{pool_v1_vault_authority_address, pool_v1_vault_token_account_address},
    };
    use aspis_core::field::M31;
    use aspis_statement::{
        pool_v1::{
            encode_pool_v1_pair_forest_lane_state_v1, encode_pool_v1_pair_forest_master_v1, pool_v1_note_commitment,
            pool_v1_pair_forest_deposit_lane_v1, IncrementalMerkleTreeV1, PoolIdentityV1, PoolV1PairForestLaneStateV1,
            PoolV1PairForestMasterV1, VerifierPolicyV1, POOL_V1_PAIR_FOREST_ALL_LANES_MASK, POOL_V1_PAIR_TREE_DEPTH,
            POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
        },
        poseidon2::Digest,
    };

    pub(super) fn digest(seed: u32) -> Digest {
        core::array::from_fn(|index| M31(seed + 13 * index as u32))
    }

    /// `trees[k]` is the lane tree after `k` leaves, for `k` in `0..=256`.
    pub(super) fn trees() -> Vec<IncrementalMerkleTreeV1> {
        let mut trees = Vec::with_capacity(257);
        trees.push(IncrementalMerkleTreeV1 {
            next_leaf_index: 0,
            root: POOL_V1_PAIR_EMPTY_ROOTS[POOL_V1_PAIR_TREE_DEPTH],
            frontier: core::array::from_fn(|level| POOL_V1_PAIR_EMPTY_ROOTS[level]),
        });
        for k in 1..=256u32 {
            let next = trees[k as usize - 1].append_one_with_empty_roots(digest(10_000 + k), &POOL_V1_PAIR_EMPTY_ROOTS).unwrap().0;
            trees.push(next);
        }
        trees
    }

    pub(super) fn master_state(program_id: &Pubkey, mint: &Pubkey) -> (Pubkey, PoolV1PairForestMasterV1) {
        let (key, bump) = pool_v1_pair_forest_master_address(program_id, mint);
        (
            key,
            PoolV1PairForestMasterV1 {
                bump,
                identity: PoolIdentityV1 {
                    pool: key.to_bytes(),
                    asset_mint: mint.to_bytes(),
                    token_program: LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes(),
                    asset_id: M31(4),
                    deployment_domain: [5u8; 32],
                },
                verifier_policy: VerifierPolicyV1 {
                    flags: 1,
                    registry_program: [6u8; 32],
                    registry_authority: [0u8; 32],
                    policy_binding: [7u8; 32],
                },
                initialized_lane_mask: POOL_V1_PAIR_FOREST_ALL_LANES_MASK,
                has_checkpoint: false,
                next_checkpoint_sequence: 0,
                last_checkpoint_lane_sequences: [0u64; 8],
            },
        )
    }

    pub(super) fn lane_image(program_id: &Pubkey, master: &Pubkey, lane_id: u8, tree: &IncrementalMerkleTreeV1) -> Vec<u8> {
        let bump = pool_v1_pair_forest_lane_address(program_id, master, lane_id).unwrap().1;
        encode_pool_v1_pair_forest_lane_state_v1(
            &PoolV1PairForestLaneStateV1 { bump, master: master.to_bytes(), lane_id, tree: tree.clone() },
            &POOL_V1_PAIR_EMPTY_ROOTS,
        )
        .unwrap()
        .to_vec()
    }

    /// The root-history page `page_number` of a lane whose tree has `leaves` leaves: roots `first..=leaves`.
    pub(super) fn page_image(lane_key: &Pubkey, trees: &[IncrementalMerkleTreeV1], page_number: u64, leaves: usize) -> Vec<u8> {
        let first = page_number as usize * 256;
        let roots: Vec<Digest> = (first..=leaves).map(|k| trees[k].root).collect();
        let mut data = vec![0u8; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES];
        write_new_page_unchecked(&mut data, lane_key, page_number, first as u64, &roots);
        data
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(super) enum Mode {
        Genesis,
        SamePage,
        Rollover,
    }

    pub(super) fn source_and_vault(state: &mut u64, program_id: &Pubkey, master: &Pubkey, mint: &Pubkey, amount: u32) -> (Fixture, Fixture, Fixture) {
        let source_authority = pk(state);
        let mut source_data = vec![0u8; LEGACY_SPL_TOKEN_ACCOUNT_BYTES];
        source_data[..32].copy_from_slice(mint.as_ref());
        source_data[32..64].copy_from_slice(source_authority.as_ref());
        source_data[64..72].copy_from_slice(&(u64::from(amount) + next(state) % 100).to_le_bytes());
        source_data[108] = 1;
        let source = Fixture::new(pk(state), LEGACY_SPL_TOKEN_PROGRAM_ID, 1, source_data);
        let mut authority = Fixture::new(source_authority, system_program::id(), 1, Vec::new());
        authority.signer = true;
        authority.writable = false;
        let mut vault_data = vec![0u8; LEGACY_SPL_TOKEN_ACCOUNT_BYTES];
        vault_data[..32].copy_from_slice(mint.as_ref());
        vault_data[32..64].copy_from_slice(pool_v1_vault_authority_address(program_id, master).0.as_ref());
        vault_data[64..72].copy_from_slice(&(next(state) % 1_000).to_le_bytes());
        vault_data[108] = 1;
        let vault = Fixture::new(
            pool_v1_vault_token_account_address(program_id, master).0,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
            rent_for(LEGACY_SPL_TOKEN_ACCOUNT_BYTES),
            vault_data,
        );
        (source, authority, vault)
    }

    /// A valid deposit in `mode` at leaf count `k` (0 for genesis, 1..=254 same page, 255 rollover).
    pub(super) fn base(state: &mut u64, program_id: &Pubkey, trees: &[IncrementalMerkleTreeV1], mode: Mode, k: usize) -> (Vec<Fixture>, Vec<u8>) {
        let mint = pk(state);
        let (master_key, master) = master_state(program_id, &mint);
        let amount = 1 + (next(state) % 50) as u32;
        let (owner_key, salt) = (digest(next(state) as u32 % 1_000_000), digest(next(state) as u32 % 1_000_000));
        let commitment = pool_v1_note_commitment(&owner_key, amount, M31(4), &salt);
        let lane_id = pool_v1_pair_forest_deposit_lane_v1(&commitment).unwrap();
        let payload_len = (next(state) % 4) as usize;
        let payload = vec![7u8; payload_len];
        let data = encode_pair_forest_deposit_instruction_v1(&DepositRequestV1 { owner_key, amount, salt, encrypted_note_payload: &payload }).unwrap();
        let mut master_fx = Fixture::new(master_key, *program_id, 1, encode_pool_v1_pair_forest_master_v1(&master).unwrap().to_vec());
        master_fx.writable = false;
        let lane_key = pool_v1_pair_forest_lane_address(program_id, &master_key, lane_id).unwrap().0;
        let leaves = if mode == Mode::Genesis { 0 } else { k };
        let lane_fx = Fixture::new(lane_key, *program_id, 1, lane_image(program_id, &master_key, lane_id, &trees[leaves]));
        let (source, authority, vault) = source_and_vault(state, program_id, &master_key, &mint, amount);
        let (mint_fx, token, payer, system) =
            (initialize::mint_account(mint), initialize::token_program_account(), initialize::payer_account(state), initialize::system_program_account());
        let fresh = |state: &mut u64, number: u64| {
            let key = pool_v1_root_page_address(program_id, &lane_key, number).0;
            initialize::starting_state(state, key, *program_id, POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES, vec![0u8; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES])
        };
        let existing = |number: u64, leaves: usize| {
            let key = pool_v1_root_page_address(program_id, &lane_key, number).0;
            Fixture::new(key, *program_id, rent_for(POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES), page_image(&lane_key, trees, number, leaves))
        };
        let fixtures = match mode {
            Mode::Genesis => vec![master_fx, lane_fx, fresh(state, 0), mint_fx, source, authority, vault, token, payer, system],
            Mode::SamePage => vec![master_fx, lane_fx, existing(0, k), mint_fx, source, authority, vault, token],
            Mode::Rollover => vec![master_fx, lane_fx, { let mut current = existing(0, k); current.writable = false; current }, fresh(state, 1), mint_fx, source, authority, vault, token, payer, system],
        };
        (fixtures, data)
    }

    pub(super) fn head(program_id: Pubkey) -> impl Fn(&[AccountInfo<'_>], &[u8], &mut Sim) -> ProgramResult {
        move |infos, data, sim| crate::pair_forest::process_pair_forest_deposit_with_runtime_v1(&program_id, infos, data, &Rent::default(), sim)
    }

    pub(super) fn frozen_fn(program_id: Pubkey) -> impl Fn(&[AccountInfo<'_>], &[u8], &mut Sim) -> ProgramResult {
        move |infos, data, sim| frozen::pair_forest::process_pair_forest_deposit_with_runtime_v1(&program_id, infos, data, &Rent::default(), sim)
    }

    /// Interesting offsets: the page header, the first slots, the last slot, token account fields, the lane header.
    const OFFSETS: [usize; 24] = [0, 4, 5, 6, 7, 8, 39, 40, 48, 56, 57, 58, 63, 64, 95, 96, 127, 128, 8223, 8255, 72, 108, 767, 768];

    #[derive(Default)]
    struct Stats {
        tally: Tally,
        calls_hist: BTreeMap<usize, usize>,
        by_mode: BTreeMap<String, usize>,
        accepted_by_mode: BTreeMap<String, usize>,
        cases: usize,
        partial: usize,
        first_partial: Option<String>,
        first_det: Option<String>,
    }

    fn check(stats: &mut Stats, program_id: Pubkey, c: &Hcase, what: &str, mode: Mode) {
        let (h, f) = (run(c, head(program_id)), run(c, frozen_fn(program_id)));
        if h != f {
            assert!(
                partial_write_only(c, &h, &f),
                "deposit differs from the frozen body ({what}, mode {mode:?}, fail_at {:?}, hold {:?}): {}",
                c.fail_at, c.hold, diff(&h, &f)
            );
            stats.partial += 1;
            if what.starts_with("held borrow") && stats.first_det.is_none() {
                stats.first_det = Some(String::from(what));
            }
            if stats.first_partial.is_none() {
                stats.first_partial = Some(format!("{what}, hold {:?}", c.hold));
            }
        }
        stats.tally.add(label(&f));
        *stats.calls_hist.entry(f.calls.len()).or_insert(0) += 1;
        *stats.by_mode.entry(format!("{mode:?}")).or_insert(0) += 1;
        if f.outcome == Ok("Ok(())".into()) {
            *stats.accepted_by_mode.entry(format!("{mode:?}")).or_insert(0) += 1;
        }
        stats.cases += 1;
    }

    fn mutate(state: &mut u64, fixtures: &mut Vec<Fixture>, data: &mut Vec<u8>) {
        let keys: Vec<Pubkey> = fixtures.iter().map(|f| f.key).collect();
        match next(state) % 14 {
            0 => tweak_data(data, state),
            1 => {
                fixtures.pop();
            }
            2 => {
                let f = fixtures[(next(state) as usize) % fixtures.len()].clone();
                fixtures.push(f);
            }
            3 => {
                let (a, b) = ((next(state) as usize) % fixtures.len(), (next(state) as usize) % fixtures.len());
                fixtures.swap(a, b);
            }
            _ => {
                let at = (next(state) as usize) % fixtures.len();
                let op = next(state) as usize;
                mutate_fixture(&mut fixtures[at], op, state, &keys, &OFFSETS);
            }
        }
    }

    #[test]
    fn deposit_agrees_with_the_frozen_body() {
        let _gate = gate();
        let _rent = crate::processor::x2f_test_support::rent_stub();
        let program_id = Pubkey::new_from_array([9u8; 32]);
        let trees = trees();
        let mut state = 0xdeb0_0001u64;
        let mut stats = Stats::default();
        let modes = |state: &mut u64| match next(state) % 5 {
            0 => (Mode::Genesis, 0usize),
            1 => (Mode::Rollover, 255),
            2 => (Mode::SamePage, 1 + (next(state) % 254) as usize),
            3 => (Mode::SamePage, [1usize, 2, 253, 254][(next(state) % 4) as usize]),
            _ => (Mode::SamePage, 254),
        };
        // 1. random bases (every mode) with zero to three mutations, a failing CPI in one of four, a held borrow in one of twenty
        let n1 = 7_000usize;
        for case in 0..n1 {
            let (mode, k) = modes(&mut state);
            let (mut fixtures, mut data) = base(&mut state, &program_id, &trees, mode, k);
            let mutations = if case % 4 == 0 { 0 } else { 1 + (next(&mut state) % 3) as usize };
            for _ in 0..mutations {
                mutate(&mut state, &mut fixtures, &mut data);
            }
            let fail_at = if next(&mut state) % 4 == 0 { Some((next(&mut state) % 6) as usize) } else { None };
            let hold = if next(&mut state) % 20 == 0 { Some(((next(&mut state) as usize) % 11, next(&mut state) % 2 == 0)) } else { None };
            check(&mut stats, program_id, &Hcase { fixtures, data, fail_at, hold, slot: 0 }, &format!("random case {case}"), mode);
        }
        // 2. every mode, unmutated, a borrow held on each account (shared and mutable)
        let n2 = 40usize;
        for case in 0..n2 {
            for (mode, k) in [(Mode::Genesis, 0usize), (Mode::SamePage, 1 + case % 253), (Mode::Rollover, 255)] {
                let (fixtures, data) = base(&mut state, &program_id, &trees, mode, k);
                for account in 0..fixtures.len() {
                    for mutable in [false, true] {
                        check(&mut stats, program_id, &Hcase { fixtures: fixtures.clone(), data: data.clone(), fail_at: None, hold: Some((account, mutable)), slot: 0 }, &format!("held borrow {mode:?} k={k} account {account} mutable {mutable}"), mode);
                    }
                }
            }
        }
        // 3. every mode, unmutated, the CPI model failing at each call index
        let n3 = 60usize;
        for case in 0..n3 {
            for (mode, k) in [(Mode::Genesis, 0usize), (Mode::SamePage, 1 + case % 253), (Mode::Rollover, 255)] {
                let (fixtures, data) = base(&mut state, &program_id, &trees, mode, k);
                for at in 0..6 {
                    check(&mut stats, program_id, &Hcase { fixtures: fixtures.clone(), data: data.clone(), fail_at: Some(at), hold: None, slot: 0 }, &format!("fail {mode:?} k={k} at {at}"), mode);
                }
            }
        }
        // 4. page-length and page-content sweep on the fresh page and the current page, edge lengths 0, 1, exact-1, exact, exact+1
        let n4 = 30usize;
        for case in 0..n4 {
            for (mode, k, page_at) in [(Mode::Genesis, 0usize, 2usize), (Mode::Rollover, 255, 3), (Mode::Rollover, 255, 2), (Mode::SamePage, 1 + case % 253, 2)] {
                for len in [0usize, 1, 8255, 8256, 8257] {
                    for fill in 0..3u8 {
                        let (mut fixtures, data) = base(&mut state, &program_id, &trees, mode, k);
                        let page = &mut fixtures[page_at];
                        if page.owner == system_program::id() && page.lamports == 0 {
                            page.lamports = rent_for(POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES);
                        }
                        page.owner = program_id;
                        let keep = page.data.clone();
                        page.data = match fill {
                            0 => vec![0u8; len],
                            1 => {
                                let mut d = keep.clone();
                                d.resize(len, 0);
                                d
                            }
                            _ => {
                                let mut d = vec![0u8; len];
                                if let Some(last) = d.last_mut() {
                                    *last = 1;
                                }
                                d
                            }
                        };
                        check(&mut stats, program_id, &Hcase { fixtures, data, fail_at: None, hold: None, slot: 0 }, &format!("page len {len} fill {fill} {mode:?} index {page_at}"), mode);
                    }
                }
            }
        }
        // 5. the lane's stored root and frontier (round 2g skips a second stored-root validation): every byte of the lane
        //    image flipped (two bit patterns), and the lane root replaced by another canonical digest, with and without the
        //    page's retained root changed to match, in every mode
        let n5_shapes = [(Mode::Genesis, 0usize), (Mode::SamePage, 1), (Mode::SamePage, 50), (Mode::SamePage, 254), (Mode::Rollover, 255)];
        let mut n5 = 0usize;
        for (mode, k) in n5_shapes {
            let (fixtures0, data0) = base(&mut state, &program_id, &trees, mode, k);
            for at in 0..fixtures0[1].data.len() {
                for pattern in [0x01u8, 0x80] {
                    let mut fixtures = fixtures0.clone();
                    fixtures[1].data[at] ^= pattern;
                    check(&mut stats, program_id, &Hcase { fixtures, data: data0.clone(), fail_at: None, hold: None, slot: 0 }, &format!("lane byte {at} ^ {pattern:#x} {mode:?} k={k}"), mode);
                    n5 += 1;
                }
            }
            let leaves = if mode == Mode::Genesis { 0 } else { k };
            let old_root = aspis_statement::encode_digest_canonical(&trees[leaves].root);
            let new_root = aspis_statement::encode_digest_canonical(&digest(555 + k as u32));
            for with_page in [false, true] {
                let mut fixtures = fixtures0.clone();
                let lane = &mut fixtures[1].data;
                let pos = lane.windows(32).position(|w| w == old_root).expect("root bytes in the lane image");
                lane[pos..pos + 32].copy_from_slice(&new_root);
                if with_page && mode != Mode::Genesis {
                    let page = &mut fixtures[2].data;
                    let slot = 64 + 32 * (leaves % 256);
                    page[slot..slot + 32].copy_from_slice(&new_root);
                }
                check(&mut stats, program_id, &Hcase { fixtures, data: data0.clone(), fail_at: None, hold: None, slot: 0 }, &format!("lane root replaced (page too: {with_page}) {mode:?} k={k}"), mode);
                n5 += 1;
            }
        }
        stats.tally.show("deposit");
        std::println!("deposit: by mode {:?}, accepted by mode {:?}", stats.by_mode, stats.accepted_by_mode);
        std::println!("deposit: CPI calls per run {:?}", stats.calls_hist);
        std::println!("deposit: {} cases differ only as FINDING D1 (borrow ordering under a held borrow), first: {:?}", stats.partial, stats.first_partial);
        std::println!("deposit: first deterministic reproducer: {:?}", stats.first_det);
        assert!(stats.partial > 0 && stats.first_det.is_some(), "D1 not reproduced");
        assert_eq!(stats.cases, n1 + n2 * (10 * 2 + 8 * 2 + 11 * 2) + n3 * 3 * 6 + n4 * 4 * 5 * 3 + n5);
        assert_eq!(n5, 5 * (768 * 2 + 2));
        for mode in ["Genesis", "SamePage", "Rollover"] {
            assert!(stats.accepted_by_mode.get(mode).copied().unwrap_or(0) >= 50, "too few accepted {mode} runs");
        }
        for e in [
            PoolV1ProgramError::InvalidFreshAccount,
            PoolV1ProgramError::InvalidPayer,
            PoolV1ProgramError::InvalidTokenAccount,
            PoolV1ProgramError::StateHistoryMismatch,
            PoolV1ProgramError::InvalidAccountType,
            PoolV1ProgramError::InvalidVaultTokenAddress,
        ] {
            let needle = format!("Err({})", code(e));
            assert!(stats.tally.0.keys().any(|k| *k == needle), "rejection path not exercised: {needle}");
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Checkpoint: `process_pair_forest_checkpoint_with_runtime_v1`
// ---------------------------------------------------------------------------------------------------------------
//
// Head: pair_forest.rs `process_pair_forest_checkpoint_with_runtime_v1`, composing `plan_pair_forest_checkpoint_accounts_v1`
// (the same pub function in both texts), `create_checkpoint_account_if_needed_v1`, `checkpoint_zeroed_data_len_v1` and
// `write_checkpoint_accounts_v1` (the "checkpoint write tail"). Frozen: the whole function of the same name in frozen
// pair_forest.rs, whose tail copies both images with `copy_from_slice` through two mutable borrows taken first.

mod checkpoint {
    use super::{deposit, handlers::*, initialize, *};
    use crate::pair_forest::{
        encode_pair_forest_checkpoint_instruction_v1, pool_v1_pair_forest_checkpoint_address, pool_v1_pair_forest_lane_address,
    };
    use aspis_statement::pool_v1::{encode_pool_v1_pair_forest_master_v1, IncrementalMerkleTreeV1, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES};

    pub(super) fn base(state: &mut u64, program_id: &Pubkey, trees: &[IncrementalMerkleTreeV1]) -> (Vec<Fixture>, Vec<u8>) {
        let mint = pk(state);
        let (master_key, mut master) = deposit::master_state(program_id, &mint);
        // lane leaf counts: mostly small, sometimes the page boundary and the top of the table
        let ks: Vec<usize> = (0..8)
            .map(|_| match next(state) % 8 {
                0 => 0,
                1 => 255,
                2 => 256,
                _ => (next(state) % 7) as usize,
            })
            .collect();
        if next(state) % 2 == 0 {
            // a previous checkpoint: last <= current, at least one strictly less
            master.has_checkpoint = true;
            master.next_checkpoint_sequence = 1 + next(state) % 5;
            let mut last = [0u64; 8];
            for (i, k) in ks.iter().enumerate() {
                last[i] = if *k > 0 && next(state) % 2 == 0 { (*k as u64) - 1 } else { *k as u64 };
            }
            master.last_checkpoint_lane_sequences = last;
        }
        let mut master_fx = Fixture::new(master_key, *program_id, 1, encode_pool_v1_pair_forest_master_v1(&master).unwrap().to_vec());
        master_fx.writable = true;
        let mut fixtures = vec![master_fx];
        for (lane, k) in ks.iter().enumerate() {
            let key = pool_v1_pair_forest_lane_address(program_id, &master_key, lane as u8).unwrap().0;
            let mut f = Fixture::new(key, *program_id, 1, deposit::lane_image(program_id, &master_key, lane as u8, &trees[*k]));
            f.writable = false;
            fixtures.push(f);
        }
        let checkpoint_key = pool_v1_pair_forest_checkpoint_address(program_id, &master_key, master.next_checkpoint_sequence).0;
        fixtures.push(initialize::starting_state(
            state,
            checkpoint_key,
            *program_id,
            POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
            vec![0u8; POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES],
        ));
        fixtures.push(initialize::payer_account(state));
        fixtures.push(initialize::system_program_account());
        (fixtures, encode_pair_forest_checkpoint_instruction_v1().to_vec())
    }

    fn head(program_id: Pubkey) -> impl Fn(&[AccountInfo<'_>], &[u8], &mut Sim) -> ProgramResult {
        move |infos, data, sim| crate::pair_forest::process_pair_forest_checkpoint_with_runtime_v1(&program_id, infos, data, &Rent::default(), sim)
    }

    fn frozen_fn(program_id: Pubkey) -> impl Fn(&[AccountInfo<'_>], &[u8], &mut Sim) -> ProgramResult {
        move |infos, data, sim| frozen::pair_forest::process_pair_forest_checkpoint_with_runtime_v1(&program_id, infos, data, &Rent::default(), sim)
    }

    #[derive(Default)]
    struct Stats {
        tally: Tally,
        calls_hist: BTreeMap<usize, usize>,
        cases: usize,
        partial: usize,
        first_partial: Option<String>,
        first_det: Option<String>,
    }

    fn check(stats: &mut Stats, program_id: Pubkey, c: &Hcase, what: &str) {
        let (h, f) = (run(c, head(program_id)), run(c, frozen_fn(program_id)));
        if h != f {
            assert!(
                partial_write_only(c, &h, &f),
                "checkpoint differs from the frozen body ({what}, fail_at {:?}, hold {:?}): {}",
                c.fail_at, c.hold, diff(&h, &f)
            );
            stats.partial += 1;
            if what.starts_with("held borrow") && stats.first_det.is_none() {
                stats.first_det = Some(String::from(what));
            }
            if stats.first_partial.is_none() {
                stats.first_partial = Some(format!("{what}, hold {:?}", c.hold));
            }
        }
        stats.tally.add(label(&f));
        *stats.calls_hist.entry(f.calls.len()).or_insert(0) += 1;
        stats.cases += 1;
    }

    const OFFSETS: [usize; 20] = [0, 1, 4, 5, 6, 7, 8, 39, 40, 71, 72, 73, 104, 191, 192, 383, 384, 767, 768, 100];

    #[test]
    fn checkpoint_agrees_with_the_frozen_body() {
        let _gate = gate();
        let _rent = crate::processor::x2f_test_support::rent_stub();
        let program_id = Pubkey::new_from_array([11u8; 32]);
        let trees = deposit::trees();
        let mut state = 0xc4ec_0001u64;
        let mut stats = Stats::default();
        let n1 = 6_000usize;
        for case in 0..n1 {
            let (mut fixtures, mut data) = base(&mut state, &program_id, &trees);
            let mutations = if case % 4 == 0 { 0 } else { 1 + (next(&mut state) % 3) as usize };
            for _ in 0..mutations {
                let keys: Vec<Pubkey> = fixtures.iter().map(|f| f.key).collect();
                match next(&mut state) % 14 {
                    0 => tweak_data(&mut data, &mut state),
                    1 => {
                        fixtures.pop();
                    }
                    2 => {
                        let f = fixtures[(next(&mut state) as usize) % fixtures.len()].clone();
                        fixtures.push(f);
                    }
                    3 => {
                        let (a, b) = ((next(&mut state) as usize) % fixtures.len(), (next(&mut state) as usize) % fixtures.len());
                        fixtures.swap(a, b);
                    }
                    _ => {
                        let at = (next(&mut state) as usize) % fixtures.len();
                        let op = next(&mut state) as usize;
                        mutate_fixture(&mut fixtures[at], op, &mut state, &keys, &OFFSETS);
                    }
                }
            }
            let fail_at = if next(&mut state) % 4 == 0 { Some((next(&mut state) % 4) as usize) } else { None };
            let hold = if next(&mut state) % 20 == 0 { Some(((next(&mut state) as usize) % 12, next(&mut state) % 2 == 0)) } else { None };
            check(&mut stats, program_id, &Hcase { fixtures, data, fail_at, hold, slot: 0 }, &format!("random case {case}"));
        }
        // a borrow held on each of the 12 accounts, shared and mutable
        let n2 = 80usize;
        for case in 0..n2 {
            let (fixtures, data) = base(&mut state, &program_id, &trees);
            for account in 0..12 {
                for mutable in [false, true] {
                    check(&mut stats, program_id, &Hcase { fixtures: fixtures.clone(), data: data.clone(), fail_at: None, hold: Some((account, mutable)), slot: 0 }, &format!("held borrow case {case} account {account} mutable {mutable}"));
                }
            }
        }
        // the CPI model failing at each call index
        let n3 = 100usize;
        for case in 0..n3 {
            let (fixtures, data) = base(&mut state, &program_id, &trees);
            for at in 0..4 {
                check(&mut stats, program_id, &Hcase { fixtures: fixtures.clone(), data: data.clone(), fail_at: Some(at), hold: None, slot: 0 }, &format!("fail case {case} at {at}"));
            }
        }
        // data lengths 0, 1, exact-1, exact, exact+1 on the master, the checkpoint and each lane
        let n4 = 20usize;
        for case in 0..n4 {
            for account in [0usize, 1, 4, 8, 9] {
                for len_delta in [-1000i64, -1, 0, 1] {
                    let (mut fixtures, data) = base(&mut state, &program_id, &trees);
                    let n = fixtures[account].data.len() as i64;
                    let len = (n + len_delta).max(0) as usize;
                    fixtures[account].data.resize(len, 0);
                    check(&mut stats, program_id, &Hcase { fixtures, data, fail_at: None, hold: None, slot: 0 }, &format!("length case {case} account {account} delta {len_delta}"));
                }
            }
        }
        stats.tally.show("checkpoint");
        std::println!("checkpoint: CPI calls per run {:?}", stats.calls_hist);
        std::println!("checkpoint: {} cases differ only as FINDING C1 (borrow ordering under a held borrow), first: {:?}", stats.partial, stats.first_partial);
        std::println!("checkpoint: first deterministic reproducer: {:?}", stats.first_det);
        assert!(stats.partial > 0 && stats.first_det.is_some(), "C1 not reproduced");
        assert_eq!(stats.cases, n1 + n2 * 24 + n3 * 4 + n4 * 5 * 4);
        assert!(stats.tally.count("Ok(())") >= 500, "too few accepted runs");
        for e in [
            PoolV1ProgramError::InvalidFreshAccount,
            PoolV1ProgramError::InvalidPayer,
            PoolV1ProgramError::StateHistoryMismatch,
            PoolV1ProgramError::InvalidAccountType,
        ] {
            let needle = format!("Err({})", code(e));
            assert!(stats.tally.0.keys().any(|k| *k == needle), "rejection path not exercised: {needle}");
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Settlement: `process_pair_forest_terminal_with_verifier_v1` (the terminal handler with a stub verifier)
// ---------------------------------------------------------------------------------------------------------------
//
// Head: pair_forest.rs `process_pair_forest_terminal_with_verifier_v1` (test-and-audit adapter with the frozen
// signature) over `process_pair_forest_terminal_with_host_v1`, composing `load_terminal_inputs_v1`,
// `prepare_terminal_marker_v1`, `verify_terminal_v1`, `settle_terminal_withdrawal_v1`, `plan_terminal_withdrawal_v1`
// and `write_terminal_accounts_v1` (with `terminal_page_write_v1`, `write_root_page_v1`). Frozen: the whole function
// of the same name in frozen pair_forest.rs. The verifier is a closure that returns the constructed result (the
// registry and verifier dispatch are not under test); the return data the handler sets is compared too.

mod settlement {
    use super::{deposit, handlers::*, initialize, *};
    use crate::{
        empty_roots::POOL_V1_PAIR_EMPTY_ROOTS,
        history::pool_v1_root_page_address,
        pair_forest::{
            encode_pair_forest_terminal_instruction_data_v1, pool_v1_pair_forest_checkpoint_address,
            pool_v1_pair_forest_lane_address, pool_v1_pair_forest_terminal_bump_hints_v1,
        },
        vault::{pool_v1_vault_authority_address, pool_v1_vault_token_account_address},
    };
    use aspis_statement::{
        encode_digest_canonical,
        pool_v1::{
            encode_pool_v1_pair_forest_checkpoint_v1, encode_pool_v1_pair_forest_master_v1,
            encode_pool_v1_pair_forest_terminal_request_v1, pool_v1_pair_forest_output_lane_v1, IncrementalMerkleTreeV1,
            PoolV1PairForestCheckpointV1, PoolV1PairForestTerminalPaymentV1, PoolV1PairForestTerminalRequestV1,
            PoolV1PairForestTerminalResultV1, PoolV1PairVerifiedAfterstateV1, PoolV1PrivateTransferPublicV1, PoolV1TransitionKind,
            PoolV1WithdrawalPublicV1, POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
        },
    };
    use deposit::{digest, Mode};
    use std::cell::RefCell;

    #[derive(Clone)]
    struct Tcase {
        h: Hcase,
        result: PoolV1PairForestTerminalResultV1,
    }

    /// `[master, checkpoint, lane, page(s), marker, payer, system, registry x2, verifier, proof, (tokens x5), (verifier checkpoint)]`
    fn base(state: &mut u64, program_id: &Pubkey, trees: &[IncrementalMerkleTreeV1], withdrawal: bool, mode: Mode, k: usize) -> Tcase {
        let mint = pk(state);
        let (master_key, mut master) = deposit::master_state(program_id, &mint);
        master.has_checkpoint = true;
        master.next_checkpoint_sequence = 1;
        let nullifier = digest(1 + (next(state) % 1_000_000) as u32);
        let lane_id = pool_v1_pair_forest_output_lane_v1(&nullifier).unwrap();
        let lane_key = pool_v1_pair_forest_lane_address(program_id, &master_key, lane_id).unwrap().0;
        let leaves = if mode == Mode::Genesis { 0 } else { k };
        let checkpoint = PoolV1PairForestCheckpointV1 {
            bump: pool_v1_pair_forest_checkpoint_address(program_id, &master_key, 0).1,
            master: master_key.to_bytes(),
            deployment_domain: master.identity.deployment_domain,
            checkpoint_sequence: 0,
            global_root: digest(7_777),
            lane_sequences: [0; 8],
        };
        let checkpoint_key = pool_v1_pair_forest_checkpoint_address(program_id, &master_key, 0).0;
        let destination = pk(state);
        let amount = 1 + (next(state) % 50) as u32;
        let public = if withdrawal {
            PoolV1PairForestTerminalPaymentV1::Withdrawal(PoolV1WithdrawalPublicV1 {
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: crate::pair_forest::tests::test_delivery_digest(true),
                pool: master_key.to_bytes(),
                deployment_domain: master.identity.deployment_domain,
                anchor_sequence: 0,
                anchor_root: checkpoint.global_root,
                nullifier,
                asset_id: master.identity.asset_id,
                amount,
                destination_token_account: destination.to_bytes(),
                change_commitment: digest(300),
            })
        } else {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(PoolV1PrivateTransferPublicV1 {
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: crate::pair_forest::tests::test_delivery_digest(false),
                pool: master_key.to_bytes(),
                deployment_domain: master.identity.deployment_domain,
                anchor_sequence: 0,
                anchor_root: checkpoint.global_root,
                nullifier,
                asset_id: master.identity.asset_id,
                recipient_commitment: digest(8_001),
                change_commitment: digest(8_002),
            })
        };
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [81; 32],
            verifier_release: [82; 32],
            pool_program: program_id.to_bytes(),
            public,
        };
        let next_tree = &trees[leaves + 1];
        let result = PoolV1PairForestTerminalResultV1 {
            transition_kind: if withdrawal { PoolV1TransitionKind::Withdrawal } else { PoolV1TransitionKind::PrivateTransfer },
            master_account: master_key.to_bytes(),
            selected_lane_account: lane_key.to_bytes(),
            output_lane: lane_id,
            nullifier,
            verified_afterstate: PoolV1PairVerifiedAfterstateV1 {
                next_pair_index: next_tree.next_leaf_index,
                next_root: next_tree.root,
                next_frontier: next_tree.frontier,
            },
        };
        let marker_key = crate::pool_v1_pair_forest_nullifier_marker_address(program_id, &master_key, &encode_digest_canonical(&nullifier)).unwrap().0;
        let ro = |key: Pubkey, owner: Pubkey, data: Vec<u8>| {
            let mut f = Fixture::new(key, owner, 1, data);
            f.writable = false;
            f
        };
        let mut fixtures = vec![
            ro(master_key, *program_id, encode_pool_v1_pair_forest_master_v1(&master).unwrap().to_vec()),
            ro(checkpoint_key, *program_id, encode_pool_v1_pair_forest_checkpoint_v1(&checkpoint).unwrap().to_vec()),
            Fixture::new(lane_key, *program_id, 1, deposit::lane_image(program_id, &master_key, lane_id, &trees[leaves])),
        ];
        let page_key = |n: u64| pool_v1_root_page_address(program_id, &lane_key, n).0;
        let zeroed = |n: u64| Fixture::new(page_key(n), *program_id, rent_for(POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES), vec![0u8; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES]);
        match mode {
            Mode::Genesis => fixtures.push(zeroed(0)),
            Mode::SamePage => fixtures.push(Fixture::new(page_key(0), *program_id, rent_for(POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES), deposit::page_image(&lane_key, trees, 0, leaves))),
            Mode::Rollover => {
                let mut current = Fixture::new(page_key(0), *program_id, rent_for(POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES), deposit::page_image(&lane_key, trees, 0, leaves));
                current.writable = false;
                fixtures.push(current);
                fixtures.push(zeroed(1));
            }
        }
        let mut marker = initialize::starting_state(state, marker_key, *program_id, POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, vec![0u8; POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES]);
        if next(state) % 10 == 0 {
            // an occupied, valid marker image: replay
            let image = aspis_statement::pool_v1::encode_pool_v1_nullifier_marker(&aspis_statement::pool_v1::PoolV1NullifierMarkerV1 {
                transition_kind: if withdrawal { PoolV1TransitionKind::Withdrawal } else { PoolV1TransitionKind::PrivateTransfer },
                pool: master_key.to_bytes(),
                deployment_domain: master.identity.deployment_domain,
                nullifier,
                retained_anchor_sequence: 0,
                retained_anchor_root: checkpoint.global_root,
                verifier_profile: [81; 32],
                verifier_release: [82; 32],
            })
            .unwrap();
            marker = Fixture::new(marker_key, *program_id, rent_for(POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES), image.to_vec());
        }
        fixtures.push(marker);
        fixtures.push(initialize::payer_account(state));
        fixtures.push(initialize::system_program_account());
        fixtures.push(ro(pk(state), pk(state), Vec::new()));
        fixtures.push(ro(pk(state), pk(state), Vec::new()));
        let verifier_key = pk(state);
        let mut verifier = ro(verifier_key, bpf_loader::id(), Vec::new());
        verifier.executable = true;
        fixtures.push(verifier);
        fixtures.push(ro(pk(state), pk(state), Vec::new()));
        if withdrawal {
            let authority = pool_v1_vault_authority_address(program_id, &master_key).0;
            let token = |key: Pubkey, auth: Pubkey, amount: u64| {
                let mut d = vec![0u8; LEGACY_SPL_TOKEN_ACCOUNT_BYTES];
                d[..32].copy_from_slice(mint.as_ref());
                d[32..64].copy_from_slice(auth.as_ref());
                d[64..72].copy_from_slice(&amount.to_le_bytes());
                d[108] = 1;
                Fixture::new(key, LEGACY_SPL_TOKEN_PROGRAM_ID, 1, d)
            };
            fixtures.push(initialize::mint_account(mint));
            fixtures.push(token(pool_v1_vault_token_account_address(program_id, &master_key).0, authority, 100 + next(state) % 1000));
            fixtures.push(token(destination, pk(state), next(state) % 100));
            fixtures.push(ro(authority, system_program::id(), Vec::new()));
            fixtures.push(initialize::token_program_account());
        }
        if cfg!(feature = "r1-split-checkpoint") {
            fixtures.push(ro(pk(state), verifier_key, vec![7; 1_768]));
        }
        fixtures.push(ro(solana_sdk_ids::sysvar::instructions::ID, solana_sdk_ids::sysvar::id(), crate::pair_forest::tests::good_test_sysvar(program_id, withdrawal)));
        let hints = pool_v1_pair_forest_terminal_bump_hints_v1(program_id, &master_key, &lane_key, leaves as u64, withdrawal);
        let data = encode_pair_forest_terminal_instruction_data_v1(&encode_pool_v1_pair_forest_terminal_request_v1(&request).unwrap(), hints).to_vec();
        Tcase { h: Hcase { fixtures, data, fail_at: None, hold: None, slot: 5 }, result }
    }

    fn run_terminal(c: &Tcase, program_id: Pubkey, frozen_side: bool) -> Run {
        let ret: RefCell<Option<Vec<u8>>> = RefCell::new(None);
        let result = c.result;
        let mut r = run(&c.h, |infos, data, sim| {
            if frozen_side {
                frozen::pair_forest::process_pair_forest_terminal_with_verifier_v1(
                    &program_id,
                    infos,
                    data,
                    c.h.slot,
                    &Rent::default(),
                    sim,
                    |_, _, _, _, _, _, _, _, _, _, _| Ok(frozen::pair_forest_dispatch::AuthenticatedPairForestResultV1::for_test(result)),
                    |bytes: &[u8]| *ret.borrow_mut() = Some(bytes.to_vec()),
                )
            } else {
                crate::pair_forest::process_pair_forest_terminal_with_verifier_v1(
                    &program_id,
                    infos,
                    data,
                    c.h.slot,
                    &Rent::default(),
                    sim,
                    |_, _, _, _, _, _, _, _, _, _, _| Ok(crate::pair_forest_dispatch::AuthenticatedPairForestResultV1::for_test(result)),
                    |bytes: &[u8]| *ret.borrow_mut() = Some(bytes.to_vec()),
                )
            }
        });
        r.calls.push(format!("return_data={:?}", ret.borrow()));
        r
    }

    #[derive(Default)]
    struct Stats {
        tally: Tally,
        calls_hist: BTreeMap<usize, usize>,
        accepted: BTreeMap<String, usize>,
        cases: usize,
        partial: usize,
        first_partial: Option<String>,
        first_det: Option<String>,
    }

    fn check(stats: &mut Stats, program_id: Pubkey, c: &Tcase, what: &str, shape: &str) {
        let (h, f) = (run_terminal(c, program_id, false), run_terminal(c, program_id, true));
        if h != f {
            // the return-data entry is the last call entry on both sides: compare it too when treating the finding class
            let mut h2 = Run { outcome: h.outcome.clone(), accounts: h.accounts.clone(), calls: h.calls[..h.calls.len() - 1].to_vec() };
            let f2 = Run { outcome: f.outcome.clone(), accounts: f.accounts.clone(), calls: f.calls[..f.calls.len() - 1].to_vec() };
            let class = partial_write_only(&c.h, &h2, &f2) && h.calls.last().map(|s| s.contains("None")).unwrap_or(false);
            h2.calls.clear();
            assert!(
                class,
                "settlement differs from the frozen body ({what}, {shape}, fail_at {:?}, hold {:?}): {}",
                c.h.fail_at, c.h.hold, diff(&h, &f)
            );
            stats.partial += 1;
            if what.starts_with("held borrow") && stats.first_det.is_none() {
                stats.first_det = Some(String::from(what));
            }
            if stats.first_partial.is_none() {
                stats.first_partial = Some(format!("{what}, {shape}, hold {:?}", c.h.hold));
            }
        }
        stats.tally.add(label(&f));
        *stats.calls_hist.entry(f.calls.len() - 1).or_insert(0) += 1;
        if f.outcome == Ok("Ok(())".into()) {
            *stats.accepted.entry(shape.into()).or_insert(0) += 1;
        }
        stats.cases += 1;
    }

    const OFFSETS: [usize; 22] = [0, 4, 5, 6, 7, 8, 39, 40, 48, 56, 57, 58, 63, 64, 95, 96, 207, 208, 8255, 72, 108, 767];

    fn shapes() -> Vec<(bool, Mode, usize)> {
        vec![
            (false, Mode::Genesis, 0),
            (false, Mode::SamePage, 1),
            (false, Mode::SamePage, 100),
            (false, Mode::SamePage, 254),
            (false, Mode::Rollover, 255),
            (true, Mode::Genesis, 0),
            (true, Mode::SamePage, 7),
            (true, Mode::SamePage, 254),
            (true, Mode::Rollover, 255),
        ]
    }

    fn shape_name(s: &(bool, Mode, usize)) -> String {
        format!("{}-{:?}", if s.0 { "withdrawal" } else { "transfer" }, s.1)
    }

    #[test]
    fn settlement_agrees_with_the_frozen_body() {
        let _gate = gate();
        let _rent = crate::processor::x2f_test_support::rent_stub();
        let program_id = Pubkey::new_from_array([13u8; 32]);
        let trees = deposit::trees();
        let mut state = 0x5e77_0001u64;
        let mut stats = Stats::default();
        let shapes = shapes();
        // 1. random bases with zero to three mutations, a failing CPI in one of four, a held borrow in one of twenty
        let n1 = 8_000usize;
        for case in 0..n1 {
            let shape = shapes[(next(&mut state) as usize) % shapes.len()];
            let mut c = base(&mut state, &program_id, &trees, shape.0, shape.1, shape.2);
            let mutations = if case % 4 == 0 { 0 } else { 1 + (next(&mut state) % 3) as usize };
            for _ in 0..mutations {
                let keys: Vec<Pubkey> = c.h.fixtures.iter().map(|f| f.key).collect();
                match next(&mut state) % 16 {
                    0 => tweak_data(&mut c.h.data, &mut state),
                    1 => {
                        c.h.fixtures.pop();
                    }
                    2 => {
                        let f = c.h.fixtures[(next(&mut state) as usize) % c.h.fixtures.len()].clone();
                        c.h.fixtures.push(f);
                    }
                    3 => {
                        let n = c.h.fixtures.len();
                        c.h.fixtures.swap((next(&mut state) as usize) % n, (next(&mut state) as usize) % n);
                    }
                    4 => c.h.slot = next(&mut state) % 10,
                    5 => c.result.verified_afterstate.next_pair_index ^= 1 << (next(&mut state) % 9),
                    6 => c.result.output_lane = (c.result.output_lane + 1) % 8,
                    7 => c.result.verified_afterstate.next_root[(next(&mut state) % 8) as usize].0 ^= 1,
                    _ => {
                        let at = (next(&mut state) as usize) % c.h.fixtures.len();
                        let op = next(&mut state) as usize;
                        mutate_fixture(&mut c.h.fixtures[at], op, &mut state, &keys, &OFFSETS);
                    }
                }
            }
            c.h.fail_at = if next(&mut state) % 4 == 0 { Some((next(&mut state) % 5) as usize) } else { None };
            c.h.hold = if next(&mut state) % 20 == 0 { Some(((next(&mut state) as usize) % 17, next(&mut state) % 2 == 0)) } else { None };
            check(&mut stats, program_id, &c, &format!("random case {case}"), &shape_name(&shape));
        }
        // 2. each shape, unmutated, a borrow held on each account (shared and mutable)
        let n2 = 8usize;
        for case in 0..n2 {
            for shape in &shapes {
                let c = base(&mut state, &program_id, &trees, shape.0, shape.1, shape.2);
                for account in 0..c.h.fixtures.len() {
                    for mutable in [false, true] {
                        let mut cc = c.clone();
                        cc.h.hold = Some((account, mutable));
                        check(&mut stats, program_id, &cc, &format!("held borrow {} case {case} account {account} mutable {mutable}", shape_name(shape)), &shape_name(shape));
                    }
                }
            }
        }
        // 3. each shape, unmutated, the CPI model failing at each call index
        let n3 = 40usize;
        for case in 0..n3 {
            for shape in &shapes {
                let c = base(&mut state, &program_id, &trees, shape.0, shape.1, shape.2);
                for at in 0..5 {
                    let mut cc = c.clone();
                    cc.h.fail_at = Some(at);
                    check(&mut stats, program_id, &cc, &format!("fail {} at {at}", shape_name(shape)), &shape_name(shape));
                }
            }
        }
        // 4. page and marker lengths 0, 1, exact-1, exact, exact+1 and contents: the writable page (index 3, or 4 on rollover),
        //    the current page on rollover, and the marker; non-zero fresh pages.
        let n4 = 12usize;
        for case in 0..n4 {
            for shape in &shapes {
                for (which, lens) in [("page", [0usize, 1, 8255, 8256, 8257]), ("marker", [0, 1, 207, 208, 209])] {
                    for len in lens {
                        for fill in 0..3u8 {
                            let mut c = base(&mut state, &program_id, &trees, shape.0, shape.1, shape.2);
                            let at = match (which, shape.1) {
                                ("page", Mode::Rollover) => 4,
                                ("page", _) => 3,
                                (_, Mode::Rollover) => 5,
                                _ => 4,
                            };
                            let f = &mut c.h.fixtures[at];
                            f.owner = program_id;
                            if f.lamports == 0 {
                                f.lamports = rent_for(f.data.len().max(1));
                            }
                            let keep = f.data.clone();
                            f.data = match fill {
                                0 => vec![0u8; len],
                                1 => {
                                    let mut d = keep;
                                    d.resize(len, 0);
                                    d
                                }
                                _ => {
                                    let mut d = vec![0u8; len];
                                    if let Some(last) = d.last_mut() {
                                        *last = 1;
                                    }
                                    d
                                }
                            };
                            check(&mut stats, program_id, &c, &format!("{which} len {len} fill {fill} {}", shape_name(shape)), &shape_name(shape));
                        }
                    }
                }
            }
        }
        stats.tally.show("settlement");
        std::println!("settlement: accepted by shape {:?}", stats.accepted);
        std::println!("settlement: CPI calls per run {:?}", stats.calls_hist);
        std::println!("settlement: {} cases differ only as FINDING S1 (borrow ordering under a held borrow), first: {:?}", stats.partial, stats.first_partial);
        std::println!("settlement: first deterministic reproducer: {:?}", stats.first_det);
        assert!(stats.partial > 0 && stats.first_det.is_some(), "S1 not reproduced");
        let held: usize = shapes.iter().map(|s| 2 * (11 + usize::from(s.1 == Mode::Rollover) + if s.0 { 5 } else { 0 } + usize::from(cfg!(feature = "r1-split-checkpoint")) + 1)).sum::<usize>() * n2;
        assert_eq!(stats.cases, n1 + held + n3 * shapes.len() * 5 + n4 * shapes.len() * 2 * 5 * 3);
        for s in shapes.iter().map(shape_name) {
            assert!(stats.accepted.get(&s).copied().unwrap_or(0) >= 20, "too few accepted {s} runs");
        }
        for e in [
            PoolV1ProgramError::InvalidFreshAccount,
            PoolV1ProgramError::InvalidPayer,
            PoolV1ProgramError::StateHistoryMismatch,
            PoolV1ProgramError::InvalidNullifierMarkerAccount,
            PoolV1ProgramError::NullifierAlreadyConsumed,
        ] {
            let needle = format!("Err({})", code(e));
            assert!(stats.tally.0.keys().any(|k| *k == needle), "rejection path not exercised: {needle}");
        }
    }
}
