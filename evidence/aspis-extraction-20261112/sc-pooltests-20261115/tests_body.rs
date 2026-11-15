#![cfg(feature = "pair-forest-account-evidence")]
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

//@@FROZEN@@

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
        let held: usize = shapes.iter().map(|s| 2 * (11 + usize::from(s.1 == Mode::Rollover) + if s.0 { 5 } else { 0 } + usize::from(cfg!(feature = "r1-split-checkpoint")))).sum::<usize>() * n2;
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
