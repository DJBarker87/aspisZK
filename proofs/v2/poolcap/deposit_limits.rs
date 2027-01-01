//! Deposit limits for width-24 pools (POOLCAP, `docs/v2-128/POOLCAP.md`).
//!
//! One `ASDL` account per pool master, at the Pool PDA `["aspis-deposit-limits", master]`, holds three
//! controls: a deposits-paused flag, a maximum single deposit and a maximum pool total, both in the
//! pool mint's base units (lamports for the native-SOL pool), where zero means "no limit". The
//! uninitialised PDA (System-owned, no data) means no limits at all, which is the behaviour of the
//! pools created before this account existed.
//!
//! Only `AS2D` (deposit) reads the account. `AS2L` (set limits) is the only instruction that writes
//! it, and it requires the signature of the Pool program's current upgrade authority, read from the
//! upgradeable loader's ProgramData account. No other handler references anything in this module.

use solana_program::{
    account_info::AccountInfo, entrypoint::ProgramResult, program_error::ProgramError,
    pubkey::Pubkey,
};
use solana_sdk_ids::{bpf_loader_upgradeable, system_program};

use crate::account_write::write_account_data_v1;
use crate::processor::{
    create_or_allocate_pda_copy_v1, require_payer_and_system_program, require_unique_accounts,
    PoolCpiRuntimeV1,
};
use crate::registry::stored_bump_address_matches;
use aspis_statement::pool_v1::decode_pool_v1_pair_forest_master_v1;

pub const POOL_V24_SET_DEPOSIT_LIMITS_MAGIC: [u8; 4] = *b"AS2L";
pub const POOL_V24_SET_DEPOSIT_LIMITS_VERSION: u8 = 1;
pub const POOL_V24_SET_DEPOSIT_LIMITS_INSTRUCTION_BYTES: usize = 24;
pub const POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT: usize = 5;

pub const POOL_V24_DEPOSIT_LIMITS_SEED: &[u8] = b"aspis-deposit-limits";
pub const POOL_V24_DEPOSIT_LIMITS_MAGIC: [u8; 4] = *b"ASDL";
pub const POOL_V24_DEPOSIT_LIMITS_VERSION: u8 = 1;
pub const POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES: usize = 64;

/// `UpgradeableLoaderState::ProgramData` metadata: u32 tag 3, u64 slot, `Option<Pubkey>` (1 + 32 bytes).
const PROGRAMDATA_METADATA_BYTES: usize = 45;
const PROGRAMDATA_OPTION_OFFSET: usize = 12;

/// Custom error codes (same `0x4153_20xx` space as `PoolV1ProgramError`, which this module does not extend).
pub const POOL_V24_ERR_DEPOSITS_PAUSED: u32 = 0x4153_2040;
pub const POOL_V24_ERR_DEPOSIT_ABOVE_LIMIT: u32 = 0x4153_2041;
pub const POOL_V24_ERR_POOL_TOTAL_ABOVE_LIMIT: u32 = 0x4153_2042;
pub const POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT: u32 = 0x4153_2043;
pub const POOL_V24_ERR_INVALID_LIMITS_AUTHORITY: u32 = 0x4153_2044;
pub const POOL_V24_ERR_LIMITS_AUTHORITY_REVOKED: u32 = 0x4153_2045;

/// The limits PDA of a pool master.
pub fn pool_v24_deposit_limits_address(program_id: &Pubkey, master: &Pubkey) -> (Pubkey, u8) {
    Pubkey::find_program_address(&[POOL_V24_DEPOSIT_LIMITS_SEED, master.as_ref()], program_id)
}

/// The upgradeable loader's ProgramData address of `program_id`.
pub fn pool_v24_programdata_address(program_id: &Pubkey) -> Pubkey {
    Pubkey::find_program_address(&[program_id.as_ref()], &bpf_loader_upgradeable::id()).0
}

/// `ASDL` image: magic, version, bump, paused (0/1), reserved 0, master, max deposit, max total, 8 reserved zero bytes.
pub fn encode_deposit_limits_account_v1(
    bump: u8,
    paused: bool,
    master: &[u8; 32],
    max_deposit: u64,
    max_total: u64,
) -> [u8; POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES] {
    let mut out = [0u8; POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES];
    out[0..4].copy_from_slice(&POOL_V24_DEPOSIT_LIMITS_MAGIC);
    out[4] = POOL_V24_DEPOSIT_LIMITS_VERSION;
    out[5] = bump;
    out[6] = if paused { 1 } else { 0 };
    out[8..40].copy_from_slice(master);
    out[40..48].copy_from_slice(&max_deposit.to_le_bytes());
    out[48..56].copy_from_slice(&max_total.to_le_bytes());
    out
}

/// Decode an `ASDL` image to `(bump, paused, master, max_deposit, max_total)`.
pub fn decode_deposit_limits_account_v1(
    data: &[u8],
) -> Result<(u8, bool, [u8; 32], u64, u64), ProgramError> {
    if data.len() != POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES
        || data[0..4] != POOL_V24_DEPOSIT_LIMITS_MAGIC[..]
        || data[4] != POOL_V24_DEPOSIT_LIMITS_VERSION
        || data[7] != 0
        || data[56..64] != [0u8; 8][..]
    {
        return Err(ProgramError::Custom(POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT));
    }
    let paused = match data[6] {
        0 => false,
        1 => true,
        _ => return Err(ProgramError::Custom(POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT)),
    };
    let mut master = [0u8; 32];
    master.copy_from_slice(&data[8..40]);
    let max_deposit = u64::from_le_bytes(data[40..48].try_into().unwrap());
    let max_total = u64::from_le_bytes(data[48..56].try_into().unwrap());
    Ok((data[5], paused, master, max_deposit, max_total))
}

/// The limits that apply to one deposit, read from the account passed last in the `AS2D` list:
/// `(paused, max_deposit, max_total)`, `(false, 0, 0)` for the uninitialised PDA. Any other account
/// (a different address, an owner other than this program or the System program, data on a
/// System-owned account, a malformed image, an image for another master) is rejected, so a client
/// cannot bypass the limits by substituting the account.
#[inline(never)]
pub(crate) fn read_deposit_limits_v1(
    program_id: &Pubkey,
    master_key: &Pubkey,
    limits: &AccountInfo<'_>,
) -> Result<(bool, u64, u64), ProgramError> {
    if limits.executable || limits.is_signer {
        return Err(ProgramError::Custom(POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT));
    }
    if *limits.owner == system_program::id() {
        let (expected, _) = pool_v24_deposit_limits_address(program_id, master_key);
        if *limits.key != expected || !limits.data_is_empty() {
            return Err(ProgramError::Custom(POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT));
        }
        return Ok((false, 0, 0));
    }
    if *limits.owner != *program_id {
        return Err(ProgramError::Custom(POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT));
    }
    let decoded = {
        let data = match limits.try_borrow_data() {
            Ok(data) => data,
            Err(err) => return Err(err),
        };
        match decode_deposit_limits_account_v1(&data) {
            Ok(v) => v,
            Err(err) => return Err(err),
        }
    };
    let (bump, paused, master, max_deposit, max_total) = decoded;
    if master != master_key.to_bytes()
        || !stored_bump_address_matches(
            &[POOL_V24_DEPOSIT_LIMITS_SEED, master_key.as_ref(), &[bump]],
            program_id,
            limits.key,
        )
    {
        return Err(ProgramError::Custom(POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT));
    }
    Ok((paused, max_deposit, max_total))
}

/// The limit predicate on one deposit: not paused, `amount <= max_deposit` unless `max_deposit` is
/// zero, and `total_after <= max_total` unless `max_total` is zero. `amount` is the deposit in base
/// units and `total_after` the vault's spendable balance after the deposit.
#[inline(always)]
pub fn deposit_within_limits_v1(
    paused: bool,
    max_deposit: u64,
    max_total: u64,
    amount: u64,
    total_after: u64,
) -> ProgramResult {
    if paused {
        return Err(ProgramError::Custom(POOL_V24_ERR_DEPOSITS_PAUSED));
    }
    if max_deposit != 0 && amount > max_deposit {
        return Err(ProgramError::Custom(POOL_V24_ERR_DEPOSIT_ABOVE_LIMIT));
    }
    if max_total != 0 && total_after > max_total {
        return Err(ProgramError::Custom(POOL_V24_ERR_POOL_TOTAL_ABOVE_LIMIT));
    }
    Ok(())
}

/// Encode `AS2L`: magic, version 1, paused (0/1), two zero bytes, max deposit (u64 LE), max total (u64 LE).
pub fn encode_set_deposit_limits_instruction_v1(
    paused: bool,
    max_deposit: u64,
    max_total: u64,
) -> [u8; POOL_V24_SET_DEPOSIT_LIMITS_INSTRUCTION_BYTES] {
    let mut out = [0u8; POOL_V24_SET_DEPOSIT_LIMITS_INSTRUCTION_BYTES];
    out[0..4].copy_from_slice(&POOL_V24_SET_DEPOSIT_LIMITS_MAGIC);
    out[4] = POOL_V24_SET_DEPOSIT_LIMITS_VERSION;
    out[5] = if paused { 1 } else { 0 };
    out[8..16].copy_from_slice(&max_deposit.to_le_bytes());
    out[16..24].copy_from_slice(&max_total.to_le_bytes());
    out
}

/// Decode `AS2L` to `(paused, max_deposit, max_total)`.
pub fn decode_set_deposit_limits_instruction_v1(
    bytes: &[u8],
) -> Result<(bool, u64, u64), ProgramError> {
    if bytes.len() != POOL_V24_SET_DEPOSIT_LIMITS_INSTRUCTION_BYTES
        || bytes[0..4] != POOL_V24_SET_DEPOSIT_LIMITS_MAGIC[..]
        || bytes[4] != POOL_V24_SET_DEPOSIT_LIMITS_VERSION
        || bytes[6] != 0
        || bytes[7] != 0
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let paused = match bytes[5] {
        0 => false,
        1 => true,
        _ => return Err(ProgramError::InvalidInstructionData),
    };
    let max_deposit = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
    let max_total = u64::from_le_bytes(bytes[16..24].try_into().unwrap());
    Ok((paused, max_deposit, max_total))
}

/// True when the instruction data names `AS2L`. The entrypoint lets only this instruction through
/// its transaction-level gate, so that a multisig upgrade authority can sign it through a CPI.
#[inline(always)]
pub(crate) fn is_set_deposit_limits_instruction_v1(instruction_data: &[u8]) -> bool {
    instruction_data.len() >= 4 && instruction_data[0..4] == POOL_V24_SET_DEPOSIT_LIMITS_MAGIC[..]
}

/// The master account of `AS2L`: Pool-owned, read-only, not a signer, a well-formed width-24 master
/// at its own stored-bump PDA (the same checks `AS2D` makes on its master).
#[inline(never)]
fn authenticate_limits_master_v1(program_id: &Pubkey, master_acct: &AccountInfo<'_>) -> ProgramResult {
    crate::history::require_program_account(master_acct, program_id, false)?;
    if master_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    let master = {
        let data = match master_acct.try_borrow_data() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        match decode_pool_v1_pair_forest_master_v1(&data) {
            Ok(m) => m,
            Err(_) => return Err(crate::error::PoolV1ProgramError::InvalidAccountType.into()),
        }
    };
    if !stored_bump_address_matches(
        &[
            crate::pair_forest::POOL_V1_PAIR_FOREST_MASTER_SEED,
            &master.identity.asset_mint,
            &[master.bump],
        ],
        program_id,
        master_acct.key,
    ) || master.identity.pool != master_acct.key.to_bytes()
    {
        return Err(crate::error::PoolV1ProgramError::InvalidPoolStateAddress.into());
    }
    Ok(())
}

/// The upgrade-authority check of `AS2L`: `programdata` is this program's ProgramData account (its
/// address under the upgradeable loader, owned by that loader, tag 3), its upgrade authority is
/// `Some(authority.key)`, and `authority` signed. `None` (an immutable program) is rejected with
/// its own code: once the program is final, the limits keep their last values.
#[inline(never)]
fn require_upgrade_authority_v1(
    program_id: &Pubkey,
    programdata: &AccountInfo<'_>,
    authority: &AccountInfo<'_>,
) -> ProgramResult {
    if *programdata.key != pool_v24_programdata_address(program_id)
        || *programdata.owner != bpf_loader_upgradeable::id()
    {
        return Err(ProgramError::Custom(POOL_V24_ERR_INVALID_LIMITS_AUTHORITY));
    }
    let stored = {
        let data = match programdata.try_borrow_data() {
            Ok(data) => data,
            Err(err) => return Err(err),
        };
        if data.len() < PROGRAMDATA_METADATA_BYTES || data[0..4] != [3u8, 0, 0, 0][..] {
            return Err(ProgramError::Custom(POOL_V24_ERR_INVALID_LIMITS_AUTHORITY));
        }
        let tag = data[PROGRAMDATA_OPTION_OFFSET];
        let mut key = [0u8; 32];
        key.copy_from_slice(&data[PROGRAMDATA_OPTION_OFFSET + 1..PROGRAMDATA_METADATA_BYTES]);
        (tag, key)
    };
    let (tag, key) = stored;
    if tag == 0 {
        return Err(ProgramError::Custom(POOL_V24_ERR_LIMITS_AUTHORITY_REVOKED));
    }
    if tag != 1 || Pubkey::new_from_array(key) != *authority.key || !authority.is_signer {
        return Err(ProgramError::Custom(POOL_V24_ERR_INVALID_LIMITS_AUTHORITY));
    }
    Ok(())
}

/// Whether `AS2L` creates the limits account (`true`, uninitialised PDA) or rewrites it (`false`,
/// an existing image for this master). Anything else is rejected before any call.
#[inline(never)]
fn plan_deposit_limits_account_v1(
    program_id: &Pubkey,
    master_key: &Pubkey,
    limits: &AccountInfo<'_>,
    expected: &Pubkey,
) -> Result<bool, ProgramError> {
    if *limits.key != *expected || limits.executable || limits.is_signer || !limits.is_writable {
        return Err(ProgramError::Custom(POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT));
    }
    if *limits.owner == *program_id {
        let decoded = {
            let data = match limits.try_borrow_data() {
                Ok(data) => data,
                Err(err) => return Err(err),
            };
            match decode_deposit_limits_account_v1(&data) {
                Ok(v) => v,
                Err(err) => return Err(err),
            }
        };
        let (_, _, master, _, _) = decoded;
        if master != master_key.to_bytes() {
            return Err(ProgramError::Custom(POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT));
        }
        Ok(false)
    } else if *limits.owner == system_program::id() && limits.data_is_empty() {
        Ok(true)
    } else {
        Err(ProgramError::Custom(POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT))
    }
}

/// `AS2L` handler. Accounts, exactly: `[master (read-only), limits PDA (writable), authority (signer;
/// writable when the account is created, since it pays the rent), Pool ProgramData (read-only),
/// System program]`. The only account it writes is the limits PDA.
#[inline(never)]
pub(crate) fn process_set_deposit_limits_w24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    instruction_data: &[u8],
    runtime: &mut R,
) -> ProgramResult {
    let (paused, max_deposit, max_total) =
        match decode_set_deposit_limits_instruction_v1(instruction_data) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    if accounts.len() != POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT {
        return Err(if accounts.len() < POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT {
            ProgramError::NotEnoughAccountKeys
        } else {
            ProgramError::InvalidArgument
        });
    }
    require_unique_accounts(accounts)?;
    let master_acct = &accounts[0];
    let limits_acct = &accounts[1];
    let authority = &accounts[2];
    let programdata = &accounts[3];
    let system_acct = &accounts[4];
    authenticate_limits_master_v1(program_id, master_acct)?;
    require_upgrade_authority_v1(program_id, programdata, authority)?;
    let (expected, bump) = pool_v24_deposit_limits_address(program_id, master_acct.key);
    let create = plan_deposit_limits_account_v1(program_id, master_acct.key, limits_acct, &expected)?;
    let image = encode_deposit_limits_account_v1(
        bump,
        paused,
        &master_acct.key.to_bytes(),
        max_deposit,
        max_total,
    );
    if create {
        require_payer_and_system_program(authority, system_acct)?;
        let b = [bump];
        let seeds: &[&[u8]] = &[POOL_V24_DEPOSIT_LIMITS_SEED, master_acct.key.as_ref(), &b];
        let created = create_or_allocate_pda_copy_v1(
            runtime,
            authority,
            limits_acct,
            system_acct,
            POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES,
            program_id,
            seeds,
        )?;
        if created.copied_owner != *program_id
            || created.copied_data.len() != POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES
        {
            return Err(crate::error::PoolV1ProgramError::InvalidFreshAccount.into());
        }
    }
    write_account_data_v1(limits_acct, 0, POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES, &image)
}

/// Client pre-check (not reachable from the entrypoint): the reason a deposit of `amount` base units
/// would be refused, given the limits account's data (`None` or empty for the uninitialised PDA) and
/// the vault's spendable balance before the deposit. `None` means the Pool would accept it as far as
/// the limits go.
pub fn deposit_limits_refusal_v1(
    limits_data: Option<&[u8]>,
    amount: u64,
    vault_spendable_before: u64,
) -> Option<&'static str> {
    let data = match limits_data {
        None => return None,
        Some(d) if d.is_empty() => return None,
        Some(d) => d,
    };
    let (_, paused, _, max_deposit, max_total) = match decode_deposit_limits_account_v1(data) {
        Ok(v) => v,
        Err(_) => return Some("the pool's deposit-limits account is malformed; the Pool will refuse the deposit"),
    };
    let total_after = vault_spendable_before.saturating_add(amount);
    match deposit_within_limits_v1(paused, max_deposit, max_total, amount, total_after) {
        Ok(()) => None,
        Err(ProgramError::Custom(POOL_V24_ERR_DEPOSITS_PAUSED)) => {
            Some("deposits to this pool are paused; withdrawals and transfers still work")
        }
        Err(ProgramError::Custom(POOL_V24_ERR_DEPOSIT_ABOVE_LIMIT)) => {
            Some("the amount is above this pool's maximum single deposit")
        }
        Err(_) => Some("this deposit would take the pool above its total cap"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::vec;
    use std::vec::Vec;

    #[test]
    fn instruction_round_trip_and_rejections() {
        for (p, d, t) in [(false, 0u64, 0u64), (true, 1, 2), (false, u64::MAX, 5_000_000_000)] {
            let ix = encode_set_deposit_limits_instruction_v1(p, d, t);
            assert_eq!(decode_set_deposit_limits_instruction_v1(&ix).unwrap(), (p, d, t));
        }
        let good = encode_set_deposit_limits_instruction_v1(false, 1, 2);
        let mut bad: Vec<Vec<u8>> = Vec::new();
        bad.push(good[..23].to_vec());
        let mut long = good.to_vec();
        long.push(0);
        bad.push(long);
        for (i, v) in [(0usize, b'X'), (4, 2), (5, 2), (6, 1), (7, 1)] {
            let mut b = good.to_vec();
            b[i] = v;
            bad.push(b);
        }
        for b in bad {
            assert_eq!(decode_set_deposit_limits_instruction_v1(&b), Err(ProgramError::InvalidInstructionData));
        }
        assert!(is_set_deposit_limits_instruction_v1(&good));
        assert!(!is_set_deposit_limits_instruction_v1(b"AS2"));
        assert!(!is_set_deposit_limits_instruction_v1(b"AS2D"));
    }

    #[test]
    fn account_round_trip_and_rejections() {
        let m = [9u8; 32];
        let img = encode_deposit_limits_account_v1(254, true, &m, 7, 8);
        assert_eq!(decode_deposit_limits_account_v1(&img).unwrap(), (254, true, m, 7, 8));
        let inv = Err(ProgramError::Custom(POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT));
        for (i, v) in [(0usize, 0u8), (4, 2), (6, 2), (7, 1), (56, 1), (63, 1)] {
            let mut b = img;
            b[i] = v;
            assert_eq!(decode_deposit_limits_account_v1(&b), inv);
        }
        assert_eq!(decode_deposit_limits_account_v1(&img[..63]), inv);
        assert_eq!(decode_deposit_limits_account_v1(&[]), inv);
    }

    #[test]
    fn limit_predicate_boundaries() {
        let ok: ProgramResult = Ok(());
        // unset = old behaviour
        assert_eq!(deposit_within_limits_v1(false, 0, 0, u64::MAX, u64::MAX), ok);
        // single deposit under / at / over
        assert_eq!(deposit_within_limits_v1(false, 100, 0, 99, 1_000), ok);
        assert_eq!(deposit_within_limits_v1(false, 100, 0, 100, 1_000), ok);
        assert_eq!(deposit_within_limits_v1(false, 100, 0, 101, 1_000), Err(ProgramError::Custom(POOL_V24_ERR_DEPOSIT_ABOVE_LIMIT)));
        // total under / at / over
        assert_eq!(deposit_within_limits_v1(false, 0, 500, 1, 499), ok);
        assert_eq!(deposit_within_limits_v1(false, 0, 500, 1, 500), ok);
        assert_eq!(deposit_within_limits_v1(false, 0, 500, 1, 501), Err(ProgramError::Custom(POOL_V24_ERR_POOL_TOTAL_ABOVE_LIMIT)));
        // paused wins over everything
        assert_eq!(deposit_within_limits_v1(true, 0, 0, 1, 1), Err(ProgramError::Custom(POOL_V24_ERR_DEPOSITS_PAUSED)));
    }

    #[test]
    fn client_refusal_messages() {
        assert_eq!(deposit_limits_refusal_v1(None, 5, 5), None);
        assert_eq!(deposit_limits_refusal_v1(Some(&[]), 5, 5), None);
        let m = [1u8; 32];
        let paused = encode_deposit_limits_account_v1(1, true, &m, 0, 0);
        assert!(deposit_limits_refusal_v1(Some(&paused), 1, 0).unwrap().contains("paused"));
        let capped = encode_deposit_limits_account_v1(1, false, &m, 10, 100);
        assert_eq!(deposit_limits_refusal_v1(Some(&capped), 10, 90), None);
        assert!(deposit_limits_refusal_v1(Some(&capped), 11, 0).unwrap().contains("maximum single"));
        assert!(deposit_limits_refusal_v1(Some(&capped), 10, 91).unwrap().contains("total cap"));
        assert!(deposit_limits_refusal_v1(Some(&[0u8; 3]), 1, 0).unwrap().contains("malformed"));
    }

    struct Acct {
        key: Pubkey,
        owner: Pubkey,
        lamports: u64,
        data: Vec<u8>,
        signer: bool,
        writable: bool,
        executable: bool,
    }
    impl Acct {
        fn new(key: Pubkey, owner: Pubkey, data: Vec<u8>) -> Self {
            Self { key, owner, lamports: 1_000_000, data, signer: false, writable: false, executable: false }
        }
        fn info(&mut self) -> AccountInfo<'_> {
            AccountInfo::new(&self.key, self.signer, self.writable, &mut self.lamports, &mut self.data, &self.owner, self.executable, 0)
        }
    }

    #[test]
    fn read_limits_accepts_only_the_right_account() {
        let program_id = Pubkey::new_from_array([3u8; 32]);
        let master = Pubkey::new_from_array([4u8; 32]);
        let (pda, bump) = pool_v24_deposit_limits_address(&program_id, &master);
        let inv = Err(ProgramError::Custom(POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT));
        // uninitialised PDA = unset (even prefunded)
        let mut a = Acct::new(pda, system_program::id(), vec![]);
        assert_eq!(read_deposit_limits_v1(&program_id, &master, &a.info()), Ok((false, 0, 0)));
        // wrong System-owned address
        let mut a = Acct::new(Pubkey::new_from_array([5u8; 32]), system_program::id(), vec![]);
        assert_eq!(read_deposit_limits_v1(&program_id, &master, &a.info()), inv);
        // System-owned with data
        let mut a = Acct::new(pda, system_program::id(), vec![0]);
        assert_eq!(read_deposit_limits_v1(&program_id, &master, &a.info()), inv);
        // initialised
        let img = encode_deposit_limits_account_v1(bump, false, &master.to_bytes(), 11, 22).to_vec();
        let mut a = Acct::new(pda, program_id, img.clone());
        assert_eq!(read_deposit_limits_v1(&program_id, &master, &a.info()), Ok((false, 11, 22)));
        // initialised image of another master (copied to this address)
        let other = encode_deposit_limits_account_v1(bump, true, &[6u8; 32], 0, 0).to_vec();
        let mut a = Acct::new(pda, program_id, other);
        assert_eq!(read_deposit_limits_v1(&program_id, &master, &a.info()), inv);
        // right image at a program-owned account with another address
        let mut a = Acct::new(Pubkey::new_from_array([7u8; 32]), program_id, img.clone());
        assert_eq!(read_deposit_limits_v1(&program_id, &master, &a.info()), inv);
        // foreign owner
        let mut a = Acct::new(pda, Pubkey::new_from_array([8u8; 32]), img.clone());
        assert_eq!(read_deposit_limits_v1(&program_id, &master, &a.info()), inv);
        // executable or signer
        let mut a = Acct::new(pda, program_id, img.clone());
        a.executable = true;
        assert_eq!(read_deposit_limits_v1(&program_id, &master, &a.info()), inv);
        let mut a = Acct::new(pda, program_id, img);
        a.signer = true;
        assert_eq!(read_deposit_limits_v1(&program_id, &master, &a.info()), inv);
    }

    fn programdata_bytes(tag: u8, auth: Pubkey) -> Vec<u8> {
        let mut d = vec![0u8; PROGRAMDATA_METADATA_BYTES + 8];
        d[0] = 3;
        d[4..12].copy_from_slice(&77u64.to_le_bytes());
        d[12] = tag;
        if tag == 1 {
            d[13..45].copy_from_slice(auth.as_ref());
        }
        d
    }

    #[test]
    fn upgrade_authority_check() {
        let program_id = Pubkey::new_from_array([3u8; 32]);
        let auth_key = Pubkey::new_from_array([10u8; 32]);
        let pd = pool_v24_programdata_address(&program_id);
        let loader = bpf_loader_upgradeable::id();
        let run = |pd_key: Pubkey, owner: Pubkey, data: Vec<u8>, signer: bool, who: Pubkey| {
            let mut p = Acct::new(pd_key, owner, data);
            let mut a = Acct::new(who, system_program::id(), vec![]);
            a.signer = signer;
            require_upgrade_authority_v1(&program_id, &p.info(), &a.info())
        };
        let bad = Err(ProgramError::Custom(POOL_V24_ERR_INVALID_LIMITS_AUTHORITY));
        assert_eq!(run(pd, loader, programdata_bytes(1, auth_key), true, auth_key), Ok(()));
        assert_eq!(run(pd, loader, programdata_bytes(1, auth_key), false, auth_key), bad);
        assert_eq!(run(pd, loader, programdata_bytes(1, auth_key), true, Pubkey::new_from_array([11u8; 32])), bad);
        assert_eq!(run(pd, loader, programdata_bytes(0, auth_key), true, auth_key), Err(ProgramError::Custom(POOL_V24_ERR_LIMITS_AUTHORITY_REVOKED)));
        assert_eq!(run(pd, loader, programdata_bytes(2, auth_key), true, auth_key), bad);
        assert_eq!(run(Pubkey::new_from_array([12u8; 32]), loader, programdata_bytes(1, auth_key), true, auth_key), bad);
        assert_eq!(run(pd, system_program::id(), programdata_bytes(1, auth_key), true, auth_key), bad);
        let mut wrong_tag = programdata_bytes(1, auth_key);
        wrong_tag[0] = 2;
        assert_eq!(run(pd, loader, wrong_tag, true, auth_key), bad);
        assert_eq!(run(pd, loader, programdata_bytes(1, auth_key)[..44].to_vec(), true, auth_key), bad);
    }
}
