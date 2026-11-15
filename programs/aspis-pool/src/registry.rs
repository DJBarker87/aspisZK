//! Read-only verifier-registry authentication for Pool V1.
//!
//! This module authorizes only an exact verifier/profile/release selection.
//! It does not invoke a verifier, accept a proof, reserve a nullifier, append a
//! note, or expose an instruction. Future spend code must bind the same fields
//! into the proof statement and authenticate verifier success before it may
//! call the crate-private state transition kernel.

use aspis_statement::pool_v1::{
    decode_verifier_registry_entry_v1, decode_verifier_registry_entry_v2,
    decode_verifier_registry_v1, decode_verifier_registry_v2, validate_verifier_policy_v1,
    VerifierEntryStatusV1, VerifierPolicyV1, POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
    POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
    POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
};
use solana_program::{account_info::AccountInfo, program_error::ProgramError, pubkey::Pubkey};
use solana_sdk_ids::bpf_loader_upgradeable;

use crate::{
    error::PoolV1ProgramError,
    processor::{absent_account_state_v1, account_state_v1, AccountStateV1},
};

pub const POOL_V1_VERIFIER_REGISTRY_SEED: &[u8] = b"aspis-verifier-registry-v1";
pub const POOL_V1_VERIFIER_ENTRY_SEED: &[u8] = b"aspis-verifier-entry-v1";
pub const POOL_V1_VERIFIER_REGISTRY_V2_SEED: &[u8] = b"aspis-verifier-registry-v2";
pub const POOL_V1_VERIFIER_ENTRY_V2_SEED: &[u8] = b"aspis-verifier-entry-v2";

pub fn pool_v1_verifier_registry_address(registry_program: &Pubkey, pool: &Pubkey) -> (Pubkey, u8) {
    Pubkey::find_program_address(
        &[POOL_V1_VERIFIER_REGISTRY_SEED, pool.as_ref()],
        registry_program,
    )
}

pub fn pool_v1_verifier_entry_address(
    registry_program: &Pubkey,
    pool: &Pubkey,
    profile_binding: &[u8; 32],
    release_binding: &[u8; 32],
) -> (Pubkey, u8) {
    Pubkey::find_program_address(
        &[
            POOL_V1_VERIFIER_ENTRY_SEED,
            pool.as_ref(),
            profile_binding,
            release_binding,
        ],
        registry_program,
    )
}

pub fn pool_v1_verifier_registry_v2_address(
    registry_program: &Pubkey,
    pool: &Pubkey,
) -> (Pubkey, u8) {
    Pubkey::find_program_address(
        &[POOL_V1_VERIFIER_REGISTRY_V2_SEED, pool.as_ref()],
        registry_program,
    )
}

pub fn pool_v1_verifier_entry_v2_address(
    registry_program: &Pubkey,
    pool: &Pubkey,
    profile_binding: &[u8; 32],
    release_binding: &[u8; 32],
) -> (Pubkey, u8) {
    Pubkey::find_program_address(
        &[
            POOL_V1_VERIFIER_ENTRY_V2_SEED,
            pool.as_ref(),
            profile_binding,
            release_binding,
        ],
        registry_program,
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct VerifierSelectionV1 {
    pub verifier_program: [u8; 32],
    pub profile_binding: [u8; 32],
    pub release_binding: [u8; 32],
    pub statement_version: u8,
}

/// Evidence returned only after the Pool policy, canonical registry and exact
/// active entry all agree at `current_slot`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AuthenticatedVerifierSelectionV1 {
    policy: VerifierPolicyV1,
    pool: [u8; 32],
    verifier_program: [u8; 32],
    profile_binding: [u8; 32],
    release_binding: [u8; 32],
    statement_version: u8,
    registry_generation: u64,
    /// V1 supports any explicitly accepted Solana loader. V2 certificates
    /// narrow the selected account to the exact immutable loader-v3 owner.
    expected_verifier_loader: Option<[u8; 32]>,
    /// Exact slot at which the registry/entry pair was authenticated.  Hot
    /// settlement paths must require this to equal their settlement slot so a
    /// capability obtained before a pause or retirement cannot be replayed.
    authenticated_at_slot: u64,
}

impl AuthenticatedVerifierSelectionV1 {
    pub(crate) fn matches_policy(self, policy: &VerifierPolicyV1) -> bool {
        self.policy == *policy
    }

    pub(crate) fn matches(
        self,
        pool: [u8; 32],
        verifier_program: [u8; 32],
        profile_binding: [u8; 32],
        release_binding: [u8; 32],
        statement_version: u8,
    ) -> bool {
        self.pool == pool
            && self.verifier_program == verifier_program
            && self.profile_binding == profile_binding
            && self.release_binding == release_binding
            && self.statement_version == statement_version
    }

    pub(crate) fn registry_generation(self) -> u64 {
        self.registry_generation
    }

    pub(crate) fn authenticated_at_slot(self) -> u64 {
        self.authenticated_at_slot
    }

    pub(crate) fn matches_verifier_owner(self, owner: &Pubkey) -> bool {
        self.expected_verifier_loader
            .map(|expected| owner.to_bytes() == expected)
            .unwrap_or(true)
    }
}

/// The check of the frozen `require_readonly_registry_account` (frozen order and errors) on the account's owner and
/// flags as values (round 2f).
fn require_readonly_registry_values(
    account: &AccountStateV1,
    registry_program: &Pubkey,
    invalid: PoolV1ProgramError,
) -> Result<(), ProgramError> {
    if account.account_owner != *registry_program
        || account.account_executable
        || account.account_is_writable
        || account.account_is_signer
    {
        return Err(invalid.into());
    }
    Ok(())
}

/// Authenticate exactly `[registry, entry]` without mutating either account.
///
/// This is deliberately an internal precondition checker, not verifier
/// dispatch. The caller must additionally prove that the accepted proof
/// statement binds the returned Pool and verifier selection, then authenticate
/// the exact verifier result before any Pool write.
///
/// Round 2f: the two accounts' keys, owners, flags and data are read here and passed to
/// `authenticate_verifier_selection_values_v1`, which makes the frozen checks in the frozen order. A slice that does
/// not hold exactly two accounts is passed with its length and stand-in values that are never looked at.
pub(crate) fn authenticate_verifier_selection_v1(
    pool: &Pubkey,
    policy: &VerifierPolicyV1,
    accounts: &[AccountInfo],
    selection: VerifierSelectionV1,
    current_slot: u64,
) -> Result<AuthenticatedVerifierSelectionV1, ProgramError> {
    if accounts.len() != 2 {
        let absent = absent_account_state_v1();
        return authenticate_verifier_selection_values_v1(
            pool,
            policy,
            accounts.len(),
            &absent,
            &[],
            &absent,
            &[],
            selection,
            current_slot,
        );
    }
    let registry_data = match accounts[0].try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    let entry_data = match accounts[1].try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    authenticate_verifier_selection_values_v1(
        pool,
        policy,
        2,
        &account_state_v1(&accounts[0]),
        &registry_data,
        &account_state_v1(&accounts[1]),
        &entry_data,
        selection,
        current_slot,
    )
}

/// The frozen `authenticate_verifier_selection_v1` (frozen order and errors) on values: `account_count` is the length
/// of the frozen account slice, `registry_account`/`registry_data` and `entry_account`/`entry_data` the keys, owners,
/// flags and data of its two accounts (looked at only when `account_count` is 2).
#[allow(clippy::too_many_arguments)]
pub(crate) fn authenticate_verifier_selection_values_v1(
    pool: &Pubkey,
    policy: &VerifierPolicyV1,
    account_count: usize,
    registry_account: &AccountStateV1,
    registry_data: &[u8],
    entry_account: &AccountStateV1,
    entry_data: &[u8],
    selection: VerifierSelectionV1,
    current_slot: u64,
) -> Result<AuthenticatedVerifierSelectionV1, ProgramError> {
    validate_verifier_policy_v1(policy).map_err(|_| PoolV1ProgramError::InvalidVerifierRegistry)?;
    if policy.flags & POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT != 0 {
        return authenticate_verifier_selection_values_v2(
            pool,
            policy,
            account_count,
            registry_account,
            registry_data,
            entry_account,
            entry_data,
            selection,
            current_slot,
        );
    }
    // A length check and indexing instead of the slice pattern over AccountInfo values
    // (Inconsistent projection: PtrMetadata); same errors for the same lengths.
    if account_count != 2 {
        return Err(if account_count < 2 {
            ProgramError::NotEnoughAccountKeys
        } else {
            ProgramError::InvalidArgument
        });
    }
    let registry_program = Pubkey::new_from_array(policy.registry_program);

    require_readonly_registry_values(
        registry_account,
        &registry_program,
        PoolV1ProgramError::InvalidVerifierRegistry,
    )?;
    if registry_account.account_key != pool_v1_verifier_registry_address(&registry_program, pool).0 {
        return Err(PoolV1ProgramError::InvalidVerifierRegistryAddress.into());
    }
    let registry = decode_verifier_registry_v1(registry_data)
        .map_err(|_| PoolV1ProgramError::InvalidVerifierRegistry)?;
    let policy_requires_immutable =
        policy.flags & POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY != 0;
    if registry.pool != pool.to_bytes()
        || registry.authority != policy.registry_authority
        || registry.policy_binding != policy.policy_binding
        || registry.is_immutable() != policy_requires_immutable
    {
        return Err(PoolV1ProgramError::InvalidVerifierRegistry.into());
    }
    if registry.is_paused() {
        return Err(PoolV1ProgramError::VerifierRegistryPaused.into());
    }

    require_readonly_registry_values(
        entry_account,
        &registry_program,
        PoolV1ProgramError::InvalidVerifierEntry,
    )?;
    let expected_entry = pool_v1_verifier_entry_address(
        &registry_program,
        pool,
        &selection.profile_binding,
        &selection.release_binding,
    )
    .0;
    if entry_account.account_key != expected_entry {
        return Err(PoolV1ProgramError::InvalidVerifierEntryAddress.into());
    }
    let entry = decode_verifier_registry_entry_v1(entry_data)
        .map_err(|_| PoolV1ProgramError::InvalidVerifierEntry)?;
    if entry.pool != pool.to_bytes()
        || entry.policy_binding != policy.policy_binding
        || entry.verifier_program != selection.verifier_program
        || entry.profile_binding != selection.profile_binding
        || entry.release_binding != selection.release_binding
        || entry.statement_version != selection.statement_version
    {
        return Err(PoolV1ProgramError::VerifierSelectionMismatch.into());
    }
    if entry.status != VerifierEntryStatusV1::Active {
        return Err(PoolV1ProgramError::VerifierEntryInactive.into());
    }
    if current_slot < entry.activation_slot {
        return Err(PoolV1ProgramError::VerifierEntryNotActiveYet.into());
    }
    if entry.retirement_slot != POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT
        && current_slot >= entry.retirement_slot
    {
        return Err(PoolV1ProgramError::VerifierEntryRetired.into());
    }

    Ok(AuthenticatedVerifierSelectionV1 {
        policy: *policy,
        pool: entry.pool,
        verifier_program: entry.verifier_program,
        profile_binding: entry.profile_binding,
        release_binding: entry.release_binding,
        statement_version: entry.statement_version,
        registry_generation: registry.generation,
        expected_verifier_loader: None,
        authenticated_at_slot: current_slot,
    })
}

/// One `create_program_address` with a stored bump; an on-curve result or a
/// different address is a mismatch. This authenticates an existing account
/// only under the premise that its owner program creates accounts at its PDAs
/// exclusively at canonical bumps; it does not establish canonicality.
pub(crate) fn stored_bump_address_matches(
    seeds_with_bump: &[&[u8]],
    program_id: &Pubkey,
    key: &Pubkey,
) -> bool {
    Pubkey::create_program_address(seeds_with_bump, program_id).is_ok_and(|address| &address == key)
}

/// The frozen `authenticate_verifier_selection_v2` (frozen order and errors) on values, as
/// `authenticate_verifier_selection_values_v1` (round 2f).
#[allow(clippy::too_many_arguments)]
fn authenticate_verifier_selection_values_v2(
    pool: &Pubkey,
    policy: &VerifierPolicyV1,
    account_count: usize,
    registry_account: &AccountStateV1,
    registry_data: &[u8],
    entry_account: &AccountStateV1,
    entry_data: &[u8],
    selection: VerifierSelectionV1,
    current_slot: u64,
) -> Result<AuthenticatedVerifierSelectionV1, ProgramError> {
    // A length check and indexing instead of the slice pattern over AccountInfo values
    // (Inconsistent projection: PtrMetadata); same errors for the same lengths.
    if account_count != 2 {
        return Err(if account_count < 2 {
            ProgramError::NotEnoughAccountKeys
        } else {
            ProgramError::InvalidArgument
        });
    }
    let registry_program = Pubkey::new_from_array(policy.registry_program);
    let loader = bpf_loader_upgradeable::id();

    require_readonly_registry_values(
        registry_account,
        &registry_program,
        PoolV1ProgramError::InvalidVerifierRegistry,
    )?;
    // Stored canonical bumps (G_R1.8 pattern). The registry program writes the
    // canonical registry/programdata bumps at initialization and re-checks
    // them in its decoder; only it can create accounts at its PDAs. One
    // `create_program_address` per address replaces each bump search. A
    // mismatch falls back to the canonical search only to keep the previous
    // error precedence (address error before image error) on rejection paths.
    // The locals holding the decoded registry are not named `registry` (the name of an
    // emitted module); renamed `registry_image`.
    let registry_image = decode_verifier_registry_v2(registry_data).ok();
    let registry_address_matches = registry_image.as_ref().is_some_and(|registry_image| {
        stored_bump_address_matches(
            &[
                POOL_V1_VERIFIER_REGISTRY_V2_SEED,
                pool.as_ref(),
                &[registry_image.bump],
            ],
            &registry_program,
            &registry_account.account_key,
        )
    });
    if !registry_address_matches
        && registry_account.account_key != pool_v1_verifier_registry_v2_address(&registry_program, pool).0
    {
        return Err(PoolV1ProgramError::InvalidVerifierRegistryAddress.into());
    }
    let registry_image = match registry_image {
        Some(value) => value,
        None => return Err(PoolV1ProgramError::InvalidVerifierRegistry.into()),
    };
    let expected_registry_programdata = Pubkey::create_program_address(
        &[registry_program.as_ref(), &[registry_image.programdata_bump]],
        &loader,
    )
    .map_err(|_| PoolV1ProgramError::InvalidVerifierRegistry)?;
    if !registry_address_matches
        || registry_image.pool != pool.to_bytes()
        || registry_image.authority != policy.registry_authority
        || registry_image.policy_binding != policy.policy_binding
        || !registry_image.is_immutable()
        || registry_image.registry_program != policy.registry_program
        || registry_image.loader_program != loader.to_bytes()
        || registry_image.programdata_address != expected_registry_programdata.to_bytes()
    {
        return Err(PoolV1ProgramError::InvalidVerifierRegistry.into());
    }
    if registry_image.is_paused() {
        return Err(PoolV1ProgramError::VerifierRegistryPaused.into());
    }

    require_readonly_registry_values(
        entry_account,
        &registry_program,
        PoolV1ProgramError::InvalidVerifierEntry,
    )?;
    let entry = decode_verifier_registry_entry_v2(entry_data).ok();
    let entry_address_matches = entry.as_ref().is_some_and(|entry| {
        stored_bump_address_matches(
            &[
                POOL_V1_VERIFIER_ENTRY_V2_SEED,
                pool.as_ref(),
                &selection.profile_binding,
                &selection.release_binding,
                &[entry.bump],
            ],
            &registry_program,
            &entry_account.account_key,
        )
    });
    if !entry_address_matches
        && entry_account.account_key
            != pool_v1_verifier_entry_v2_address(
                &registry_program,
                pool,
                &selection.profile_binding,
                &selection.release_binding,
            )
            .0
    {
        return Err(PoolV1ProgramError::InvalidVerifierEntryAddress.into());
    }
    let entry = match entry {
        Some(value) => value,
        None => return Err(PoolV1ProgramError::InvalidVerifierEntry.into()),
    };
    if !entry_address_matches {
        return Err(PoolV1ProgramError::InvalidVerifierEntry.into());
    }
    // Translatable form (emitter line break): the entry checks and the result are a helper, in the same order; at this
    // nesting depth the emitted record literal was broken across lines (run X2c-pool-c8, 64 errors).
    verifier_selection_from_entry_v2(
        pool,
        policy,
        &selection,
        &entry,
        registry_image.generation,
        &loader,
        current_slot,
    )
}

/// The tail of `authenticate_verifier_selection_v2` (frozen order and errors) over the decoded entry.
fn verifier_selection_from_entry_v2(
    pool: &Pubkey,
    policy: &VerifierPolicyV1,
    selection: &VerifierSelectionV1,
    entry: &aspis_statement::pool_v1::VerifierRegistryEntryV2,
    registry_generation: u64,
    loader: &Pubkey,
    current_slot: u64,
) -> Result<AuthenticatedVerifierSelectionV1, ProgramError> {
    let selected_program = Pubkey::new_from_array(selection.verifier_program);
    let expected_verifier_programdata = Pubkey::create_program_address(
        &[selected_program.as_ref(), &[entry.programdata_bump]],
        loader,
    )
    .map_err(|_| PoolV1ProgramError::VerifierSelectionMismatch)?;
    if entry.pool != pool.to_bytes()
        || entry.policy_binding != policy.policy_binding
        || entry.verifier_program != selection.verifier_program
        || entry.profile_binding != selection.profile_binding
        || entry.release_binding != selection.release_binding
        || entry.statement_version != selection.statement_version
        || entry.loader_program != loader.to_bytes()
        || entry.programdata_address != expected_verifier_programdata.to_bytes()
        || entry.expected_upgrade_authority != [0u8; 32]
    {
        return Err(PoolV1ProgramError::VerifierSelectionMismatch.into());
    }
    if entry.status != VerifierEntryStatusV1::Active {
        return Err(PoolV1ProgramError::VerifierEntryInactive.into());
    }
    if current_slot < entry.activation_slot {
        return Err(PoolV1ProgramError::VerifierEntryNotActiveYet.into());
    }
    if entry.retirement_slot != POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT
        && current_slot >= entry.retirement_slot
    {
        return Err(PoolV1ProgramError::VerifierEntryRetired.into());
    }

    Ok(AuthenticatedVerifierSelectionV1 {
        policy: *policy,
        pool: entry.pool,
        verifier_program: entry.verifier_program,
        profile_binding: entry.profile_binding,
        release_binding: entry.release_binding,
        statement_version: entry.statement_version,
        registry_generation,
        expected_verifier_loader: Some(loader.to_bytes()),
        authenticated_at_slot: current_slot,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use aspis_statement::pool_v1::{
        encode_verifier_registry_entry_v1, encode_verifier_registry_entry_v2,
        encode_verifier_registry_v1, encode_verifier_registry_v2, VerifierRegistryEntryV1,
        VerifierRegistryEntryV2, VerifierRegistryV1, VerifierRegistryV2,
        POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
        POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
        POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE, POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED,
    };
    use solana_program::clock::Epoch;

    fn policy(registry_program: Pubkey) -> VerifierPolicyV1 {
        VerifierPolicyV1 {
            flags: 0,
            registry_program: registry_program.to_bytes(),
            registry_authority: [7u8; 32],
            policy_binding: [8u8; 32],
        }
    }

    fn selection() -> VerifierSelectionV1 {
        VerifierSelectionV1 {
            verifier_program: [9u8; 32],
            profile_binding: [10u8; 32],
            release_binding: [11u8; 32],
            statement_version: 1,
        }
    }

    fn registry(pool: Pubkey, flags: u8) -> VerifierRegistryV1 {
        VerifierRegistryV1 {
            bump: 0,
            flags,
            pool: pool.to_bytes(),
            authority: [7u8; 32],
            policy_binding: [8u8; 32],
            generation: 3,
            minimum_activation_delay_slots: 32,
        }
    }

    fn entry(pool: Pubkey) -> VerifierRegistryEntryV1 {
        let selection = selection();
        VerifierRegistryEntryV1 {
            bump: 0,
            status: VerifierEntryStatusV1::Active,
            statement_version: selection.statement_version,
            pool: pool.to_bytes(),
            verifier_program: selection.verifier_program,
            profile_binding: selection.profile_binding,
            release_binding: selection.release_binding,
            activation_slot: 100,
            retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
            policy_binding: [8u8; 32],
        }
    }

    fn immutable_deployment_policy(registry_program: Pubkey) -> VerifierPolicyV1 {
        VerifierPolicyV1 {
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
                | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
            registry_program: registry_program.to_bytes(),
            registry_authority: [0u8; 32],
            policy_binding: [8u8; 32],
        }
    }

    fn registry_v2(registry_program: Pubkey, pool: Pubkey) -> VerifierRegistryV2 {
        let (programdata, programdata_bump) = Pubkey::find_program_address(
            &[registry_program.as_ref()],
            &bpf_loader_upgradeable::id(),
        );
        VerifierRegistryV2 {
            bump: pool_v1_verifier_registry_v2_address(&registry_program, &pool).1,
            programdata_bump,
            flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
            pool: pool.to_bytes(),
            authority: [0u8; 32],
            policy_binding: [8u8; 32],
            generation: 4,
            minimum_activation_delay_slots: 32,
            registry_program: registry_program.to_bytes(),
            loader_program: bpf_loader_upgradeable::id().to_bytes(),
            programdata_address: programdata.to_bytes(),
            executable_hash: [0xA5; 32],
        }
    }

    fn entry_v2(registry_program: Pubkey, pool: Pubkey) -> VerifierRegistryEntryV2 {
        let selection = selection();
        let verifier = Pubkey::new_from_array(selection.verifier_program);
        let (programdata, programdata_bump) =
            Pubkey::find_program_address(&[verifier.as_ref()], &bpf_loader_upgradeable::id());
        VerifierRegistryEntryV2 {
            bump: pool_v1_verifier_entry_v2_address(
                &registry_program,
                &pool,
                &selection.profile_binding,
                &selection.release_binding,
            )
            .1,
            programdata_bump,
            status: VerifierEntryStatusV1::Active,
            statement_version: selection.statement_version,
            pool: pool.to_bytes(),
            verifier_program: selection.verifier_program,
            profile_binding: selection.profile_binding,
            release_binding: selection.release_binding,
            loader_program: bpf_loader_upgradeable::id().to_bytes(),
            programdata_address: programdata.to_bytes(),
            executable_hash: [0x5A; 32],
            expected_upgrade_authority: [0u8; 32],
            activation_slot: 100,
            retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
            policy_binding: [8u8; 32],
        }
    }

    fn account<'a>(
        key: &'a Pubkey,
        owner: &'a Pubkey,
        lamports: &'a mut u64,
        data: &'a mut [u8],
    ) -> AccountInfo<'a> {
        AccountInfo::new(
            key,
            false,
            false,
            lamports,
            data,
            owner,
            false,
            Epoch::default(),
        )
    }

    #[test]
    fn immutable_deployment_policy_selects_only_canonical_v2_certificates_and_loader_v3_owner() {
        let registry_program = Pubkey::new_unique();
        let pool = Pubkey::new_unique();
        let policy = immutable_deployment_policy(registry_program);
        let selection = selection();
        let registry_key = pool_v1_verifier_registry_v2_address(&registry_program, &pool).0;
        let entry_key = pool_v1_verifier_entry_v2_address(
            &registry_program,
            &pool,
            &selection.profile_binding,
            &selection.release_binding,
        )
        .0;
        let mut registry_data =
            encode_verifier_registry_v2(&registry_v2(registry_program, pool)).unwrap();
        let mut entry_data =
            encode_verifier_registry_entry_v2(&entry_v2(registry_program, pool)).unwrap();
        let registry_before = registry_data;
        let entry_before = entry_data;
        let mut registry_lamports = 1;
        let mut entry_lamports = 1;
        let registry_account = account(
            &registry_key,
            &registry_program,
            &mut registry_lamports,
            &mut registry_data,
        );
        let entry_account = account(
            &entry_key,
            &registry_program,
            &mut entry_lamports,
            &mut entry_data,
        );

        let authenticated = authenticate_verifier_selection_v1(
            &pool,
            &policy,
            &[registry_account, entry_account],
            selection,
            100,
        )
        .unwrap();
        assert!(authenticated.matches_verifier_owner(&bpf_loader_upgradeable::id()));
        assert!(!authenticated.matches_verifier_owner(&solana_sdk_ids::bpf_loader::id()));
        assert_eq!(authenticated.registry_generation(), 4);
        assert_eq!(registry_data, registry_before);
        assert_eq!(entry_data, entry_before);

        for mutation in 0..5 {
            let mut registry_value = registry_v2(registry_program, pool);
            let mut entry_value = entry_v2(registry_program, pool);
            match mutation {
                0 => registry_value.loader_program = solana_sdk_ids::bpf_loader::id().to_bytes(),
                1 => registry_value.registry_program = Pubkey::new_unique().to_bytes(),
                2 => entry_value.loader_program = solana_sdk_ids::loader_v4::id().to_bytes(),
                3 => entry_value.expected_upgrade_authority = [1u8; 32],
                4 => entry_value.verifier_program = [0xCC; 32],
                _ => unreachable!(),
            }
            let mut mutated_registry_data = encode_verifier_registry_v2(&registry_value).unwrap();
            let mut mutated_entry_data = encode_verifier_registry_entry_v2(&entry_value)
                .unwrap_or_else(|_| {
                    // A nonzero expected authority is rejected by the canonical
                    // codec before the Pool ever considers the account.
                    let mut bytes =
                        encode_verifier_registry_entry_v2(&entry_v2(registry_program, pool))
                            .unwrap();
                    bytes[232] = 1;
                    bytes
                });
            let mut registry_lamports = 1;
            let mut entry_lamports = 1;
            let registry_account = account(
                &registry_key,
                &registry_program,
                &mut registry_lamports,
                &mut mutated_registry_data,
            );
            let entry_account = account(
                &entry_key,
                &registry_program,
                &mut entry_lamports,
                &mut mutated_entry_data,
            );
            assert!(
                authenticate_verifier_selection_v1(
                    &pool,
                    &policy,
                    &[registry_account, entry_account],
                    selection,
                    100,
                )
                .is_err(),
                "mutation {mutation}"
            );
        }
    }

    #[test]
    fn v2_stored_bumps_every_noncanonical_bump_and_wrong_address_fail_closed() {
        let registry_program = Pubkey::new_unique();
        let pool = Pubkey::new_unique();
        let policy = immutable_deployment_policy(registry_program);
        let selection = selection();
        let registry_key = pool_v1_verifier_registry_v2_address(&registry_program, &pool).0;
        let entry_key = pool_v1_verifier_entry_v2_address(
            &registry_program,
            &pool,
            &selection.profile_binding,
            &selection.release_binding,
        )
        .0;
        let run = |registry_value: &VerifierRegistryV2,
                   entry_value: &VerifierRegistryEntryV2,
                   registry_key: &Pubkey,
                   entry_key: &Pubkey| {
            let mut registry_data = encode_verifier_registry_v2(registry_value).unwrap();
            let mut entry_data = encode_verifier_registry_entry_v2(entry_value).unwrap();
            let (mut registry_lamports, mut entry_lamports) = (1, 1);
            let registry_account = account(
                registry_key,
                &registry_program,
                &mut registry_lamports,
                &mut registry_data,
            );
            let entry_account = account(
                entry_key,
                &registry_program,
                &mut entry_lamports,
                &mut entry_data,
            );
            authenticate_verifier_selection_v1(
                &pool,
                &policy,
                &[registry_account, entry_account],
                selection,
                100,
            )
            .map(|_| ())
        };
        let registry_value = registry_v2(registry_program, pool);
        let entry_value = entry_v2(registry_program, pool);
        assert_eq!(
            run(&registry_value, &entry_value, &registry_key, &entry_key),
            Ok(())
        );

        for bump in 0..=u8::MAX {
            if bump != registry_value.bump {
                let mutated = VerifierRegistryV2 {
                    bump,
                    ..registry_value
                };
                assert_eq!(
                    run(&mutated, &entry_value, &registry_key, &entry_key),
                    Err(PoolV1ProgramError::InvalidVerifierRegistry.into()),
                    "registry bump {bump}"
                );
            }
            if bump != registry_value.programdata_bump {
                let mutated = VerifierRegistryV2 {
                    programdata_bump: bump,
                    ..registry_value
                };
                assert_eq!(
                    run(&mutated, &entry_value, &registry_key, &entry_key),
                    Err(PoolV1ProgramError::InvalidVerifierRegistry.into()),
                    "registry programdata bump {bump}"
                );
            }
            if bump != entry_value.bump {
                let mutated = VerifierRegistryEntryV2 {
                    bump,
                    ..entry_value
                };
                assert_eq!(
                    run(&registry_value, &mutated, &registry_key, &entry_key),
                    Err(PoolV1ProgramError::InvalidVerifierEntry.into()),
                    "entry bump {bump}"
                );
            }
            if bump != entry_value.programdata_bump {
                let mutated = VerifierRegistryEntryV2 {
                    programdata_bump: bump,
                    ..entry_value
                };
                assert_eq!(
                    run(&registry_value, &mutated, &registry_key, &entry_key),
                    Err(PoolV1ProgramError::VerifierSelectionMismatch.into()),
                    "entry programdata bump {bump}"
                );
            }
        }

        // Wrong accounts keep the address errors, including a valid image
        // presented at another key and the registry image at the entry key.
        assert_eq!(
            run(
                &registry_value,
                &entry_value,
                &Pubkey::new_unique(),
                &entry_key
            ),
            Err(PoolV1ProgramError::InvalidVerifierRegistryAddress.into())
        );
        assert_eq!(
            run(
                &registry_value,
                &entry_value,
                &registry_key,
                &Pubkey::new_unique()
            ),
            Err(PoolV1ProgramError::InvalidVerifierEntryAddress.into())
        );
        assert_eq!(
            run(&registry_value, &entry_value, &entry_key, &entry_key),
            Err(PoolV1ProgramError::InvalidVerifierRegistryAddress.into())
        );
        // A forged image that stores the bump of a different off-curve PDA
        // of the same seeds is rejected at the canonical key.
        let other_bump = (0..registry_value.bump)
            .rev()
            .find(|bump| {
                Pubkey::create_program_address(
                    &[POOL_V1_VERIFIER_REGISTRY_V2_SEED, pool.as_ref(), &[*bump]],
                    &registry_program,
                )
                .is_ok()
            })
            .unwrap();
        let forged = VerifierRegistryV2 {
            bump: other_bump,
            ..registry_value
        };
        assert_eq!(
            run(&forged, &entry_value, &registry_key, &entry_key),
            Err(PoolV1ProgramError::InvalidVerifierRegistry.into())
        );
    }

    #[test]
    fn canonical_active_entry_authorizes_exact_selection_without_writes() {
        let registry_program = Pubkey::new_unique();
        let pool = Pubkey::new_unique();
        let policy = policy(registry_program);
        let selection = selection();
        let registry_key = pool_v1_verifier_registry_address(&registry_program, &pool).0;
        let entry_key = pool_v1_verifier_entry_address(
            &registry_program,
            &pool,
            &selection.profile_binding,
            &selection.release_binding,
        )
        .0;
        let mut registry_data = encode_verifier_registry_v1(&registry(pool, 0)).unwrap();
        let mut entry_data = encode_verifier_registry_entry_v1(&entry(pool)).unwrap();
        let registry_before = registry_data;
        let entry_before = entry_data;
        let mut registry_lamports = 1;
        let mut entry_lamports = 1;
        let registry_account = account(
            &registry_key,
            &registry_program,
            &mut registry_lamports,
            &mut registry_data,
        );
        let entry_account = account(
            &entry_key,
            &registry_program,
            &mut entry_lamports,
            &mut entry_data,
        );

        let authenticated = authenticate_verifier_selection_v1(
            &pool,
            &policy,
            &[registry_account, entry_account],
            selection,
            100,
        )
        .unwrap();
        assert!(authenticated.matches(
            pool.to_bytes(),
            selection.verifier_program,
            selection.profile_binding,
            selection.release_binding,
            selection.statement_version,
        ));
        assert_eq!(authenticated.registry_generation(), 3);
        assert_eq!(authenticated.authenticated_at_slot(), 100);
        assert_eq!(registry_data, registry_before);
        assert_eq!(entry_data, entry_before);
    }

    #[test]
    fn wrong_entry_pda_and_mismatched_selection_fail_closed() {
        let registry_program = Pubkey::new_unique();
        let pool = Pubkey::new_unique();
        let policy = policy(registry_program);
        let selection = selection();
        let registry_key = pool_v1_verifier_registry_address(&registry_program, &pool).0;
        let wrong_entry_key = Pubkey::new_unique();
        let mut registry_data = encode_verifier_registry_v1(&registry(pool, 0)).unwrap();
        let mut entry_data = encode_verifier_registry_entry_v1(&entry(pool)).unwrap();
        let mut registry_lamports = 1;
        let mut entry_lamports = 1;
        let registry_account = account(
            &registry_key,
            &registry_program,
            &mut registry_lamports,
            &mut registry_data,
        );
        let entry_account = account(
            &wrong_entry_key,
            &registry_program,
            &mut entry_lamports,
            &mut entry_data,
        );
        assert_eq!(
            authenticate_verifier_selection_v1(
                &pool,
                &policy,
                &[registry_account, entry_account],
                selection,
                100,
            ),
            Err(PoolV1ProgramError::InvalidVerifierEntryAddress.into())
        );

        let entry_key = pool_v1_verifier_entry_address(
            &registry_program,
            &pool,
            &selection.profile_binding,
            &selection.release_binding,
        )
        .0;
        let mut registry_lamports = 1;
        let mut entry_lamports = 1;
        let registry_account = account(
            &registry_key,
            &registry_program,
            &mut registry_lamports,
            &mut registry_data,
        );
        let entry_account = account(
            &entry_key,
            &registry_program,
            &mut entry_lamports,
            &mut entry_data,
        );
        assert_eq!(
            authenticate_verifier_selection_v1(
                &pool,
                &policy,
                &[registry_account, entry_account],
                VerifierSelectionV1 {
                    verifier_program: [12u8; 32],
                    ..selection
                },
                100,
            ),
            Err(PoolV1ProgramError::VerifierSelectionMismatch.into())
        );
    }

    #[test]
    fn wrong_registry_pda_or_owner_is_rejected_before_entry_acceptance() {
        let registry_program = Pubkey::new_unique();
        let wrong_owner = Pubkey::new_unique();
        let pool = Pubkey::new_unique();
        let policy = policy(registry_program);
        let selection = selection();
        let registry_key = pool_v1_verifier_registry_address(&registry_program, &pool).0;
        let wrong_registry_key = Pubkey::new_unique();
        let entry_key = pool_v1_verifier_entry_address(
            &registry_program,
            &pool,
            &selection.profile_binding,
            &selection.release_binding,
        )
        .0;
        let mut registry_data = encode_verifier_registry_v1(&registry(pool, 0)).unwrap();
        let mut entry_data = encode_verifier_registry_entry_v1(&entry(pool)).unwrap();

        let mut registry_lamports = 1;
        let mut entry_lamports = 1;
        let registry_account = account(
            &wrong_registry_key,
            &registry_program,
            &mut registry_lamports,
            &mut registry_data,
        );
        let entry_account = account(
            &entry_key,
            &registry_program,
            &mut entry_lamports,
            &mut entry_data,
        );
        assert_eq!(
            authenticate_verifier_selection_v1(
                &pool,
                &policy,
                &[registry_account, entry_account],
                selection,
                100,
            ),
            Err(PoolV1ProgramError::InvalidVerifierRegistryAddress.into())
        );

        let mut registry_lamports = 1;
        let mut entry_lamports = 1;
        let registry_account = account(
            &registry_key,
            &wrong_owner,
            &mut registry_lamports,
            &mut registry_data,
        );
        let entry_account = account(
            &entry_key,
            &registry_program,
            &mut entry_lamports,
            &mut entry_data,
        );
        assert_eq!(
            authenticate_verifier_selection_v1(
                &pool,
                &policy,
                &[registry_account, entry_account],
                selection,
                100,
            ),
            Err(PoolV1ProgramError::InvalidVerifierRegistry.into())
        );
    }

    #[test]
    fn paused_preactivation_and_retired_entries_are_rejected() {
        let registry_program = Pubkey::new_unique();
        let pool = Pubkey::new_unique();
        let policy = policy(registry_program);
        let selection = selection();
        let registry_key = pool_v1_verifier_registry_address(&registry_program, &pool).0;
        let entry_key = pool_v1_verifier_entry_address(
            &registry_program,
            &pool,
            &selection.profile_binding,
            &selection.release_binding,
        )
        .0;

        let run = |registry_value: VerifierRegistryV1,
                   entry_value: VerifierRegistryEntryV1,
                   slot: u64| {
            let mut registry_data = encode_verifier_registry_v1(&registry_value).unwrap();
            let mut entry_data = encode_verifier_registry_entry_v1(&entry_value).unwrap();
            let mut registry_lamports = 1;
            let mut entry_lamports = 1;
            let registry_account = account(
                &registry_key,
                &registry_program,
                &mut registry_lamports,
                &mut registry_data,
            );
            let entry_account = account(
                &entry_key,
                &registry_program,
                &mut entry_lamports,
                &mut entry_data,
            );
            authenticate_verifier_selection_v1(
                &pool,
                &policy,
                &[registry_account, entry_account],
                selection,
                slot,
            )
        };

        assert_eq!(
            run(
                registry(pool, POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED),
                entry(pool),
                100,
            ),
            Err(PoolV1ProgramError::VerifierRegistryPaused.into())
        );
        assert_eq!(
            run(registry(pool, 0), entry(pool), 99),
            Err(PoolV1ProgramError::VerifierEntryNotActiveYet.into())
        );
        assert_eq!(
            run(
                registry(pool, 0),
                VerifierRegistryEntryV1 {
                    retirement_slot: 120,
                    ..entry(pool)
                },
                120,
            ),
            Err(PoolV1ProgramError::VerifierEntryRetired.into())
        );
    }

    #[test]
    fn immutable_policy_accepts_matching_zero_authority_registry() {
        let registry_program = Pubkey::new_unique();
        let pool = Pubkey::new_unique();
        let policy = VerifierPolicyV1 {
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
            registry_program: registry_program.to_bytes(),
            registry_authority: [0u8; 32],
            policy_binding: [8u8; 32],
        };
        let selection = selection();
        let registry_key = pool_v1_verifier_registry_address(&registry_program, &pool).0;
        let entry_key = pool_v1_verifier_entry_address(
            &registry_program,
            &pool,
            &selection.profile_binding,
            &selection.release_binding,
        )
        .0;
        let immutable_registry = VerifierRegistryV1 {
            flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
            authority: [0u8; 32],
            ..registry(pool, 0)
        };
        let mut registry_data = encode_verifier_registry_v1(&immutable_registry).unwrap();
        let mut entry_data = encode_verifier_registry_entry_v1(&entry(pool)).unwrap();
        let mut registry_lamports = 1;
        let mut entry_lamports = 1;
        let registry_account = account(
            &registry_key,
            &registry_program,
            &mut registry_lamports,
            &mut registry_data,
        );
        let entry_account = account(
            &entry_key,
            &registry_program,
            &mut entry_lamports,
            &mut entry_data,
        );
        assert!(authenticate_verifier_selection_v1(
            &pool,
            &policy,
            &[registry_account, entry_account],
            selection,
            100,
        )
        .is_ok());
    }

    // ---- Round 2f differential test: the registry authentication (now the frozen checks on the two accounts'
    // values) against the frozen bodies (3d700effcab), verbatim apart from the names. ----

    fn frozen_require_readonly_registry_account(
        account: &AccountInfo,
        registry_program: &Pubkey,
        invalid: PoolV1ProgramError,
    ) -> Result<(), ProgramError> {
        if account.owner != registry_program
            || account.executable
            || account.is_writable
            || account.is_signer
        {
            return Err(invalid.into());
        }
        Ok(())
    }

    fn frozen_authenticate_verifier_selection_v1(
        pool: &Pubkey,
        policy: &VerifierPolicyV1,
        accounts: &[AccountInfo],
        selection: VerifierSelectionV1,
        current_slot: u64,
    ) -> Result<AuthenticatedVerifierSelectionV1, ProgramError> {
        validate_verifier_policy_v1(policy).map_err(|_| PoolV1ProgramError::InvalidVerifierRegistry)?;
        if policy.flags & POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT != 0 {
            return frozen_authenticate_verifier_selection_v2(pool, policy, accounts, selection, current_slot);
        }
        let [registry_account, entry_account] = accounts else {
            return Err(if accounts.len() < 2 {
                ProgramError::NotEnoughAccountKeys
            } else {
                ProgramError::InvalidArgument
            });
        };
        let registry_program = Pubkey::new_from_array(policy.registry_program);

        frozen_require_readonly_registry_account(
            registry_account,
            &registry_program,
            PoolV1ProgramError::InvalidVerifierRegistry,
        )?;
        if registry_account.key != &pool_v1_verifier_registry_address(&registry_program, pool).0 {
            return Err(PoolV1ProgramError::InvalidVerifierRegistryAddress.into());
        }
        let registry = {
            let data = registry_account.try_borrow_data()?;
            decode_verifier_registry_v1(&data)
                .map_err(|_| PoolV1ProgramError::InvalidVerifierRegistry)?
        };
        let policy_requires_immutable =
            policy.flags & POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY != 0;
        if registry.pool != pool.to_bytes()
            || registry.authority != policy.registry_authority
            || registry.policy_binding != policy.policy_binding
            || registry.is_immutable() != policy_requires_immutable
        {
            return Err(PoolV1ProgramError::InvalidVerifierRegistry.into());
        }
        if registry.is_paused() {
            return Err(PoolV1ProgramError::VerifierRegistryPaused.into());
        }

        frozen_require_readonly_registry_account(
            entry_account,
            &registry_program,
            PoolV1ProgramError::InvalidVerifierEntry,
        )?;
        let expected_entry = pool_v1_verifier_entry_address(
            &registry_program,
            pool,
            &selection.profile_binding,
            &selection.release_binding,
        )
        .0;
        if entry_account.key != &expected_entry {
            return Err(PoolV1ProgramError::InvalidVerifierEntryAddress.into());
        }
        let entry = {
            let data = entry_account.try_borrow_data()?;
            decode_verifier_registry_entry_v1(&data)
                .map_err(|_| PoolV1ProgramError::InvalidVerifierEntry)?
        };
        if entry.pool != pool.to_bytes()
            || entry.policy_binding != policy.policy_binding
            || entry.verifier_program != selection.verifier_program
            || entry.profile_binding != selection.profile_binding
            || entry.release_binding != selection.release_binding
            || entry.statement_version != selection.statement_version
        {
            return Err(PoolV1ProgramError::VerifierSelectionMismatch.into());
        }
        if entry.status != VerifierEntryStatusV1::Active {
            return Err(PoolV1ProgramError::VerifierEntryInactive.into());
        }
        if current_slot < entry.activation_slot {
            return Err(PoolV1ProgramError::VerifierEntryNotActiveYet.into());
        }
        if entry.retirement_slot != POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT
            && current_slot >= entry.retirement_slot
        {
            return Err(PoolV1ProgramError::VerifierEntryRetired.into());
        }

        Ok(AuthenticatedVerifierSelectionV1 {
            policy: *policy,
            pool: entry.pool,
            verifier_program: entry.verifier_program,
            profile_binding: entry.profile_binding,
            release_binding: entry.release_binding,
            statement_version: entry.statement_version,
            registry_generation: registry.generation,
            expected_verifier_loader: None,
            authenticated_at_slot: current_slot,
        })
    }

    fn frozen_authenticate_verifier_selection_v2(
        pool: &Pubkey,
        policy: &VerifierPolicyV1,
        accounts: &[AccountInfo],
        selection: VerifierSelectionV1,
        current_slot: u64,
    ) -> Result<AuthenticatedVerifierSelectionV1, ProgramError> {
        let [registry_account, entry_account] = accounts else {
            return Err(if accounts.len() < 2 {
                ProgramError::NotEnoughAccountKeys
            } else {
                ProgramError::InvalidArgument
            });
        };
        let registry_program = Pubkey::new_from_array(policy.registry_program);
        let loader = bpf_loader_upgradeable::id();

        frozen_require_readonly_registry_account(
            registry_account,
            &registry_program,
            PoolV1ProgramError::InvalidVerifierRegistry,
        )?;
        // Stored canonical bumps (G_R1.8 pattern). The registry program writes the
        // canonical registry/programdata bumps at initialization and re-checks
        // them in its decoder; only it can create accounts at its PDAs. One
        // `create_program_address` per address replaces each bump search. A
        // mismatch falls back to the canonical search only to keep the previous
        // error precedence (address error before image error) on rejection paths.
        let registry = {
            let data = registry_account.try_borrow_data()?;
            decode_verifier_registry_v2(&data).ok()
        };
        let registry_address_matches = registry.as_ref().is_some_and(|registry| {
            stored_bump_address_matches(
                &[
                    POOL_V1_VERIFIER_REGISTRY_V2_SEED,
                    pool.as_ref(),
                    &[registry.bump],
                ],
                &registry_program,
                registry_account.key,
            )
        });
        if !registry_address_matches
            && registry_account.key != &pool_v1_verifier_registry_v2_address(&registry_program, pool).0
        {
            return Err(PoolV1ProgramError::InvalidVerifierRegistryAddress.into());
        }
        let registry = registry.ok_or(PoolV1ProgramError::InvalidVerifierRegistry)?;
        let expected_registry_programdata = Pubkey::create_program_address(
            &[registry_program.as_ref(), &[registry.programdata_bump]],
            &loader,
        )
        .map_err(|_| PoolV1ProgramError::InvalidVerifierRegistry)?;
        if !registry_address_matches
            || registry.pool != pool.to_bytes()
            || registry.authority != policy.registry_authority
            || registry.policy_binding != policy.policy_binding
            || !registry.is_immutable()
            || registry.registry_program != policy.registry_program
            || registry.loader_program != loader.to_bytes()
            || registry.programdata_address != expected_registry_programdata.to_bytes()
        {
            return Err(PoolV1ProgramError::InvalidVerifierRegistry.into());
        }
        if registry.is_paused() {
            return Err(PoolV1ProgramError::VerifierRegistryPaused.into());
        }

        frozen_require_readonly_registry_account(
            entry_account,
            &registry_program,
            PoolV1ProgramError::InvalidVerifierEntry,
        )?;
        let entry = {
            let data = entry_account.try_borrow_data()?;
            decode_verifier_registry_entry_v2(&data).ok()
        };
        let entry_address_matches = entry.as_ref().is_some_and(|entry| {
            stored_bump_address_matches(
                &[
                    POOL_V1_VERIFIER_ENTRY_V2_SEED,
                    pool.as_ref(),
                    &selection.profile_binding,
                    &selection.release_binding,
                    &[entry.bump],
                ],
                &registry_program,
                entry_account.key,
            )
        });
        if !entry_address_matches
            && entry_account.key
                != &pool_v1_verifier_entry_v2_address(
                    &registry_program,
                    pool,
                    &selection.profile_binding,
                    &selection.release_binding,
                )
                .0
        {
            return Err(PoolV1ProgramError::InvalidVerifierEntryAddress.into());
        }
        let entry = entry.ok_or(PoolV1ProgramError::InvalidVerifierEntry)?;
        if !entry_address_matches {
            return Err(PoolV1ProgramError::InvalidVerifierEntry.into());
        }
        let selected_program = Pubkey::new_from_array(selection.verifier_program);
        let expected_verifier_programdata = Pubkey::create_program_address(
            &[selected_program.as_ref(), &[entry.programdata_bump]],
            &loader,
        )
        .map_err(|_| PoolV1ProgramError::VerifierSelectionMismatch)?;
        if entry.pool != pool.to_bytes()
            || entry.policy_binding != policy.policy_binding
            || entry.verifier_program != selection.verifier_program
            || entry.profile_binding != selection.profile_binding
            || entry.release_binding != selection.release_binding
            || entry.statement_version != selection.statement_version
            || entry.loader_program != loader.to_bytes()
            || entry.programdata_address != expected_verifier_programdata.to_bytes()
            || entry.expected_upgrade_authority != [0u8; 32]
        {
            return Err(PoolV1ProgramError::VerifierSelectionMismatch.into());
        }
        if entry.status != VerifierEntryStatusV1::Active {
            return Err(PoolV1ProgramError::VerifierEntryInactive.into());
        }
        if current_slot < entry.activation_slot {
            return Err(PoolV1ProgramError::VerifierEntryNotActiveYet.into());
        }
        if entry.retirement_slot != POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT
            && current_slot >= entry.retirement_slot
        {
            return Err(PoolV1ProgramError::VerifierEntryRetired.into());
        }

        Ok(AuthenticatedVerifierSelectionV1 {
            policy: *policy,
            pool: entry.pool,
            verifier_program: entry.verifier_program,
            profile_binding: entry.profile_binding,
            release_binding: entry.release_binding,
            statement_version: entry.statement_version,
            registry_generation: registry.generation,
            expected_verifier_loader: Some(loader.to_bytes()),
            authenticated_at_slot: current_slot,
        })
    }

    #[test]
    fn x2f_authentication_agrees_with_the_frozen_bodies() {
        use crate::processor::x2f_test_support::next;
        use std::{vec, vec::Vec};
        let mut state = 0x2f30_u64;
        let mut seen = std::collections::BTreeMap::new();
        for v2 in [false, true] {
            let registry_program = Pubkey::new_from_array([41u8; 32]);
            let pool = Pubkey::new_from_array([42u8; 32]);
            let base_policy = if v2 { immutable_deployment_policy(registry_program) } else { policy(registry_program) };
            let base_selection = selection();
            let (registry_key, entry_key, registry_bytes, entry_bytes) = if v2 {
                (
                    pool_v1_verifier_registry_v2_address(&registry_program, &pool).0,
                    pool_v1_verifier_entry_v2_address(&registry_program, &pool, &base_selection.profile_binding, &base_selection.release_binding).0,
                    encode_verifier_registry_v2(&registry_v2(registry_program, pool)).unwrap().to_vec(),
                    encode_verifier_registry_entry_v2(&entry_v2(registry_program, pool)).unwrap().to_vec(),
                )
            } else {
                (
                    pool_v1_verifier_registry_address(&registry_program, &pool).0,
                    pool_v1_verifier_entry_address(&registry_program, &pool, &base_selection.profile_binding, &base_selection.release_binding).0,
                    encode_verifier_registry_v1(&registry(pool, 0)).unwrap().to_vec(),
                    encode_verifier_registry_entry_v1(&entry(pool)).unwrap().to_vec(),
                )
            };
            for case in 0..1500u64 {
                let mut policy = base_policy;
                let mut selection = base_selection;
                let mut keys = [registry_key, entry_key, Pubkey::new_from_array([43u8; 32])];
                let mut owners = [registry_program, registry_program, registry_program];
                let mut flags = [(false, false, false); 3];
                let mut data = [registry_bytes.clone(), entry_bytes.clone(), vec![0u8; 4]];
                let mut count = 2usize;
                let mut slot = 1000u64;
                match case % 20 {
                    0 => {}
                    1 => count = (next(&mut state) % 4) as usize,
                    2 => owners[(next(&mut state) % 2) as usize] = Pubkey::new_from_array([44u8; 32]),
                    3 => flags[(next(&mut state) % 2) as usize].0 = true,
                    4 => flags[(next(&mut state) % 2) as usize].1 = true,
                    5 => flags[(next(&mut state) % 2) as usize].2 = true,
                    6 => keys[(next(&mut state) % 2) as usize] = Pubkey::new_from_array([45u8; 32]),
                    7 | 8 | 9 => {
                        let i = (next(&mut state) % 2) as usize;
                        let at = (next(&mut state) % data[i].len() as u64) as usize;
                        data[i][at] ^= 1 + (next(&mut state) % 255) as u8;
                    }
                    10 => {
                        let i = (next(&mut state) % 2) as usize;
                        let n = (next(&mut state) % data[i].len() as u64) as usize;
                        data[i].truncate(n);
                    }
                    11 => policy.flags ^= 1 << (next(&mut state) % 8),
                    12 => policy.registry_authority[0] ^= 1,
                    13 => policy.policy_binding[0] ^= 1,
                    14 => selection.verifier_program[0] ^= 1,
                    15 => selection.profile_binding[0] ^= 1,
                    16 => selection.statement_version ^= 1,
                    17 => slot = next(&mut state) % 200,
                    18 => slot = u64::MAX,
                    _ => policy.registry_program[0] ^= 1,
                }
                let mut lamports = [1u64; 3];
                let mut infos = Vec::new();
                for (((key, owner), (signer, writable, executable)), (lamports, data)) in keys
                    .iter()
                    .zip(owners.iter())
                    .zip(flags.iter())
                    .zip(lamports.iter_mut().zip(data.iter_mut()))
                    .take(count)
                {
                    infos.push(AccountInfo::new(key, *signer, *writable, lamports, data, owner, *executable, Epoch::default()));
                }
                let frozen = frozen_authenticate_verifier_selection_v1(&pool, &policy, &infos, selection, slot);
                assert_eq!(authenticate_verifier_selection_v1(&pool, &policy, &infos, selection, slot), frozen, "v2 {v2} case {case}");
                // the settlement's path: the values read (the data copied) before its first cross-program call
                let absent = crate::processor::absent_account_state_v1();
                let state0 = if count > 0 { crate::processor::account_state_v1(&infos[0]) } else { absent };
                let state1 = if count > 1 { crate::processor::account_state_v1(&infos[1]) } else { absent };
                let data0 = if count > 0 { infos[0].try_borrow_data().unwrap().to_vec() } else { Vec::new() };
                let data1 = if count > 1 { infos[1].try_borrow_data().unwrap().to_vec() } else { Vec::new() };
                assert_eq!(
                    authenticate_verifier_selection_values_v1(&pool, &policy, count, &state0, &data0, &state1, &data1, selection, slot),
                    frozen,
                    "v2 {v2} case {case}"
                );
                *seen.entry(std::format!("{:?}", frozen.map(|_| ()))).or_insert(0usize) += 1;
            }
        }
        assert!(seen.len() >= 8, "{seen:?}");
    }
}
