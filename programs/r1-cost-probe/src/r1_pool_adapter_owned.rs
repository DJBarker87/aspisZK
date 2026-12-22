//! Owned caller boundary. SDK guards exist only in snapshot/write wrappers.
use super::*;
use aspis_statement::pool_v1::{
    POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
    POOL_V1_VERIFIER_REGISTRY_BYTES, POOL_V1_VERIFIER_REGISTRY_V2_BYTES,
    POOL_V1_VERIFIER_ENTRY_BYTES, POOL_V1_VERIFIER_ENTRY_V2_BYTES,
};

struct OwnedAccount {
    key: Pubkey,
    owner: Pubkey,
    is_signer: bool,
    is_writable: bool,
    executable: bool,
    length: Result<usize, ProgramError>,
    bytes: Result<Vec<u8>, ProgramError>,
}
impl OwnedAccount {
    fn key(&self) -> &Pubkey { &self.key }
    fn owner(&self) -> &Pubkey { &self.owner }
    fn data(&self) -> Result<&[u8], ProgramError> {
        match &self.bytes { Ok(bytes) => Ok(bytes), Err(error) => Err(error.clone()) }
    }
    fn data_len(&self) -> Result<usize, ProgramError> {
        match &self.length { Ok(length) => Ok(*length), Err(error) => Err(error.clone()) }
    }
}

// Copy only decoder-admitted lengths; malformed lengths retain their original
// length and a deferred error. No adversarial account length drives allocation.
#[cfg(feature = "one-tx")]
fn snapshot_meta_only(account: &AccountInfo<'_>) -> OwnedAccount {
    let length = match account.try_borrow_data() {
        Ok(data) => Ok(data.len()),
        Err(error) => Err(error),
    };
    OwnedAccount { key: *account.key, owner: *account.owner,
        is_signer: account.is_signer, is_writable: account.is_writable,
        executable: account.executable, length, bytes: Err(ProgramError::InvalidAccountData) }
}

fn snapshot(account: &AccountInfo<'_>, length1: usize, length2: usize) -> OwnedAccount {
    let (length, bytes) = match account.try_borrow_data() {
        Ok(data) => {
            let length = data.len();
            let bytes = if length == length1 || length == length2 {
                Ok(data.to_vec())
            } else { Err(ProgramError::InvalidAccountData) };
            (Ok(length), bytes)
        }
        Err(error) => (Err(error.clone()), Err(error)),
    };
    OwnedAccount { key: *account.key, owner: *account.owner,
        is_signer: account.is_signer, is_writable: account.is_writable,
        executable: account.executable, length, bytes }
}

fn require_readonly_buffer(account: &OwnedAccount) -> ProgramResult {
    readonly_buffer_meta_ok(account.is_signer, account.is_writable, account.executable)
}
fn require_readonly_account(account: &OwnedAccount, owner: &Pubkey) -> ProgramResult {
    readonly_meta_ok(account.owner(), owner, account.is_signer, account.is_writable, account.executable)
}
fn require_verifier_checkpoint(account: &OwnedAccount, program_id: &Pubkey, writable: bool) -> ProgramResult {
    if account.owner() != program_id || account.is_signer || account.executable
        || account.is_writable != writable
        || account.data_len()? != verifier::checkpoint_size(Variant::S2) {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(())
}
fn require_distinct_accounts<const N: usize>(accounts: &[&OwnedAccount; N]) -> ProgramResult {
    let mut index = 0;
    while index < N {
        let mut previous = 0;
        while previous < index {
            if accounts[previous].key() == accounts[index].key() {
                return Err(ProgramError::InvalidArgument);
            }
            previous += 1;
        }
        index += 1;
    }
    Ok(())
}
/// `require_distinct_accounts` for the seven accounts of the ASQ8 instruction, written out: the same 21 key
/// comparisons in the same order, the same error at the first equal pair.
fn require_distinct_seven(a: &[&OwnedAccount; 7]) -> ProgramResult {
    if a[0].key() == a[1].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[0].key() == a[2].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[1].key() == a[2].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[0].key() == a[3].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[1].key() == a[3].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[2].key() == a[3].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[0].key() == a[4].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[1].key() == a[4].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[2].key() == a[4].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[3].key() == a[4].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[0].key() == a[5].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[1].key() == a[5].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[2].key() == a[5].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[3].key() == a[5].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[4].key() == a[5].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[0].key() == a[6].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[1].key() == a[6].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[2].key() == a[6].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[3].key() == a[6].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[4].key() == a[6].key() {
        return Err(ProgramError::InvalidArgument);
    }
    if a[5].key() == a[6].key() {
        return Err(ProgramError::InvalidArgument);
    }
    Ok(())
}
fn require_zero(mut remaining: &[u8]) -> ProgramResult {
    while !remaining.is_empty() {
        if remaining[0] != 0 { return Err(ProgramError::AccountAlreadyInitialized); }
        remaining = &remaining[1..];
    }
    Ok(())
}
#[inline(never)]
fn authenticate_invariant_release_registry(
    verifier_program: &Pubkey,
    pool_program: &Pubkey,
    master_account: &OwnedAccount,
    master: &PoolV1PairForestMasterV1,
    registry_account: &OwnedAccount,
    entry_account: &OwnedAccount,
    current_slot: u64,
) -> ProgramResult {
    // Versioned, owner-authenticated registry images carry the canonical bumps
    // saved by their initializers. Address checks below perform one derivation;
    // they neither search for a bump nor establish canonicality independently.
    if pool_program.to_bytes() != pool_program_id()
        || master.verifier_policy.flags & POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY == 0
        || master.verifier_policy.registry_program != registry_program_id()
        || master.verifier_policy.registry_authority != [0u8; 32]
        || master.verifier_policy.policy_binding != AUDIT_POLICY_BINDING
    {
        return Err(ProgramError::InvalidAccountData);
    }
    validate_verifier_policy_v1(&master.verifier_policy)
        .map_err(|_| ProgramError::InvalidAccountData)?;
    let registry_program = Pubkey::new_from_array(registry_program_id());
    require_readonly_account(registry_account, &registry_program)?;
    let immutable_deployment =
        master.verifier_policy.flags & POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT != 0; if immutable_deployment { return authenticate_release_registry_v2(verifier_program, master_account, master, registry_account, entry_account, current_slot, registry_program); } authenticate_release_registry_v1(verifier_program, master_account, master, registry_account, entry_account, current_slot, registry_program) }
#[inline(always)] fn authenticate_release_registry_v2(verifier_program: &Pubkey, master_account: &OwnedAccount, master: &PoolV1PairForestMasterV1, registry_account: &OwnedAccount, entry_account: &OwnedAccount, current_slot: u64, registry_program: Pubkey) -> ProgramResult { // X1b item L: the immutable-deployment (v2) branch of `authenticate_invariant_release_registry`, unchanged.
        let loader = bpf_loader_upgradeable::id();
        let registry = decode_verifier_registry_v2(registry_account.data()?)
            .map_err(|_| ProgramError::InvalidAccountData)?;
        let expected_registry = Pubkey::create_program_address(
            &[
                VERIFIER_REGISTRY_V2_SEED,
                master_account.key().as_ref(),
                &[registry.bump],
            ],
            &registry_program,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if registry_account.key() != &expected_registry {
            return Err(ProgramError::InvalidAccountData);
        }
        let registry_programdata = Pubkey::create_program_address(
            &[registry_program.as_ref(), &[registry.programdata_bump]],
            &loader,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if registry.pool != master_account.key().to_bytes()
            || registry.authority != master.verifier_policy.registry_authority
            || registry.policy_binding != master.verifier_policy.policy_binding
            || registry.registry_program != registry_program.to_bytes()
            || registry.loader_program != loader.to_bytes()
            || registry.programdata_address != registry_programdata.to_bytes()
            || !registry.is_immutable()
            || registry.is_paused()
        {
            return Err(ProgramError::InvalidAccountData);
        }
        require_readonly_account(entry_account, &registry_program)?;
        let entry = decode_verifier_registry_entry_v2(entry_account.data()?)
            .map_err(|_| ProgramError::InvalidAccountData)?;
        let expected_entry = Pubkey::create_program_address(
            &[
                VERIFIER_ENTRY_V2_SEED,
                master_account.key().as_ref(),
                &PROFILE_BINDING,
                &RELEASE_BINDING,
                &[entry.bump],
            ],
            &registry_program,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if entry_account.key() != &expected_entry {
            return Err(ProgramError::InvalidAccountData);
        }
        let verifier_programdata = Pubkey::create_program_address(
            &[verifier_program.as_ref(), &[entry.programdata_bump]],
            &loader,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if entry.pool != master_account.key().to_bytes()
            || entry.policy_binding != AUDIT_POLICY_BINDING
            || entry.verifier_program != verifier_program.to_bytes()
            || entry.profile_binding != PROFILE_BINDING
            || entry.release_binding != RELEASE_BINDING
            || entry.statement_version != POOL_V1_PAIR_FOREST_TERMINAL_VERSION
            || entry.loader_program != loader.to_bytes()
            || entry.programdata_address != verifier_programdata.to_bytes()
            || entry.expected_upgrade_authority != [0u8; 32]
            || !entry.is_active_at(current_slot)
        {
            return Err(ProgramError::InvalidAccountData);
        }
        return Ok(());
}
#[inline(always)] fn authenticate_release_registry_v1(verifier_program: &Pubkey, master_account: &OwnedAccount, master: &PoolV1PairForestMasterV1, registry_account: &OwnedAccount, entry_account: &OwnedAccount, current_slot: u64, registry_program: Pubkey) -> ProgramResult { // X1b item L: the v1 tail of `authenticate_invariant_release_registry`, unchanged.
    let registry = decode_verifier_registry_v1(registry_account.data()?)
        .map_err(|_| ProgramError::InvalidAccountData)?;
    let expected_registry = Pubkey::create_program_address(
        &[
            VERIFIER_REGISTRY_SEED,
            master_account.key().as_ref(),
            &[registry.bump],
        ],
        &registry_program,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    if registry_account.key() != &expected_registry {
        return Err(ProgramError::InvalidAccountData);
    }
    if registry.pool != master_account.key().to_bytes()
        || registry.authority != master.verifier_policy.registry_authority
        || registry.policy_binding != master.verifier_policy.policy_binding
        || !registry.is_immutable()
        || registry.is_paused()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    require_readonly_account(entry_account, &registry_program)?;
    let entry = decode_verifier_registry_entry_v1(entry_account.data()?)
        .map_err(|_| ProgramError::InvalidAccountData)?;
    let expected_entry = Pubkey::create_program_address(
        &[
            VERIFIER_ENTRY_SEED,
            master_account.key().as_ref(),
            &PROFILE_BINDING,
            &RELEASE_BINDING,
            &[entry.bump],
        ],
        &registry_program,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    if entry_account.key() != &expected_entry {
        return Err(ProgramError::InvalidAccountData);
    }
    if entry.pool != master_account.key().to_bytes()
        || entry.policy_binding != AUDIT_POLICY_BINDING
        || entry.verifier_program != verifier_program.to_bytes()
        || entry.profile_binding != PROFILE_BINDING
        || entry.release_binding != RELEASE_BINDING
        || entry.statement_version != POOL_V1_PAIR_FOREST_TERMINAL_VERSION
        || !entry.is_active_at(current_slot)
    {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(())
}

#[inline(never)]
fn authenticate_asq8_accounts(
    verifier_program: &Pubkey,
    accounts: &[OwnedAccount],
    pool_program: &Pubkey,
    output_lane: u8,
    current_slot: u64,
) -> Result<AuthenticatedAsq8Accounts, ProgramError> {
    if accounts.len() != 7 {
        return Err(if accounts.len() < 7 {
            ProgramError::NotEnoughAccountKeys
        } else {
            ProgramError::InvalidArgument
        });
    }
    let proof_account = &accounts[0];
    let master_account = &accounts[1];
    let checkpoint_account = &accounts[2];
    let lane_account = &accounts[3];
    let registry_account = &accounts[4];
    let entry_account = &accounts[5];
    let verifier_checkpoint = &accounts[6];
    require_readonly_buffer(proof_account)?;
    require_verifier_checkpoint(verifier_checkpoint, verifier_program, false)?;
    require_readonly_account(master_account, pool_program)?;
    require_readonly_account(checkpoint_account, pool_program)?;
    require_readonly_account(lane_account, pool_program)?;
    require_distinct_seven(&[
        proof_account,
        master_account,
        checkpoint_account,
        lane_account,
        registry_account,
        entry_account,
        verifier_checkpoint,
    ])?;

    let master = decode_master_box(master_account.data()?)?;
    if master.identity.pool != master_account.key().to_bytes()
        || master.initialized_lane_mask != POOL_V1_PAIR_FOREST_ALL_LANES_MASK
        || Pubkey::create_program_address(
            &[
                PAIR_FOREST_MASTER_SEED,
                Pubkey::new_from_array(master.identity.asset_mint).as_ref(),
                &[master.bump],
            ],
            pool_program,
        )
        .map_err(|_| ProgramError::InvalidAccountData)? != *master_account.key()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    authenticate_invariant_release_registry(
        verifier_program,
        pool_program,
        master_account,
        &master,
        registry_account,
        entry_account,
        current_slot,
    )?;

    let checkpoint = decode_checkpoint_box(checkpoint_account.data()?)?;
    if checkpoint.master != master_account.key().to_bytes()
        || checkpoint.deployment_domain != master.identity.deployment_domain
        || Pubkey::create_program_address(
            &[
                PAIR_FOREST_CHECKPOINT_SEED,
                master_account.key().as_ref(),
                &checkpoint.checkpoint_sequence.to_le_bytes(),
                &[checkpoint.bump],
            ],
            pool_program,
        )
        .map_err(|_| ProgramError::InvalidAccountData)? != *checkpoint_account.key()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let selected_lane = decode_lane_from_pool_release(lane_account.data()?)?;
    if selected_lane.master != master_account.key().to_bytes()
        || selected_lane.lane_id != output_lane
        || Pubkey::create_program_address(
            &[
                PAIR_FOREST_LANE_SEED,
                master_account.key().as_ref(),
                &[output_lane],
                &[selected_lane.bump],
            ],
            pool_program,
        )
        .map_err(|_| ProgramError::InvalidAccountData)? != *lane_account.key()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let live_snapshot = Box::new(PoolV1PairLiveSnapshotV1 {
        pool: master_account.key().to_bytes(),
        deployment_domain: master.identity.deployment_domain,
        sequence: selected_lane.tree.next_leaf_index,
        next_pair_index: selected_lane.tree.next_leaf_index,
        current_root: selected_lane.tree.root,
        frontier: selected_lane.tree.frontier,
    });
    Ok(AuthenticatedAsq8Accounts {
        master_account: master_account.key().to_bytes(),
        checkpoint_account: checkpoint_account.key().to_bytes(),
        selected_lane_account: lane_account.key().to_bytes(),
        master,
        checkpoint,
        selected_lane,
        live_snapshot,
    })
}

#[inline(never)]
fn validate_asq8(
    verifier_program: &Pubkey,
    accounts: &[OwnedAccount],
    instruction_data: &[u8],
    current_slot: Result<u64, ProgramError>,
) -> Result<ValidatedAsqa, ProgramError> {
    if instruction_data.len() != POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES {
        return Err(ProgramError::InvalidInstructionData);
    }
    let request = decode_pool_v1_pair_forest_terminal_request_v1(instruction_data)
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    if request.verifier_profile != PROFILE_BINDING
        || request.verifier_release != RELEASE_BINDING
        || request.pool_program != pool_program_id()
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let pool_program = Pubkey::new_from_array(request.pool_program);
    let output_lane = pool_v1_pair_forest_output_lane_v1(request.public.nullifier())
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let authenticated = authenticate_asq8_accounts(
        verifier_program,
        accounts,
        &pool_program,
        output_lane,
        current_slot?,
    )?; let proof_account = if accounts.len() == 0 {
        return Err(ProgramError::NotEnoughAccountKeys);
    } else {
        &accounts[0]
    };
    let scanned = scan_proof_buffer(proof_account.data()?)?;
    let statement =
        reconstruct_asq8_statement(&request, &authenticated, &scanned.candidate_afterstate)?;
    Ok(ValidatedAsqa {
        statement,
        proof_length: scanned.proof_length,
    })
}

#[inline(never)]
fn stage1_owned(program_id: &Pubkey, accounts: &[OwnedAccount], data: &[u8]) -> Result<Vec<u8>, ProgramError> {
    if !(data == &[3, 10] || data == &[3, 11]) || accounts.len() != 3 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let proof_account = &accounts[0];
    let public_account = &accounts[1];
    let checkpoint_account = &accounts[2];
    require_distinct_accounts(&[proof_account, public_account, checkpoint_account])?;
    require_readonly_buffer(proof_account)?;
    require_readonly_buffer(public_account)?;
    require_verifier_checkpoint(checkpoint_account, program_id, true)?;
    let checkpoint_data = checkpoint_account.data()?;
    require_zero(checkpoint_data)?;
    let public_data = public_account.data()?;
    let statement = decode_public_statement_box(&public_data)?;
    validate_pool_v1_pair_forest_terminal_statement_v1(&statement)
        .map_err(|_| ProgramError::InvalidAccountData)?;
    let candidate = encode_pool_v1_pair_verified_afterstate_v1(
        &statement.common().lane_transition.candidate_afterstate,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;

    let proof_data = proof_account.data()?;
    let proof_length = verifier::PROOF_BYTES;
    let proof_start = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;
    let proof_end = proof_start.checked_add(proof_length)
        .ok_or(ProgramError::InvalidAccountData)?;
    if proof_data.len() != proof_end
        || proof_data[..proof_start] != candidate
        || proof_data[proof_start + 8] != Variant::S2.tag()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let checkpoint = super::super::first_decoded(statement.semantic_public(), &public_data, &proof_data[proof_start..proof_end], data[1] as usize)?;
    if checkpoint.len() != checkpoint_data.len() {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(checkpoint)
}

/// `data` does not begin with the four request magic bytes (`data.get(..4) != Some(&MAGIC[..])`,
/// written as a match so that no `Option` comparison is needed): too short counts as different.
#[inline(always)]
fn terminal_request_magic_differs(data: &[u8]) -> bool {
    match data.get(..4) {
        Some(prefix) => prefix != &POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC[..],
        None => true,
    }
}

#[cfg(not(feature = "one-tx"))]
#[inline(never)]
fn stage2_owned(program_id: &Pubkey, accounts: &[OwnedAccount], data: &[u8], current_slot: Result<u64, ProgramError>) -> ProgramResult {
    if accounts.len() != 7 || terminal_request_magic_differs(data)
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let validated = validate_asq8(program_id, accounts, data, current_slot)?;
    let proof_data = accounts[0].data()?;
    let checkpoint_data = accounts[6].data()?;
    let proof_start = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;
    let proof_end = proof_start.checked_add(validated.proof_length)
        .ok_or(ProgramError::InvalidAccountData)?;
    if proof_data.len() != proof_end {
        return Err(ProgramError::InvalidAccountData);
    }
    let public_bytes = encode_pool_v1_pair_forest_terminal_statement_v1(&validated.statement)
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    if public_bytes.len() != POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES {
        return Err(ProgramError::InvalidInstructionData);
    }
    verifier::tx2_authenticated(
        &public_bytes,
        &proof_data[proof_start..proof_end],
        &checkpoint_data,
        super::super::SolanaDigest,
        super::super::observer(),
    )
    .map_err(super::super::error)?;
    emit_result(&validated.statement)
}
/// Aspis new gate (replaces the pinned `stage2_owned` when `one-tx` is on); equality with the pinned function is owed.
#[cfg(feature = "one-tx")]
#[inline(never)]
fn stage2_owned_borrowed(program_id: &Pubkey, accounts: &[OwnedAccount], proof_data: &[u8], data: &[u8], current_slot: Result<u64, ProgramError>) -> Result<[u8; POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES], ProgramError> {
    if accounts.len() != 7 || terminal_request_magic_differs(data) {
        return Err(ProgramError::InvalidInstructionData);
    }
    if data.len() != POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES {
        return Err(ProgramError::InvalidInstructionData);
    }
    let request = decode_pool_v1_pair_forest_terminal_request_v1(data)
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    if request.verifier_profile != PROFILE_BINDING
        || request.verifier_release != RELEASE_BINDING
        || request.pool_program != pool_program_id()
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let pool_program = Pubkey::new_from_array(request.pool_program);
    let output_lane = pool_v1_pair_forest_output_lane_v1(request.public.nullifier())
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let authenticated = authenticate_asq8_accounts(
        program_id,
        accounts,
        &pool_program,
        output_lane,
        current_slot?,
    )?;
    let scanned = scan_proof_buffer(proof_data)?;
    // reconstruct_asq8_statement already runs validate_pool_v1_pair_forest_terminal_statement_v1.
    let statement =
        reconstruct_asq8_statement(&request, &authenticated, &scanned.candidate_afterstate)?;
    let proof_start = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;
    let proof_end = match proof_start.checked_add(scanned.proof_length)
        { Some(v) => v, None => return Err(ProgramError::InvalidAccountData) };
    if proof_data.len() != proof_end
        || scanned.proof_length != aspis_r1_cost_probe::f5_one_tx::format::PROOF_BYTES
    {
        return Err(ProgramError::InvalidAccountData);
    }
    #[cfg(feature = "cu-profiling")]
    aspis_r1_cost_probe::f5_one_tx::verify(
        statement.semantic_public(),
        &proof_data[proof_start..proof_end],
        super::super::SolanaDigest,
        super::super::observer(),
    )
    .map_err(super::super::error)?;
    #[cfg(not(feature = "cu-profiling"))]
    aspis_r1_cost_probe::f5_one_tx::verify_unobserved(
        statement.semantic_public(),
        &proof_data[proof_start..proof_end],
        super::super::SolanaDigest,
    )
    .map_err(super::super::error)?;
    emit_result(&statement)
}

#[cfg(not(feature = "one-tx"))]
pub(super) fn stage1(program_id: &Pubkey, accounts: &[AccountInfo<'_>], data: &[u8]) -> ProgramResult {
    if !(data == &[3, 10] || data == &[3, 11]) || accounts.len() != 3 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let owned = [
        snapshot(&accounts[0], POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + verifier::PROOF_BYTES, POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + verifier::PROOF_BYTES),
        snapshot(&accounts[1], POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES, POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES),
        snapshot(&accounts[2], CHECKPOINT_TAIL_BYTES, CHECKPOINT_TAIL_BYTES),
    ];
    let checkpoint = stage1_owned(program_id, &owned, data)?;
    accounts[2].try_borrow_mut_data()?.copy_from_slice(&checkpoint);
    #[cfg(feature="cu-profiling")]
    { msg!("r1:pool-adapter-stage1-checkpoint-written"); solana_program::log::sol_log_compute_units(); }
    Ok(())
}
/// Aspis new gate (replaces the pinned `stage1` when `one-tx` is on); equality with the pinned function is owed.
#[cfg(feature = "one-tx")]
pub(super) fn stage1(program_id: &Pubkey, accounts: &[AccountInfo<'_>], data: &[u8]) -> ProgramResult {
    // With `one-tx` (on in the deployed `aspis` build): the
    // one-transaction verifier has no stage 1. Rejecting here leaves the stage 1
    // pipeline unreachable, so it is not linked into the program.
    {
        let _ = (program_id, accounts, data);
        return Err(ProgramError::InvalidInstructionData);
    }
}

#[cfg(not(feature = "one-tx"))]
pub(super) fn stage2(program_id: &Pubkey, accounts: &[AccountInfo<'_>], data: &[u8]) -> ProgramResult {
    if accounts.len() != 7 || terminal_request_magic_differs(data) {
        return Err(ProgramError::InvalidInstructionData);
    }
    program::set_return_data(&[]);
    #[cfg(feature="cu-profiling")]
    { msg!("r1:pool-adapter-stage2-begin"); solana_program::log::sol_log_compute_units(); }
    let owned = [
        snapshot(&accounts[0], POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + verifier::PROOF_BYTES, POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + verifier::PROOF_BYTES),
        snapshot(&accounts[1], POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES),
        snapshot(&accounts[2], POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES),
        snapshot(&accounts[3], POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES),
        snapshot(&accounts[4], POOL_V1_VERIFIER_REGISTRY_BYTES, POOL_V1_VERIFIER_REGISTRY_V2_BYTES),
        snapshot(&accounts[5], POOL_V1_VERIFIER_ENTRY_BYTES, POOL_V1_VERIFIER_ENTRY_V2_BYTES),
        snapshot(&accounts[6], CHECKPOINT_TAIL_BYTES, CHECKPOINT_TAIL_BYTES),
    ];
    let current_slot = match Clock::get() { Ok(clock) => Ok(clock.slot), Err(error) => Err(error) };
    stage2_owned(program_id, &owned, data, current_slot)
}
/// Aspis new gate (replaces the pinned `stage2` when `one-tx` is on); equality with the pinned function is owed.
#[cfg(feature = "one-tx")]
pub(super) fn stage2(program_id: &Pubkey, accounts: &[AccountInfo<'_>], data: &[u8]) -> Result<[u8; POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES], ProgramError> {
    if accounts.len() != 7 || terminal_request_magic_differs(data) {
        return Err(ProgramError::InvalidInstructionData);
    }
    #[cfg(feature="cu-profiling")]
    { msg!("r1:pool-adapter-stage2-begin"); solana_program::log::sol_log_compute_units(); }
    // Aspis: the one-transaction entry takes an Aspis-format proof buffer.
    let proof_buffer_bytes = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + aspis_r1_cost_probe::f5_one_tx::format::PROOF_BYTES;
    let proof_borrow = match accounts[0].try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };
    if proof_borrow.len() != proof_buffer_bytes {
        return Err(ProgramError::InvalidAccountData);
    }
    let owned = [
        OwnedAccount {
            key: *accounts[0].key, owner: *accounts[0].owner,
            is_signer: accounts[0].is_signer, is_writable: accounts[0].is_writable,
            executable: accounts[0].executable, length: Ok(proof_borrow.len()),
            bytes: Err(ProgramError::InvalidAccountData),
        },
        snapshot(&accounts[1], POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES),
        snapshot(&accounts[2], POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES),
        snapshot(&accounts[3], POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES),
        snapshot(&accounts[4], POOL_V1_VERIFIER_REGISTRY_BYTES, POOL_V1_VERIFIER_REGISTRY_V2_BYTES),
        snapshot(&accounts[5], POOL_V1_VERIFIER_ENTRY_BYTES, POOL_V1_VERIFIER_ENTRY_V2_BYTES),
        snapshot_meta_only(&accounts[6]),
    ];
    let current_slot = read_slot();
    stage2_owned_borrowed(program_id, &owned, &proof_borrow, data, current_slot)
}

// ---------------------------------------------------------------------------
// Differential tests, lane vt-p2 (round 2b, owned adapter). Test code only.
// The `frozen_*` functions below are the pre-round text at 2c4e41d232e of this
// file, copied verbatim apart from the renames recorded in the lane record.
// ---------------------------------------------------------------------------
#[cfg(test)]
mod differential_p2 {
    use super::*;
#[inline(never)]
fn emit_result(statement: &PoolV1PairForestTerminalStatementV1) -> ProgramResult {
    let result = PoolV1PairForestTerminalResultV1 {
        transition_kind: statement.transition_kind(),
        master_account: statement.common().master_account,
        selected_lane_account: statement.common().selected_lane_account,
        output_lane: statement.common().output_lane,
        nullifier: *statement.nullifier(),
        verified_afterstate: statement.common().lane_transition.candidate_afterstate,
    };
    validate_pool_v1_pair_forest_terminal_result_against_statement_v1(statement, &result)
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let encoded = encode_pool_v1_pair_forest_terminal_result_v1(&result)
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    if encoded.len() != POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES
        || encoded[..4] != POOL_V1_PAIR_FOREST_TERMINAL_RESULT_MAGIC
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    program::set_return_data(&encoded);
    Ok(())
}

    use aspis_statement::pool_v1::*;
    use std::collections::BTreeMap;
    use std::panic::{catch_unwind, AssertUnwindSafe};
    use std::str::FromStr;

#[inline(never)]
fn frozen_authenticate_invariant_release_registry(
    verifier_program: &Pubkey,
    pool_program: &Pubkey,
    master_account: &OwnedAccount,
    master: &PoolV1PairForestMasterV1,
    registry_account: &OwnedAccount,
    entry_account: &OwnedAccount,
    current_slot: u64,
) -> ProgramResult {
    // Versioned, owner-authenticated registry images carry the canonical bumps
    // saved by their initializers. Address checks below perform one derivation;
    // they neither search for a bump nor establish canonicality independently.
    if pool_program.to_bytes() != pool_program_id()
        || master.verifier_policy.flags & POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY == 0
        || master.verifier_policy.registry_program != registry_program_id()
        || master.verifier_policy.registry_authority != [0u8; 32]
        || master.verifier_policy.policy_binding != AUDIT_POLICY_BINDING
    {
        return Err(ProgramError::InvalidAccountData);
    }
    validate_verifier_policy_v1(&master.verifier_policy)
        .map_err(|_| ProgramError::InvalidAccountData)?;
    let registry_program = Pubkey::new_from_array(registry_program_id());
    require_readonly_account(registry_account, &registry_program)?;
    let immutable_deployment =
        master.verifier_policy.flags & POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT != 0;
    if immutable_deployment {
        let loader = bpf_loader_upgradeable::id();
        let registry = decode_verifier_registry_v2(registry_account.data()?)
            .map_err(|_| ProgramError::InvalidAccountData)?;
        let expected_registry = Pubkey::create_program_address(
            &[
                VERIFIER_REGISTRY_V2_SEED,
                master_account.key().as_ref(),
                &[registry.bump],
            ],
            &registry_program,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if registry_account.key() != &expected_registry {
            return Err(ProgramError::InvalidAccountData);
        }
        let registry_programdata = Pubkey::create_program_address(
            &[registry_program.as_ref(), &[registry.programdata_bump]],
            &loader,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if registry.pool != master_account.key().to_bytes()
            || registry.authority != master.verifier_policy.registry_authority
            || registry.policy_binding != master.verifier_policy.policy_binding
            || registry.registry_program != registry_program.to_bytes()
            || registry.loader_program != loader.to_bytes()
            || registry.programdata_address != registry_programdata.to_bytes()
            || !registry.is_immutable()
            || registry.is_paused()
        {
            return Err(ProgramError::InvalidAccountData);
        }
        require_readonly_account(entry_account, &registry_program)?;
        let entry = decode_verifier_registry_entry_v2(entry_account.data()?)
            .map_err(|_| ProgramError::InvalidAccountData)?;
        let expected_entry = Pubkey::create_program_address(
            &[
                VERIFIER_ENTRY_V2_SEED,
                master_account.key().as_ref(),
                &PROFILE_BINDING,
                &RELEASE_BINDING,
                &[entry.bump],
            ],
            &registry_program,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if entry_account.key() != &expected_entry {
            return Err(ProgramError::InvalidAccountData);
        }
        let verifier_programdata = Pubkey::create_program_address(
            &[verifier_program.as_ref(), &[entry.programdata_bump]],
            &loader,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if entry.pool != master_account.key().to_bytes()
            || entry.policy_binding != AUDIT_POLICY_BINDING
            || entry.verifier_program != verifier_program.to_bytes()
            || entry.profile_binding != PROFILE_BINDING
            || entry.release_binding != RELEASE_BINDING
            || entry.statement_version != POOL_V1_PAIR_FOREST_TERMINAL_VERSION
            || entry.loader_program != loader.to_bytes()
            || entry.programdata_address != verifier_programdata.to_bytes()
            || entry.expected_upgrade_authority != [0u8; 32]
            || !entry.is_active_at(current_slot)
        {
            return Err(ProgramError::InvalidAccountData);
        }
        return Ok(());
    }

    let registry = decode_verifier_registry_v1(registry_account.data()?)
        .map_err(|_| ProgramError::InvalidAccountData)?;
    let expected_registry = Pubkey::create_program_address(
        &[
            VERIFIER_REGISTRY_SEED,
            master_account.key().as_ref(),
            &[registry.bump],
        ],
        &registry_program,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    if registry_account.key() != &expected_registry {
        return Err(ProgramError::InvalidAccountData);
    }
    if registry.pool != master_account.key().to_bytes()
        || registry.authority != master.verifier_policy.registry_authority
        || registry.policy_binding != master.verifier_policy.policy_binding
        || !registry.is_immutable()
        || registry.is_paused()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    require_readonly_account(entry_account, &registry_program)?;
    let entry = decode_verifier_registry_entry_v1(entry_account.data()?)
        .map_err(|_| ProgramError::InvalidAccountData)?;
    let expected_entry = Pubkey::create_program_address(
        &[
            VERIFIER_ENTRY_SEED,
            master_account.key().as_ref(),
            &PROFILE_BINDING,
            &RELEASE_BINDING,
            &[entry.bump],
        ],
        &registry_program,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    if entry_account.key() != &expected_entry {
        return Err(ProgramError::InvalidAccountData);
    }
    if entry.pool != master_account.key().to_bytes()
        || entry.policy_binding != AUDIT_POLICY_BINDING
        || entry.verifier_program != verifier_program.to_bytes()
        || entry.profile_binding != PROFILE_BINDING
        || entry.release_binding != RELEASE_BINDING
        || entry.statement_version != POOL_V1_PAIR_FOREST_TERMINAL_VERSION
        || !entry.is_active_at(current_slot)
    {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(())
}

#[inline(never)]
fn frozen_validate_asq8(
    verifier_program: &Pubkey,
    accounts: &[OwnedAccount],
    instruction_data: &[u8],
    current_slot: Result<u64, ProgramError>,
) -> Result<ValidatedAsqa, ProgramError> {
    if instruction_data.len() != POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES {
        return Err(ProgramError::InvalidInstructionData);
    }
    let request = decode_pool_v1_pair_forest_terminal_request_v1(instruction_data)
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    if request.verifier_profile != PROFILE_BINDING
        || request.verifier_release != RELEASE_BINDING
        || request.pool_program != pool_program_id()
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let pool_program = Pubkey::new_from_array(request.pool_program);
    let output_lane = pool_v1_pair_forest_output_lane_v1(request.public.nullifier())
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let authenticated = authenticate_asq8_accounts(
        verifier_program,
        accounts,
        &pool_program,
        output_lane,
        current_slot?,
    )?;
    let proof_account = if accounts.len() == 0 {
        return Err(ProgramError::NotEnoughAccountKeys);
    } else {
        &accounts[0]
    };
    let scanned = scan_proof_buffer(proof_account.data()?)?;
    let statement =
        reconstruct_asq8_statement(&request, &authenticated, &scanned.candidate_afterstate)?;
    Ok(ValidatedAsqa {
        statement,
        proof_length: scanned.proof_length,
    })
}

/// Aspis new gate (replaces the pinned `stage2_owned` when `one-tx` is on); equality with the pinned function is owed.
#[cfg(feature = "one-tx")]
#[inline(never)]
fn frozen_stage2_owned_one_tx(program_id: &Pubkey, accounts: &[OwnedAccount], data: &[u8], current_slot: Result<u64, ProgramError>) -> ProgramResult {
    if accounts.len() != 7 || terminal_request_magic_differs(data)
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let validated = frozen_validate_asq8(program_id, accounts, data, current_slot)?;
    let proof_data = accounts[0].data()?;
    let checkpoint_data = accounts[6].data()?;
    let proof_start = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;
    let proof_end = proof_start.checked_add(validated.proof_length)
        .ok_or(ProgramError::InvalidAccountData)?;
    if proof_data.len() != proof_end {
        return Err(ProgramError::InvalidAccountData);
    }
    // Aspis (build setting `one-tx`): one transaction. No checkpoint is
    // resumed and the seventh account is not read. The statement reconstructed
    // from the request and the authenticated accounts is validated here
    // (stage 1 does this on the two-transaction path), and the whole
    // Aspis-format proof, which carries the final-sumcheck certificate, is verified
    // in this invocation. The candidate prefix is the one the statement was
    // reconstructed from, so no separate prefix comparison is needed.
    {
        let _ = &checkpoint_data;
        validate_pool_v1_pair_forest_terminal_statement_v1(&validated.statement)
            .map_err(|_| ProgramError::InvalidAccountData)?;
        if validated.proof_length != verifier::candidate::one_tx::format::PROOF_BYTES {
            return Err(ProgramError::InvalidAccountData);
        }
        #[cfg(feature = "cu-profiling")]
        verifier::candidate::one_tx::verify(
            validated.statement.semantic_public(),
            &proof_data[proof_start..proof_end],
            super::super::super::SolanaDigest,
            super::super::super::observer(),
        )
        .map_err(super::super::super::error)?;
        #[cfg(not(feature = "cu-profiling"))]
        verifier::candidate::one_tx::verify_unobserved(
            validated.statement.semantic_public(),
            &proof_data[proof_start..proof_end],
            super::super::super::SolanaDigest,
        )
        .map_err(super::super::super::error)?;
        return emit_result(&validated.statement);
    }
}

    // ---------------------------------------------------------------- helpers
    #[derive(Debug, PartialEq)]
    enum Out<T> {
        Val(T),
        Panic,
    }
    fn guard<T>(f: impl FnOnce() -> T) -> Out<T> {
        match catch_unwind(AssertUnwindSafe(f)) {
            Ok(v) => Out::Val(v),
            Err(_) => Out::Panic,
        }
    }
    fn cl(a: &OwnedAccount) -> OwnedAccount {
        OwnedAccount {
            key: a.key,
            owner: a.owner,
            is_signer: a.is_signer,
            is_writable: a.is_writable,
            executable: a.executable,
            length: a.length.clone(),
            bytes: a.bytes.clone(),
        }
    }
    fn acct(key: Pubkey, owner: Pubkey, writable: bool, bytes: Vec<u8>) -> OwnedAccount {
        OwnedAccount {
            key,
            owner,
            is_signer: false,
            is_writable: writable,
            executable: false,
            length: Ok(bytes.len()),
            bytes: Ok(bytes),
        }
    }
    fn set_bytes(a: &mut OwnedAccount, b: Vec<u8>) {
        a.length = Ok(b.len());
        a.bytes = Ok(b);
    }
    fn edit(a: &mut OwnedAccount, f: impl FnOnce(&mut Vec<u8>)) {
        if let Ok(b) = a.bytes.clone() {
            let mut b = b;
            f(&mut b);
            set_bytes(a, b);
        }
    }
    fn flip(a: &mut OwnedAccount, byte: usize, bit: u8) {
        if let Ok(b) = &mut a.bytes {
            if byte < b.len() {
                b[byte] ^= 1 << bit;
            }
        }
    }
    fn other_key(k: &Pubkey) -> Pubkey {
        let mut b = k.to_bytes();
        b[0] ^= 0x80;
        Pubkey::new_from_array(b)
    }
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn below(&mut self, n: usize) -> usize {
            (self.next() % n as u64) as usize
        }
    }
    #[derive(Default)]
    struct Stats {
        cases: usize,
        counts: BTreeMap<String, usize>,
    }
    impl Stats {
        fn rec<T: std::fmt::Debug + PartialEq>(&mut self, label: &str, f: &Out<T>, c: &Out<T>) {
            assert_eq!(f, c, "frozen/current differ: {label}");
            self.cases += 1;
            let mut k = format!("{c:?}");
            if k.len() > 40 { k.truncate(40); k.push_str("..."); }
            *self.counts.entry(k).or_default() += 1;
        }
        fn show(&self, name: &str) {
            println!("[vt-p2] {name}: cases={}", self.cases);
            for (k, v) in &self.counts {
                println!("[vt-p2]   {v:>8}  {k}");
            }
        }
    }
    const NO_RET: u64 = POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT;
    fn c(n: u32) -> ProgramError {
        ProgramError::Custom(n)
    }

    // ------------------------------------------- authenticate_invariant_release_registry
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Mode {
        V1,
        V2,
    }
    struct RegW {
        verifier_program: Pubkey,
        pool_program: Pubkey,
        master_account: OwnedAccount,
        master: PoolV1PairForestMasterV1,
        registry: OwnedAccount,
        entry: OwnedAccount,
        slot: u64,
    }
    impl RegW {
        fn dup(&self) -> RegW {
            RegW {
                verifier_program: self.verifier_program,
                pool_program: self.pool_program,
                master_account: cl(&self.master_account),
                master: self.master,
                registry: cl(&self.registry),
                entry: cl(&self.entry),
                slot: self.slot,
            }
        }
    }
    fn reg_world(mode: Mode, status: VerifierEntryStatusV1, act: u64, ret: u64) -> Option<RegW> {
        let pool_program = Pubkey::new_from_array(pool_program_id());
        let registry_program = Pubkey::new_from_array(registry_program_id());
        let master_key = Pubkey::new_from_array([0x31; 32]);
        let verifier_program = Pubkey::new_from_array([0x32; 32]);
        let loader = bpf_loader_upgradeable::id();
        let flags = POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
            | if mode == Mode::V2 { POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT } else { 0 };
        let master = PoolV1PairForestMasterV1 {
            bump: 255,
            identity: PoolIdentityV1 {
                pool: master_key.to_bytes(),
                asset_mint: [0x42; 32],
                token_program: [0x43; 32],
                asset_id: M31(1),
                deployment_domain: [9; 32],
            },
            verifier_policy: VerifierPolicyV1 {
                flags,
                registry_program: registry_program.to_bytes(),
                registry_authority: [0; 32],
                policy_binding: AUDIT_POLICY_BINDING,
            },
            initialized_lane_mask: 0xff,
            has_checkpoint: true,
            next_checkpoint_sequence: 1,
            last_checkpoint_lane_sequences: [0; 8],
        };
        let (rk, rb, ek, eb, rbytes, ebytes);
        if mode == Mode::V2 {
            (rk, rb) = Pubkey::find_program_address(&[VERIFIER_REGISTRY_V2_SEED, master_key.as_ref()], &registry_program);
            (ek, eb) = Pubkey::find_program_address(
                &[VERIFIER_ENTRY_V2_SEED, master_key.as_ref(), &PROFILE_BINDING, &RELEASE_BINDING],
                &registry_program,
            );
            let (rpd, rpdb) = Pubkey::find_program_address(&[registry_program.as_ref()], &loader);
            let (vpd, vpdb) = Pubkey::find_program_address(&[verifier_program.as_ref()], &loader);
            rbytes = encode_verifier_registry_v2(&VerifierRegistryV2 {
                flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
                bump: rb,
                pool: master_key.to_bytes(),
                authority: [0; 32],
                policy_binding: AUDIT_POLICY_BINDING,
                generation: 1,
                minimum_activation_delay_slots: 1,
                registry_program: registry_program.to_bytes(),
                loader_program: loader.to_bytes(),
                programdata_address: rpd.to_bytes(),
                programdata_bump: rpdb,
                executable_hash: [0xa5; 32],
            })
            .ok()?
            .to_vec();
            ebytes = encode_verifier_registry_entry_v2(&VerifierRegistryEntryV2 {
                status,
                statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
                bump: eb,
                pool: master_key.to_bytes(),
                verifier_program: verifier_program.to_bytes(),
                profile_binding: PROFILE_BINDING,
                release_binding: RELEASE_BINDING,
                loader_program: loader.to_bytes(),
                programdata_address: vpd.to_bytes(),
                programdata_bump: vpdb,
                executable_hash: [0x5a; 32],
                expected_upgrade_authority: [0; 32],
                activation_slot: act,
                retirement_slot: ret,
                policy_binding: AUDIT_POLICY_BINDING,
            })
            .ok()?
            .to_vec();
        } else {
            (rk, rb) = Pubkey::find_program_address(&[VERIFIER_REGISTRY_SEED, master_key.as_ref()], &registry_program);
            (ek, eb) = Pubkey::find_program_address(
                &[VERIFIER_ENTRY_SEED, master_key.as_ref(), &PROFILE_BINDING, &RELEASE_BINDING],
                &registry_program,
            );
            rbytes = encode_verifier_registry_v1(&VerifierRegistryV1 {
                flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
                bump: rb,
                pool: master_key.to_bytes(),
                authority: [0; 32],
                policy_binding: AUDIT_POLICY_BINDING,
                generation: 1,
                minimum_activation_delay_slots: 1,
            })
            .ok()?
            .to_vec();
            ebytes = encode_verifier_registry_entry_v1(&VerifierRegistryEntryV1 {
                status,
                statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
                bump: eb,
                pool: master_key.to_bytes(),
                verifier_program: verifier_program.to_bytes(),
                profile_binding: PROFILE_BINDING,
                release_binding: RELEASE_BINDING,
                activation_slot: act,
                retirement_slot: ret,
                policy_binding: AUDIT_POLICY_BINDING,
            })
            .ok()?
            .to_vec();
        }
        Some(RegW {
            verifier_program,
            pool_program,
            master_account: acct(master_key, pool_program, false, vec![]),
            master,
            registry: acct(rk, registry_program, false, rbytes),
            entry: acct(ek, registry_program, false, ebytes),
            slot: 100,
        })
    }
    fn reg_run(w: &RegW) -> (Out<ProgramResult>, Out<ProgramResult>) {
        let f = guard(|| {
            frozen_authenticate_invariant_release_registry(
                &w.verifier_program, &w.pool_program, &w.master_account, &w.master, &w.registry, &w.entry, w.slot,
            )
        });
        let n = guard(|| {
            authenticate_invariant_release_registry(
                &w.verifier_program, &w.pool_program, &w.master_account, &w.master, &w.registry, &w.entry, w.slot,
            )
        });
        (f, n)
    }
    type RK = Box<dyn Fn(&mut RegW)>;
    fn reg_knobs() -> Vec<(&'static str, RK)> {
        let mut v: Vec<(&'static str, RK)> = Vec::new();
        macro_rules! k { ($n:expr, $f:expr) => { v.push(($n, Box::new($f))); }; }
        k!("pool_program", |w| w.pool_program = other_key(&w.pool_program));
        k!("flags_no_registry", |w| w.master.verifier_policy.flags &= !POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY);
        k!("flags_unsupported_bit", |w| w.master.verifier_policy.flags |= 0x80);
        k!("flags_toggle_deployment", |w| w.master.verifier_policy.flags ^= POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT);
        k!("flags_zero", |w| w.master.verifier_policy.flags = 0);
        k!("flags_deploy_only", |w| w.master.verifier_policy.flags = POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT);
        k!("policy_registry_program", |w| w.master.verifier_policy.registry_program[3] ^= 1);
        k!("policy_registry_program_zero", |w| w.master.verifier_policy.registry_program = [0; 32]);
        k!("policy_authority", |w| w.master.verifier_policy.registry_authority[5] = 1);
        k!("policy_binding", |w| w.master.verifier_policy.policy_binding[0] ^= 1);
        k!("policy_binding_zero", |w| w.master.verifier_policy.policy_binding = [0; 32]);
        k!("reg_owner", |w| w.registry.owner = other_key(&w.registry.owner));
        k!("reg_signer", |w| w.registry.is_signer = true);
        k!("reg_writable", |w| w.registry.is_writable = true);
        k!("reg_executable", |w| w.registry.executable = true);
        k!("reg_bytes_err", |w| w.registry.bytes = Err(c(101)));
        k!("reg_key", |w| w.registry.key = other_key(&w.registry.key));
        k!("reg_empty", |w| set_bytes(&mut w.registry, vec![]));
        k!("reg_short", |w| edit(&mut w.registry, |b| { b.pop(); }));
        k!("reg_long", |w| edit(&mut w.registry, |b| b.push(0)));
        k!("ent_owner", |w| w.entry.owner = other_key(&w.entry.owner));
        k!("ent_signer", |w| w.entry.is_signer = true);
        k!("ent_writable", |w| w.entry.is_writable = true);
        k!("ent_executable", |w| w.entry.executable = true);
        k!("ent_bytes_err", |w| w.entry.bytes = Err(c(102)));
        k!("ent_key", |w| w.entry.key = other_key(&w.entry.key));
        k!("ent_empty", |w| set_bytes(&mut w.entry, vec![]));
        k!("ent_short", |w| edit(&mut w.entry, |b| { b.pop(); }));
        k!("ent_long", |w| edit(&mut w.entry, |b| b.push(0)));
        k!("master_key", |w| w.master_account.key = other_key(&w.master_account.key));
        k!("verifier_program", |w| w.verifier_program = other_key(&w.verifier_program));
        k!("slot_zero", |w| w.slot = 0);
        k!("slot_max", |w| w.slot = u64::MAX);
        k!("reg_key_is_entry_key", |w| w.registry.key = w.entry.key);
        k!("ent_owner_is_pool", |w| w.entry.owner = w.pool_program);
        v
    }
    fn reg_sweep(mode: Mode, st: &mut Stats) {
        let base = reg_world(mode, VerifierEntryStatusV1::Active, 0, NO_RET).expect("baseline encodes");
        let (f, n) = reg_run(&base);
        assert_eq!(f, Out::Val(Ok(())), "baseline must accept ({mode:?})");
        assert_eq!(n, Out::Val(Ok(())));
        st.rec("baseline", &f, &n);
        let knobs = reg_knobs();
        // single knobs and all pairs
        for (i, (ni, ki)) in knobs.iter().enumerate() {
            let mut w = base.dup();
            ki(&mut w);
            let (f, n) = reg_run(&w);
            st.rec(ni, &f, &n);
            for (nj, kj) in knobs.iter().skip(i + 1) {
                let mut w = base.dup();
                ki(&mut w);
                kj(&mut w);
                let (f, n) = reg_run(&w);
                st.rec(&format!("{ni}+{nj}"), &f, &n);
            }
        }
        // every single bit of both images
        for which in 0..2 {
            let len = if which == 0 { base.registry.bytes.as_ref().unwrap().len() } else { base.entry.bytes.as_ref().unwrap().len() };
            for byte in 0..len {
                for bit in 0..8 {
                    let mut w = base.dup();
                    flip(if which == 0 { &mut w.registry } else { &mut w.entry }, byte, bit);
                    let (f, n) = reg_run(&w);
                    st.rec(&format!("bitflip img{which} byte{byte} bit{bit}"), &f, &n);
                }
            }
        }
        // random compositions: up to 4 knobs and up to 3 bit flips
        let mut rng = Rng(0x9e3779b97f4a7c15 ^ (mode as u64 + 1));
        for case in 0..6000 {
            let mut w = base.dup();
            for _ in 0..rng.below(5) {
                (knobs[rng.below(knobs.len())].1)(&mut w);
            }
            for _ in 0..rng.below(4) {
                let which = rng.below(2);
                let len = if which == 0 { w.registry.bytes.as_ref().map(|b| b.len()).unwrap_or(0) } else { w.entry.bytes.as_ref().map(|b| b.len()).unwrap_or(0) };
                if len > 0 {
                    flip(if which == 0 { &mut w.registry } else { &mut w.entry }, rng.below(len), rng.below(8) as u8);
                }
            }
            let (f, n) = reg_run(&w);
            st.rec(&format!("random{case}"), &f, &n);
        }
        // activation window against the slot
        let acts = [0u64, 1, 5, 99, 100, u64::MAX - 1];
        let rets = [NO_RET, 1, 2, 6, 10, 100, 101, u64::MAX - 1];
        let slots = [0u64, 1, 4, 5, 6, 9, 10, 11, 99, 100, 101, u64::MAX - 1, u64::MAX];
        let statuses = [VerifierEntryStatusV1::Pending, VerifierEntryStatusV1::Active, VerifierEntryStatusV1::Paused, VerifierEntryStatusV1::Retired];
        for st_ in statuses {
            for &a in &acts {
                for &r in &rets {
                    if let Some(mut w) = reg_world(mode, st_, a, r) {
                        for &s in &slots {
                            w.slot = s;
                            let (f, n) = reg_run(&w);
                            st.rec(&format!("window {st_:?} a={a} r={r} slot={s}"), &f, &n);
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn differential_authenticate_invariant_release_registry() {
        for mode in [Mode::V1, Mode::V2] {
            let mut st = Stats::default();
            reg_sweep(mode, &mut st);
            st.show(&format!("authenticate_invariant_release_registry {mode:?}"));
            assert!(st.counts.contains_key("Val(Ok(()))") && st.counts.len() >= 2);
        }
    }
    /// Order of checks. Each case fixes the expected error, so a reordered check
    /// is caught even if both versions were reordered the same way.
    #[test]
    fn registry_check_order() {
        for mode in [Mode::V1, Mode::V2] {
            let base = reg_world(mode, VerifierEntryStatusV1::Active, 0, NO_RET).unwrap();
            let bad = ProgramError::InvalidAccountData;
            let cases: Vec<(&str, Box<dyn Fn(&mut RegW)>, ProgramResult)> = vec![
                ("both data errors: registry first", Box::new(|w| { w.registry.bytes = Err(c(101)); w.entry.bytes = Err(c(102)); }), Err(c(101))),
                ("only entry data error is reached", Box::new(|w| w.entry.bytes = Err(c(102))), Err(c(102))),
                ("policy flags before registry data", Box::new(|w| { w.master.verifier_policy.flags = 0; w.registry.bytes = Err(c(101)); }), Err(bad.clone())),
                ("pool program before registry data", Box::new(|w| { w.pool_program = other_key(&w.pool_program); w.registry.bytes = Err(c(101)); }), Err(bad.clone())),
                ("registry readonly before registry data", Box::new(|w| { w.registry.is_signer = true; w.registry.bytes = Err(c(101)); }), Err(bad.clone())),
                ("registry decode before entry data", Box::new(|w| { set_bytes(&mut w.registry, vec![]); w.entry.bytes = Err(c(102)); }), Err(bad.clone())),
                ("registry field mismatch before entry data", Box::new(|w| { flip(&mut w.registry, 8, 0); w.entry.bytes = Err(c(102)); }), Err(bad.clone())),
                ("registry key before entry data", Box::new(|w| { w.registry.key = other_key(&w.registry.key); w.entry.bytes = Err(c(102)); }), Err(bad.clone())),
                ("entry readonly before entry data", Box::new(|w| { w.entry.is_signer = true; w.entry.bytes = Err(c(102)); }), Err(bad.clone())),
                ("entry owner before entry data", Box::new(|w| { w.entry.owner = other_key(&w.entry.owner); w.entry.bytes = Err(c(102)); }), Err(bad.clone())),
                ("entry accepted only when all pass", Box::new(|_| {}), Ok(())),
            ];
            for (name, mutate, expect) in cases {
                let mut w = base.dup();
                mutate(&mut w);
                let (f, n) = reg_run(&w);
                assert_eq!(f, Out::Val(expect.clone()), "frozen {mode:?}: {name}");
                assert_eq!(n, Out::Val(expect), "current {mode:?}: {name}");
            }
        }
    }
    /// The split helpers take the dispatch from the deployment flag: a v2 world
    /// read with the flag cleared (and the converse) must behave as the frozen body.
    #[test]
    fn registry_dispatch_follows_deployment_flag() {
        let mut st = Stats::default();
        for (img, flagmode) in [(Mode::V1, Mode::V2), (Mode::V2, Mode::V1)] {
            let mut w = reg_world(img, VerifierEntryStatusV1::Active, 0, NO_RET).unwrap();
            w.master.verifier_policy.flags = POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
                | if flagmode == Mode::V2 { POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT } else { 0 };
            let (f, n) = reg_run(&w);
            assert_eq!(f, Out::Val(Err(ProgramError::InvalidAccountData)));
            st.rec(&format!("{img:?} images under {flagmode:?} flag"), &f, &n);
        }
        st.show("registry dispatch crossed");
    }

    // --------------------------------------------- validate_asq8 / stage2_owned
    const PUBLIC_T: &[u8] = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../history/research/100bit-spend-path-20261013/evidence/format-adopt-20261019/fixtures/transfer-1023/r1-s2-public-asf8.bin"
    ));
    const PUBLIC_W: &[u8] = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../history/research/100bit-spend-path-20261013/evidence/format-adopt-20261019/fixtures/withdrawal-1023/r1-s2-public-asf8.bin"
    ));
    #[cfg(feature = "one-tx")]
    const PROOF_LEN: usize = verifier::candidate::one_tx::format::PROOF_BYTES;
    #[cfg(not(feature = "one-tx"))]
    const PROOF_LEN: usize = verifier::PROOF_BYTES;
    struct AsW {
        program: Pubkey,
        accts: Vec<OwnedAccount>,
        data: Vec<u8>,
        slot: Result<u64, ProgramError>,
    }
    impl AsW {
        fn dup(&self) -> AsW {
            AsW { program: self.program, accts: self.accts.iter().map(cl).collect(), data: self.data.clone(), slot: self.slot.clone() }
        }
    }
    fn tp<T, E: std::fmt::Debug>(r: Result<T, E>) -> T {
        match r { Ok(v) => v, Err(e) => panic!("fixture: {e:?}") }
    }
    /// Seven accounts and the request, built from a frozen ASF8 fixture as in
    /// adapter_rw_tests; the proof buffer carries a well-formed candidate prefix,
    /// the S2 tag byte, and a zero proof body of the one-tx length.
    fn as_world(public: &[u8]) -> AsW {
        let statement = tp(decode_pool_v1_pair_forest_terminal_statement_v1(public));
        let cm = *statement.common();
        let s = cm.lane_transition.live_snapshot;
        let payment = match statement {
            PoolV1PairForestTerminalStatementV1::PrivateTransfer { public, .. } => PoolV1PairForestTerminalPaymentV1::PrivateTransfer(public),
            PoolV1PairForestTerminalStatementV1::Withdrawal { public, .. } => PoolV1PairForestTerminalPaymentV1::Withdrawal(public),
        };
        let asset_id = match payment {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => p.asset_id,
            PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => p.asset_id,
        };
        let pool = Pubkey::new_from_array(pool_program_id());
        let registry_program = Pubkey::new_from_array(registry_program_id());
        let mint = Pubkey::new_from_array([0x42; 32]);
        let (master_key, master_bump) = Pubkey::find_program_address(&[PAIR_FOREST_MASTER_SEED, mint.as_ref()], &pool);
        let (lane_key, lane_bump) = Pubkey::find_program_address(&[PAIR_FOREST_LANE_SEED, master_key.as_ref(), &[cm.output_lane]], &pool);
        let (cp_key, cp_bump) = Pubkey::find_program_address(&[PAIR_FOREST_CHECKPOINT_SEED, master_key.as_ref(), &cm.checkpoint_sequence.to_le_bytes()], &pool);
        let master = PoolV1PairForestMasterV1 {
            bump: master_bump,
            identity: PoolIdentityV1 {
                pool: master_key.to_bytes(),
                asset_mint: mint.to_bytes(),
                token_program: Pubkey::from_str("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA").unwrap().to_bytes(),
                asset_id,
                deployment_domain: s.deployment_domain,
            },
            verifier_policy: VerifierPolicyV1 {
                flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
                registry_program: registry_program_id(),
                registry_authority: [0; 32],
                policy_binding: AUDIT_POLICY_BINDING,
            },
            initialized_lane_mask: 0xff,
            has_checkpoint: true,
            next_checkpoint_sequence: 43,
            last_checkpoint_lane_sequences: [0; 8],
        };
        let checkpoint = PoolV1PairForestCheckpointV1 {
            bump: cp_bump,
            master: master_key.to_bytes(),
            deployment_domain: s.deployment_domain,
            checkpoint_sequence: cm.checkpoint_sequence,
            global_root: cm.historical_global_anchor,
            lane_sequences: [0; 8],
        };
        let lane = PoolV1PairForestLaneStateV1 {
            bump: lane_bump,
            master: master_key.to_bytes(),
            lane_id: cm.output_lane,
            tree: IncrementalMerkleTreeV1 { next_leaf_index: s.next_pair_index, root: s.current_root, frontier: s.frontier },
        };
        let program = Pubkey::new_from_array([0x77; 32]);
        let loader = bpf_loader_upgradeable::id();
        let (rk, rb) = Pubkey::find_program_address(&[VERIFIER_REGISTRY_V2_SEED, master_key.as_ref()], &registry_program);
        let (ek, eb) = Pubkey::find_program_address(&[VERIFIER_ENTRY_V2_SEED, master_key.as_ref(), &PROFILE_BINDING, &RELEASE_BINDING], &registry_program);
        let (rpd, rpdb) = Pubkey::find_program_address(&[registry_program.as_ref()], &loader);
        let (vpd, vpdb) = Pubkey::find_program_address(&[program.as_ref()], &loader);
        let registry = VerifierRegistryV2 {
            bump: rb, programdata_bump: rpdb, flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
            pool: master_key.to_bytes(), authority: [0; 32], policy_binding: AUDIT_POLICY_BINDING,
            generation: 1, minimum_activation_delay_slots: 1, registry_program: registry_program.to_bytes(),
            loader_program: loader.to_bytes(), programdata_address: rpd.to_bytes(), executable_hash: [0xa5; 32],
        };
        let entry = VerifierRegistryEntryV2 {
            bump: eb, programdata_bump: vpdb, status: VerifierEntryStatusV1::Active,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION, pool: master_key.to_bytes(),
            verifier_program: program.to_bytes(), profile_binding: PROFILE_BINDING, release_binding: RELEASE_BINDING,
            loader_program: loader.to_bytes(), programdata_address: vpd.to_bytes(), executable_hash: [0x5a; 32],
            expected_upgrade_authority: [0; 32], activation_slot: 0, retirement_slot: NO_RET, policy_binding: AUDIT_POLICY_BINDING,
        };
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: PROFILE_BINDING,
            verifier_release: RELEASE_BINDING,
            pool_program: pool_program_id(),
            public: payment,
        };
        let mut proof = tp(encode_pool_v1_pair_verified_afterstate_v1(&cm.lane_transition.candidate_afterstate)).to_vec();
        assert_eq!(proof.len(), POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES);
        proof.resize(POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + PROOF_LEN, 0);
        proof[POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + 8] = Variant::S2.tag();
        let foreign = Pubkey::new_from_array([0x55; 32]);
        let accts = vec![
            acct(Pubkey::new_from_array([0x45; 32]), foreign, false, proof),
            acct(master_key, pool, false, tp(encode_pool_v1_pair_forest_master_v1(&master)).to_vec()),
            acct(cp_key, pool, false, tp(encode_pool_v1_pair_forest_checkpoint_v1(&checkpoint)).to_vec()),
            acct(lane_key, pool, false, tp(encode_pool_v1_pair_forest_lane_state_v1(&lane, &v7_pair_empty_roots::V7_PAIR_EMPTY_ROOTS)).to_vec()),
            acct(rk, registry_program, false, tp(encode_verifier_registry_v2(&registry)).to_vec()),
            acct(ek, registry_program, false, tp(encode_verifier_registry_entry_v2(&entry)).to_vec()),
            acct(Pubkey::new_from_array([0x68; 32]), program, false, vec![0; verifier::checkpoint_size(Variant::S2)]),
        ];
        AsW { program, accts, data: tp(encode_pool_v1_pair_forest_terminal_request_v1(&request)).to_vec(), slot: Ok(150) }
    }
    type VOut = Result<(Vec<u8>, usize), ProgramError>;
    fn vmap(r: Result<ValidatedAsqa, ProgramError>) -> VOut {
        r.map(|v| (encode_pool_v1_pair_forest_terminal_statement_v1(&v.statement).map(|b| b.to_vec()).unwrap_or_default(), v.proof_length))
    }
    fn v_run(w: &AsW) -> (Out<VOut>, Out<VOut>) {
        let f = guard(|| vmap(frozen_validate_asq8(&w.program, &w.accts, &w.data, w.slot.clone())));
        let n = guard(|| vmap(validate_asq8(&w.program, &w.accts, &w.data, w.slot.clone())));
        (f, n)
    }
    #[cfg(feature = "one-tx")]
    fn s_run(w: &AsW) -> (Out<ProgramResult>, Out<ProgramResult>) {
        let f = guard(|| frozen_stage2_owned_one_tx(&w.program, &w.accts, &w.data, w.slot.clone()));
        let n = guard(|| stage2_owned(&w.program, &w.accts, &w.data, w.slot.clone()).map(|_| ()));
        (f, n)
    }
    type AK = Box<dyn Fn(&mut AsW)>;
    fn as_mutations(base: &AsW) -> Vec<(String, AK)> {
        let mut v: Vec<(String, AK)> = Vec::new();
        macro_rules! k { ($n:expr, $f:expr) => { v.push(($n, Box::new($f))); }; }
        // account count 0..=9 (extension clones the seventh account, aliasing its key)
        let spare = std::rc::Rc::new(cl(&base.accts[6]));
        for n in 0..=9usize {
            let spare = spare.clone();
            k!(format!("count={n}"), move |w| {
                w.accts.truncate(n);
                while w.accts.len() < n { w.accts.push(cl(&spare)); }
            });
        }
        for i in 0..7usize {
            k!(format!("a{i}.owner"), move |w| if let Some(a) = w.accts.get_mut(i) { a.owner = other_key(&a.owner) });
            k!(format!("a{i}.signer"), move |w| if let Some(a) = w.accts.get_mut(i) { a.is_signer = true });
            k!(format!("a{i}.writable"), move |w| if let Some(a) = w.accts.get_mut(i) { a.is_writable = !a.is_writable });
            k!(format!("a{i}.executable"), move |w| if let Some(a) = w.accts.get_mut(i) { a.executable = true });
            k!(format!("a{i}.bytes_err"), move |w| if let Some(a) = w.accts.get_mut(i) { a.bytes = Err(c(200 + i as u32)) });
            k!(format!("a{i}.length_err"), move |w| if let Some(a) = w.accts.get_mut(i) { a.length = Err(c(300 + i as u32)) });
            k!(format!("a{i}.both_err"), move |w| if let Some(a) = w.accts.get_mut(i) { a.bytes = Err(c(200 + i as u32)); a.length = Err(c(300 + i as u32)); });
            k!(format!("a{i}.key"), move |w| if let Some(a) = w.accts.get_mut(i) { a.key = other_key(&a.key) });
            for j in 0..7usize {
                if j != i { k!(format!("a{i}.key=a{j}.key"), move |w| if j < w.accts.len() && i < w.accts.len() { w.accts[i].key = w.accts[j].key }); }
            }
            let len = base.accts[i].bytes.as_ref().unwrap().len();
            for l in [0usize, 1, len - 1, len + 1, len + 2] {
                k!(format!("a{i}.len={l}"), move |w| if let Some(a) = w.accts.get_mut(i) { edit(a, |b| b.resize(l, 0)) });
            }
            // bit flips: every bit for small images and the candidate prefix; a stride elsewhere
            let all = if i == 0 { POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + 16 } else { len.min(4096) };
            for byte in 0..all {
                for bit in 0..8u8 {
                    if i == 0 || len <= 400 || (byte % 7 == 0 && bit % 3 == 0) || byte < 160 {
                        k!(format!("a{i}.flip{byte}.{bit}"), move |w| if let Some(a) = w.accts.get_mut(i) { flip(a, byte, bit) });
                    }
                }
            }
            if i == 0 {
                for byte in (POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + 16..len).step_by(997) {
                    k!(format!("a0.flip{byte}"), move |w| if let Some(a) = w.accts.get_mut(0) { flip(a, byte, 0) });
                }
                for tag in 0..=255u8 {
                    k!(format!("a0.tag={tag}"), move |w| if let Some(a) = w.accts.get_mut(0) { if let Ok(b) = &mut a.bytes { if let Some(x) = b.get_mut(POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + 8) { *x = tag; } } });
                }
            }
        }
        let dl = base.data.len();
        for l in [0usize, 1, 3, 4, 5, dl - 1, dl + 1, dl + 7, 4096, 65536] {
            k!(format!("data.len={l}"), move |w| w.data.resize(l, 0));
        }
        for byte in 0..dl {
            for bit in 0..8u8 {
                k!(format!("data.flip{byte}.{bit}"), move |w| if byte < w.data.len() { w.data[byte] ^= 1 << bit });
            }
        }
        for s in [Err(c(400)), Err(ProgramError::UnsupportedSysvar), Ok(0u64), Ok(1), Ok(u64::MAX)] {
            let s2 = s.clone();
            k!(format!("slot={s:?}"), move |w| w.slot = s2.clone());
        }
        k!("program".into(), |w| w.program = other_key(&w.program));
        v
    }
    fn as_sweep(public: &[u8], label: &str) {
        let base = as_world(public);
        let (f, n) = v_run(&base);
        st_base_check(&f, &n);
        #[cfg(feature = "one-tx")]
        {
            let (_sf, sn) = s_run(&base);
            println!("[vt-p2] {label}: baseline validate ok={} stage2={sn:?}", matches!(n, Out::Val(Ok(_))));
        }
        let muts = as_mutations(&base);
        let mut sv = Stats::default();
        #[cfg(feature = "one-tx")]
        let mut ss = Stats::default();
        // singles
        for (name, m) in &muts {
            let mut w = base.dup();
            m(&mut w);
            let (f, n) = v_run(&w);
            sv.rec(name, &f, &n);
            #[cfg(feature = "one-tx")]
            {
                let (f, n) = s_run(&w);
                ss.rec(name, &f, &n);
            }
        }
        // random compositions of two to four mutations
        let mut rng = Rng(0xdead_beef_cafe_f00d);
        for case in 0..8000 {
            let mut w = base.dup();
            let mut names = String::new();
            for _ in 0..(2 + rng.below(3)) {
                let (name, m) = &muts[rng.below(muts.len())];
                names.push_str(name);
                names.push(' ');
                m(&mut w);
            }
            let (f, n) = v_run(&w);
            sv.rec(&format!("random{case}: {names}"), &f, &n);
            #[cfg(feature = "one-tx")]
            {
                let (f, n) = s_run(&w);
                ss.rec(&format!("random{case}: {names}"), &f, &n);
            }
        }
        sv.show(&format!("validate_asq8 [{label}]"));
        #[cfg(feature = "one-tx")]
        ss.show(&format!("stage2_owned one-tx [{label}]"));
    }
    fn st_base_check(f: &Out<VOut>, n: &Out<VOut>) {
        assert_eq!(f, n);
        assert!(matches!(n, Out::Val(Ok(_))), "baseline validate_asq8 must succeed: {n:?}");
    }
    #[test]
    fn differential_validate_asq8_and_stage2_owned_transfer() {
        as_sweep(PUBLIC_T, "transfer-1023");
    }
    #[test]
    fn differential_validate_asq8_and_stage2_owned_withdrawal() {
        as_sweep(PUBLIC_W, "withdrawal-1023");
    }
    /// Order of checks in validate_asq8 and stage2_owned, with the expected error fixed.
    #[test]
    fn validate_and_stage2_check_order() {
        let base = as_world(PUBLIC_T);
        let ide = ProgramError::InvalidInstructionData;
        let iad = ProgramError::InvalidAccountData;
        // validate_asq8: instruction data length precedes everything, including a failing slot.
        let mut w = base.dup();
        w.data.pop();
        w.slot = Err(c(400));
        w.accts.clear();
        let (f, n) = v_run(&w);
        assert_eq!(f, Out::Val(Err(ide.clone())));
        assert_eq!(n, Out::Val(Err(ide.clone())));
        // decode/profile failures precede the slot error and the account count
        let mut w = base.dup();
        w.data[4] ^= 0xff; // inside the request header / profile region
        w.slot = Err(c(400));
        w.accts.clear();
        let (f, n) = v_run(&w);
        assert_eq!(f, n);
        assert_eq!(n, Out::Val(Err(ide.clone())), "request rejected before slot and accounts");
        // valid request: the slot error is returned before account authentication
        let mut w = base.dup();
        w.slot = Err(c(400));
        w.accts.clear();
        let (f, n) = v_run(&w);
        assert_eq!(f, Out::Val(Err(c(400))));
        assert_eq!(n, Out::Val(Err(c(400))));
        // slot Ok: then the account count decides
        let mut w = base.dup();
        w.accts.clear();
        let (f, n) = v_run(&w);
        assert_eq!(f, Out::Val(Err(ProgramError::NotEnoughAccountKeys)));
        assert_eq!(n, Out::Val(Err(ProgramError::NotEnoughAccountKeys)));
        let mut w = base.dup();
        let extra = cl(&w.accts[6]);
        w.accts.push(extra);
        let (f, n) = v_run(&w);
        assert_eq!(f, Out::Val(Err(ProgramError::InvalidArgument)));
        assert_eq!(n, Out::Val(Err(ProgramError::InvalidArgument)));
        // proof buffer data error is reached last (after authentication): with a bad registry, authentication wins.
        let mut w = base.dup();
        w.accts[0].bytes = Err(c(200));
        w.accts[4].owner = other_key(&w.accts[4].owner);
        let (f, n) = v_run(&w);
        assert_eq!(f, Out::Val(Err(iad.clone())));
        assert_eq!(n, Out::Val(Err(iad.clone())));
        // with authentication passing, the proof-buffer error surfaces (readonly check of account 0 does not read bytes)
        let mut w = base.dup();
        w.accts[0].bytes = Err(c(200));
        let (f, n) = v_run(&w);
        assert_eq!(f, Out::Val(Err(c(200))));
        assert_eq!(n, Out::Val(Err(c(200))));
        // proof buffer scan precedes statement reconstruction
        let mut w = base.dup();
        w.accts[0].bytes.as_mut().map(|b| b[POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + 8] ^= 1).unwrap();
        let (f, n) = v_run(&w);
        assert_eq!(f, Out::Val(Err(iad.clone())));
        assert_eq!(n, Out::Val(Err(iad.clone())));
        #[cfg(feature = "one-tx")]
        stage2_order(&base);
    }
    #[cfg(feature = "one-tx")]
    fn stage2_order(base: &AsW) {
        let ide = ProgramError::InvalidInstructionData;
        // stage2_owned: its own gate (count 7 and request magic) precedes validate_asq8
        let mut w = base.dup();
        w.data[0] ^= 1;
        w.slot = Err(c(400));
        let (f, n) = s_run(&w);
        assert_eq!(f, Out::Val(Err(ide.clone())));
        assert_eq!(n, Out::Val(Err(ide.clone())));
        let mut w = base.dup();
        w.accts.pop();
        w.slot = Err(c(400));
        let (f, n) = s_run(&w);
        assert_eq!(f, Out::Val(Err(ide.clone())), "count gate before slot error");
        assert_eq!(n, Out::Val(Err(ide.clone())));
        // validate error propagates unchanged through stage2_owned
        let mut w = base.dup();
        w.slot = Err(c(400));
        let (f, n) = s_run(&w);
        assert_eq!(f, Out::Val(Err(c(400))));
        assert_eq!(n, Out::Val(Err(c(400))));
        // statement and proof_length gates are reached; the zero proof is then rejected by the verifier
        let (f, n) = s_run(base);
        assert_eq!(f, n);
        assert!(matches!(n, Out::Val(Err(_))), "zero proof body must not be accepted: {n:?}");
        println!("[vt-p2] stage2_owned baseline (zero proof body): {n:?}");
    }
}

// R2I reference bodies from 677d4b17d78; lexical module paths are supplied below.
#[cfg(all(test, feature = "one-tx"))]
pub(crate) mod r2i_reference {
    use super::*;
pub(crate) fn emit_result(statement: &PoolV1PairForestTerminalStatementV1) -> ProgramResult {
    let result = PoolV1PairForestTerminalResultV1 {
        transition_kind: statement.transition_kind(),
        master_account: statement.common().master_account,
        selected_lane_account: statement.common().selected_lane_account,
        output_lane: statement.common().output_lane,
        nullifier: *statement.nullifier(),
        verified_afterstate: statement.common().lane_transition.candidate_afterstate,
    };
    validate_pool_v1_pair_forest_terminal_result_against_statement_v1(statement, &result)
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let encoded = encode_pool_v1_pair_forest_terminal_result_v1(&result)
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    if encoded.len() != POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES
        || encoded[..4] != POOL_V1_PAIR_FOREST_TERMINAL_RESULT_MAGIC
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    program::set_return_data(&encoded);
    Ok(())
}
fn stage2_owned(program_id: &Pubkey, accounts: &[OwnedAccount], data: &[u8], current_slot: Result<u64, ProgramError>) -> ProgramResult {
    if accounts.len() != 7 || terminal_request_magic_differs(data)
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let validated = validate_asq8(program_id, accounts, data, current_slot)?;
    let proof_data = accounts[0].data()?;
    let checkpoint_data = accounts[6].data()?;
    let proof_start = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;
    let proof_end = match proof_start.checked_add(validated.proof_length)
        { Some(v) => v, None => return Err(ProgramError::InvalidAccountData) };
    if proof_data.len() != proof_end {
        return Err(ProgramError::InvalidAccountData);
    }
    // Aspis (build setting `one-tx`): one transaction. No checkpoint is
    // resumed and the seventh account is not read. The statement reconstructed
    // from the request and the authenticated accounts is validated here
    // (stage 1 does this on the two-transaction path), and the whole
    // Aspis-format proof, which carries the final-sumcheck certificate, is verified
    // in this invocation. The candidate prefix is the one the statement was
    // reconstructed from, so no separate prefix comparison is needed.
    {
        let _ = &checkpoint_data;
        validate_pool_v1_pair_forest_terminal_statement_v1(&validated.statement)
            .map_err(|_| ProgramError::InvalidAccountData)?;
        if validated.proof_length != verifier::candidate::one_tx::format::PROOF_BYTES {
            return Err(ProgramError::InvalidAccountData);
        }
        #[cfg(feature = "cu-profiling")]
        verifier::candidate::one_tx::verify(
            validated.statement.semantic_public(),
            &proof_data[proof_start..proof_end],
            super::super::SolanaDigest,
            super::super::observer(),
        )
        .map_err(super::super::error)?;
        #[cfg(not(feature = "cu-profiling"))]
        verifier::candidate::one_tx::verify_unobserved(
            validated.statement.semantic_public(),
            &proof_data[proof_start..proof_end],
            super::super::SolanaDigest,
        )
        .map_err(super::super::error)?;
        return emit_result(&validated.statement);
    }
}
pub(crate) fn stage2(program_id: &Pubkey, accounts: &[AccountInfo<'_>], data: &[u8]) -> ProgramResult {
    if accounts.len() != 7 || terminal_request_magic_differs(data) {
        return Err(ProgramError::InvalidInstructionData);
    }
    program::set_return_data(&[]);
    #[cfg(feature="cu-profiling")]
    { msg!("r1:pool-adapter-stage2-begin"); solana_program::log::sol_log_compute_units(); }
    // Aspis: the one-transaction entry takes an Aspis-format proof buffer.
    let proof_buffer_bytes = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + verifier::candidate::one_tx::format::PROOF_BYTES;
    let owned = [
        snapshot(&accounts[0], proof_buffer_bytes, proof_buffer_bytes),
        snapshot(&accounts[1], POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES),
        snapshot(&accounts[2], POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES),
        snapshot(&accounts[3], POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES),
        snapshot(&accounts[4], POOL_V1_VERIFIER_REGISTRY_BYTES, POOL_V1_VERIFIER_REGISTRY_V2_BYTES),
        snapshot(&accounts[5], POOL_V1_VERIFIER_ENTRY_BYTES, POOL_V1_VERIFIER_ENTRY_V2_BYTES),
        snapshot(&accounts[6], CHECKPOINT_TAIL_BYTES, CHECKPOINT_TAIL_BYTES),
    ];
    let current_slot = match Clock::get() { Ok(clock) => Ok(clock.slot), Err(error) => Err(error) };
    stage2_owned(program_id, &owned, data, current_slot)
}
}

#[cfg(test)]
mod shared_prep2_option_eq_tests {
    use super::*;

    /// S2-1: the match form of the request-magic test equals the old `Option<&[u8]>` comparison
    /// for every length 0..=6 and every position of a single changed byte.
    #[test]
    fn magic_differs_equals_option_comparison() {
        let magic = POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC;
        for len in 0usize..=6 {
            let mut data = [0u8; 6];
            for (i, b) in data.iter_mut().enumerate() {
                *b = if i < 4 { magic[i] } else { 0xee };
            }
            let old = |d: &[u8]| d.get(..4) != Some(&POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC[..]);
            assert_eq!(old(&data[..len]), terminal_request_magic_differs(&data[..len]));
            for flip in 0..len.min(6) {
                let mut d = data;
                d[flip] ^= 0x5a;
                assert_eq!(old(&d[..len]), terminal_request_magic_differs(&d[..len]), "{len} {flip}");
            }
        }
    }
    /// S2-2: the length test plus index equals `first().copied()` and `get(4).copied()` for every
    /// byte value at lengths 0..=6.
    #[test]
    fn first_byte_forms_equal_option_combinators() {
        for len in 0usize..=6 {
            for value in 0u16..=255 {
                let data = [value as u8; 6];
                let slice = &data[..len];
                let old = slice.first().copied();
                let new = if slice.len() == 0 { None } else { Some(slice[0]) };
                assert_eq!(old, new);
                let old4 = slice.get(4).copied();
                let new4 = match slice.get(4) {
                    Some(byte) => Some(*byte),
                    None => None,
                };
                assert_eq!(old4, new4);
            }
        }
    }

    /// S2-6: cloning a `Result<usize, ProgramError>` by match equals `Result::clone`.
    #[test]
    fn result_clone_by_match_equals_clone() {
        use solana_program::program_error::ProgramError;
        for value in [Ok(0usize), Ok(usize::MAX), Err(ProgramError::InvalidAccountData), Err(ProgramError::Custom(7))] {
            let new = match &value { Ok(length) => Ok(*length), Err(error) => Err(error.clone()) };
            assert_eq!(value.clone(), new);
        }
    }
}

#[inline(always)]
fn read_slot() -> Result<u64, ProgramError> { match Clock::get() { Ok(clock) => Ok(clock.slot), Err(error) => Err(error) } }
