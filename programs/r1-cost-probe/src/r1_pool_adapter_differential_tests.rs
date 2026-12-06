//! Differential tests of the Aspis verifier-program adapter rewrite (round 2b of the translatability work,
//! pre-round text 2c4e41d232e, rewritten text 8ba85f1946b) against the FROZEN bodies, kept verbatim in the
//! `frozen` module below. Test code only; no production line is touched. Declared from `r1_pool_adapter.rs`
//! under `cfg(test)`.
//!
//! Frozen sources (commit 2c4e41d232e):
//!   programs/r1-cost-probe/src/r1_pool_adapter.rs   491-552  decode_lane_from_pool_release
//!                                                   554-701  authenticate_invariant_release_registry (AccountInfo, single check)
//!                                                   703-809  authenticate_asq8_accounts (AccountInfo)
//!                                                   841-872  scan_proof_buffer (the one-tx variant)
//!                                                   950-985  validate_asq8 (AccountInfo)
//!   programs/r1-cost-probe/src/r1_pool_adapter_owned.rs 1-640 the whole owned boundary (stage1, stage2, the single
//!                                                   registry check on OwnedAccount, validate_asq8 on OwnedAccount)
//! Renames, all of them: in the frozen owned boundary `super::super::` became `crate::` (it is nested two modules
//! deeper here); the functions the tests call are reached through `t_*` wrappers added in `frozen`.
#![allow(dead_code, unused_imports, unused_variables, unused_mut)]
use super::*;

/// Frozen bodies. `use crate::r1_pool_adapter::*` supplies every helper the rewrite did not touch; the functions
/// the round changed (or whose callees it changed) are redefined here from the pre-round text.
mod frozen {
    use crate::r1_pool_adapter::*;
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


    // ---- r1_pool_adapter.rs @ 2c4e41d232e lines 491-552 ----
    #[inline(never)]
    fn decode_lane_from_pool_release(
        bytes: &[u8],
    ) -> Result<Box<PoolV1PairForestLaneStateV1>, ProgramError> {
        use v7_pair_empty_roots::V7_PAIR_EMPTY_ROOTS;
        if bytes.len() != POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
            || bytes[..4] != POOL_V1_PAIR_FOREST_LANE_MAGIC
            || bytes[4] != POOL_V1_PAIR_FOREST_LANE_VERSION
            || usize::from(bytes[5]) >= POOL_V1_PAIR_FOREST_LANE_COUNT
            || bytes[6] != POOL_V1_PAIR_FOREST_LANE_COUNT as u8
            || bytes[7] != POOL_V1_PAIR_TREE_DEPTH as u8
            || bytes[8..40] != POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING
            || bytes[73..POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES]
                .iter()
                .any(|byte| *byte != 0)
        {
            return Err(ProgramError::InvalidAccountData);
        }
        let master: [u8; 32] = bytes[40..72]
            .try_into()
            .map_err(|_| ProgramError::InvalidAccountData)?;
        if master == [0u8; 32] {
            return Err(ProgramError::InvalidAccountData);
        }
        let tree = &bytes[POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES..];
        if tree[..4] != POOL_V1_TREE_STATE_MAGIC
            || tree[4] != POOL_V1_TREE_STATE_VERSION
            || tree[5] != POOL_V1_PAIR_TREE_DEPTH as u8
            || tree[6] != POOL_V1_TREE_HASH_VERSION
            || tree[7] != POOL_V1_DIGEST_ENCODING_VERSION
        {
            return Err(ProgramError::InvalidAccountData);
        }
        let next_leaf_index = u64::from_le_bytes(
            tree[8..16]
                .try_into()
                .map_err(|_| ProgramError::InvalidAccountData)?,
        );
        if next_leaf_index > POOL_V1_PAIR_CAPACITY {
            return Err(ProgramError::InvalidAccountData);
        }
        let root = decode_digest_canonical(
            tree[16..48]
                .try_into()
                .map_err(|_| ProgramError::InvalidAccountData)?,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        let frontier = lane_frontier(tree, next_leaf_index)?;
        if next_leaf_index == 0 && root != V7_PAIR_EMPTY_ROOTS[POOL_V1_PAIR_TREE_DEPTH] {
            return Err(ProgramError::InvalidAccountData);
        }
        Ok(Box::new(PoolV1PairForestLaneStateV1 {
            bump: bytes[72],
            master,
            lane_id: bytes[5],
            tree: IncrementalMerkleTreeV1 {
                next_leaf_index,
                root,
                frontier,
            },
        }))
    }

    // ---- r1_pool_adapter.rs @ 2c4e41d232e lines 554-701 ----
    #[inline(never)]
    fn authenticate_invariant_release_registry(
        verifier_program: &Pubkey,
        pool_program: &Pubkey,
        master_account: &AccountInfo<'_>,
        master: &PoolV1PairForestMasterV1,
        registry_account: &AccountInfo<'_>,
        entry_account: &AccountInfo<'_>,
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
            let registry = decode_verifier_registry_v2(&registry_account.try_borrow_data()?)
                .map_err(|_| ProgramError::InvalidAccountData)?;
            let expected_registry = Pubkey::create_program_address(
                &[
                    VERIFIER_REGISTRY_V2_SEED,
                    master_account.key.as_ref(),
                    &[registry.bump],
                ],
                &registry_program,
            )
            .map_err(|_| ProgramError::InvalidAccountData)?;
            if registry_account.key != &expected_registry {
                return Err(ProgramError::InvalidAccountData);
            }
            let registry_programdata = Pubkey::create_program_address(
                &[registry_program.as_ref(), &[registry.programdata_bump]],
                &loader,
            )
            .map_err(|_| ProgramError::InvalidAccountData)?;
            if registry.pool != master_account.key.to_bytes()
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
            let entry = decode_verifier_registry_entry_v2(&entry_account.try_borrow_data()?)
                .map_err(|_| ProgramError::InvalidAccountData)?;
            let expected_entry = Pubkey::create_program_address(
                &[
                    VERIFIER_ENTRY_V2_SEED,
                    master_account.key.as_ref(),
                    &PROFILE_BINDING,
                    &RELEASE_BINDING,
                    &[entry.bump],
                ],
                &registry_program,
            )
            .map_err(|_| ProgramError::InvalidAccountData)?;
            if entry_account.key != &expected_entry {
                return Err(ProgramError::InvalidAccountData);
            }
            let verifier_programdata = Pubkey::create_program_address(
                &[verifier_program.as_ref(), &[entry.programdata_bump]],
                &loader,
            )
            .map_err(|_| ProgramError::InvalidAccountData)?;
            if entry.pool != master_account.key.to_bytes()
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

        let registry = decode_verifier_registry_v1(&registry_account.try_borrow_data()?)
            .map_err(|_| ProgramError::InvalidAccountData)?;
        let expected_registry = Pubkey::create_program_address(
            &[
                VERIFIER_REGISTRY_SEED,
                master_account.key.as_ref(),
                &[registry.bump],
            ],
            &registry_program,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if registry_account.key != &expected_registry {
            return Err(ProgramError::InvalidAccountData);
        }
        if registry.pool != master_account.key.to_bytes()
            || registry.authority != master.verifier_policy.registry_authority
            || registry.policy_binding != master.verifier_policy.policy_binding
            || !registry.is_immutable()
            || registry.is_paused()
        {
            return Err(ProgramError::InvalidAccountData);
        }
        require_readonly_account(entry_account, &registry_program)?;
        let entry = decode_verifier_registry_entry_v1(&entry_account.try_borrow_data()?)
            .map_err(|_| ProgramError::InvalidAccountData)?;
        let expected_entry = Pubkey::create_program_address(
            &[
                VERIFIER_ENTRY_SEED,
                master_account.key.as_ref(),
                &PROFILE_BINDING,
                &RELEASE_BINDING,
                &[entry.bump],
            ],
            &registry_program,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if entry_account.key != &expected_entry {
            return Err(ProgramError::InvalidAccountData);
        }
        if entry.pool != master_account.key.to_bytes()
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

    // ---- r1_pool_adapter.rs @ 2c4e41d232e lines 703-809 ----
    #[inline(never)]
    fn authenticate_asq8_accounts(
        verifier_program: &Pubkey,
        accounts: &[AccountInfo<'_>],
        pool_program: &Pubkey,
        output_lane: u8,
        current_slot: u64,
    ) -> Result<AuthenticatedAsq8Accounts, ProgramError> {
        let [proof_account, master_account, checkpoint_account, lane_account, registry_account, entry_account, verifier_checkpoint] =
            accounts
        else {
            return Err(if accounts.len() < 7 {
                ProgramError::NotEnoughAccountKeys
            } else {
                ProgramError::InvalidArgument
            });
        };
        require_readonly_buffer(proof_account)?;
        require_verifier_checkpoint(verifier_checkpoint, verifier_program, false)?;
        require_readonly_account(master_account, pool_program)?;
        require_readonly_account(checkpoint_account, pool_program)?;
        require_readonly_account(lane_account, pool_program)?;
        require_distinct_accounts(&[
            proof_account,
            master_account,
            checkpoint_account,
            lane_account,
            registry_account,
            entry_account,
            verifier_checkpoint,
        ])?;

        let master = decode_master_box(&master_account.try_borrow_data()?)?;
        if master.identity.pool != master_account.key.to_bytes()
            || master.initialized_lane_mask != POOL_V1_PAIR_FOREST_ALL_LANES_MASK
            || Pubkey::create_program_address(
                &[
                    PAIR_FOREST_MASTER_SEED,
                    Pubkey::new_from_array(master.identity.asset_mint).as_ref(),
                    &[master.bump],
                ],
                pool_program,
            )
            .map_err(|_| ProgramError::InvalidAccountData)? != *master_account.key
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

        let checkpoint = decode_checkpoint_box(&checkpoint_account.try_borrow_data()?)?;
        if checkpoint.master != master_account.key.to_bytes()
            || checkpoint.deployment_domain != master.identity.deployment_domain
            || Pubkey::create_program_address(
                &[
                    PAIR_FOREST_CHECKPOINT_SEED,
                    master_account.key.as_ref(),
                    &checkpoint.checkpoint_sequence.to_le_bytes(),
                    &[checkpoint.bump],
                ],
                pool_program,
            )
            .map_err(|_| ProgramError::InvalidAccountData)? != *checkpoint_account.key
        {
            return Err(ProgramError::InvalidAccountData);
        }
        let selected_lane = decode_lane_from_pool_release(&lane_account.try_borrow_data()?)?;
        if selected_lane.master != master_account.key.to_bytes()
            || selected_lane.lane_id != output_lane
            || Pubkey::create_program_address(
                &[
                    PAIR_FOREST_LANE_SEED,
                    master_account.key.as_ref(),
                    &[output_lane],
                    &[selected_lane.bump],
                ],
                pool_program,
            )
            .map_err(|_| ProgramError::InvalidAccountData)? != *lane_account.key
        {
            return Err(ProgramError::InvalidAccountData);
        }
        let live_snapshot = Box::new(PoolV1PairLiveSnapshotV1 {
            pool: master_account.key.to_bytes(),
            deployment_domain: master.identity.deployment_domain,
            sequence: selected_lane.tree.next_leaf_index,
            next_pair_index: selected_lane.tree.next_leaf_index,
            current_root: selected_lane.tree.root,
            frontier: selected_lane.tree.frontier,
        });
        Ok(AuthenticatedAsq8Accounts {
            master_account: master_account.key.to_bytes(),
            checkpoint_account: checkpoint_account.key.to_bytes(),
            selected_lane_account: lane_account.key.to_bytes(),
            master,
            checkpoint,
            selected_lane,
            live_snapshot,
        })
    }

    // ---- r1_pool_adapter.rs @ 2c4e41d232e lines 841-872 ----
    /// Aspis new gate (replaces the pinned `scan_proof_buffer` when `one-tx` is on); equality with the pinned function is owed.
    #[cfg(feature = "one-tx")]
    #[inline(never)]
    fn scan_proof_buffer(bytes: &[u8]) -> Result<ScannedAsqaProof, ProgramError> {
        // Aspis: the one-transaction entry reads the Aspis proof format.
        let proof_length = verifier::candidate::one_tx::format::PROOF_BYTES;
        let expected_body = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES
            .checked_add(proof_length)
            .ok_or(ProgramError::InvalidAccountData)?;
        if bytes.len() != expected_body {
            return Err(ProgramError::InvalidAccountData);
        }
        let candidate_start = 0;
        let proof_start = candidate_start + POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;
        let candidate_bytes = &bytes[candidate_start..proof_start];
        let candidate = Box::new(
            decode_pool_v1_pair_verified_afterstate_v1(candidate_bytes)
                .map_err(|_| ProgramError::InvalidAccountData)?,
        );
        if encode_pool_v1_pair_verified_afterstate_v1(&candidate)
            .map_err(|_| ProgramError::InvalidAccountData)?
            .as_ref()
            != candidate_bytes
            || bytes[proof_start + 8] != Variant::S2.tag()
        {
            return Err(ProgramError::InvalidAccountData);
        }
        Ok(ScannedAsqaProof {
            candidate_afterstate: candidate,
            proof_length,
        })
    }

    // ---- r1_pool_adapter.rs @ 2c4e41d232e lines 950-985 ----
    #[inline(never)]
    fn validate_asq8(
        verifier_program: &Pubkey,
        accounts: &[AccountInfo<'_>],
        instruction_data: &[u8],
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
            Clock::get()?.slot,
        )?;
        let proof_account = accounts.first().ok_or(ProgramError::NotEnoughAccountKeys)?;
        let scanned = scan_proof_buffer(&proof_account.try_borrow_data()?)?;
        let statement =
            reconstruct_asq8_statement(&request, &authenticated, &scanned.candidate_afterstate)?;
        Ok(ValidatedAsqa {
            statement,
            proof_length: scanned.proof_length,
        })
    }

    // ---- r1_pool_adapter_owned.rs @ 2c4e41d232e, whole file ----
    mod owned_frozen {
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
            fn data_len(&self) -> Result<usize, ProgramError> { self.length.clone() }
        }

        // Copy only decoder-admitted lengths; malformed lengths retain their original
        // length and a deferred error. No adversarial account length drives allocation.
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
            )?;
            let proof_account = accounts.first().ok_or(ProgramError::NotEnoughAccountKeys)?;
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
            let checkpoint = crate::first_decoded(statement.semantic_public(), &public_data, &proof_data[proof_start..proof_end], data[1] as usize)?;
            if checkpoint.len() != checkpoint_data.len() {
                return Err(ProgramError::InvalidAccountData);
            }
            Ok(checkpoint)
        }

        #[cfg(not(feature = "one-tx"))]
        #[inline(never)]
        fn stage2_owned(program_id: &Pubkey, accounts: &[OwnedAccount], data: &[u8], current_slot: Result<u64, ProgramError>) -> ProgramResult {
            if accounts.len() != 7 || data.get(..4) != Some(&POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC[..])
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
                crate::SolanaDigest,
                crate::observer(),
            )
            .map_err(crate::error)?;
            emit_result(&validated.statement)
        }
        /// Aspis new gate (replaces the pinned `stage2_owned` when `one-tx` is on); equality with the pinned function is owed.
        #[cfg(feature = "one-tx")]
        #[inline(never)]
        fn stage2_owned(program_id: &Pubkey, accounts: &[OwnedAccount], data: &[u8], current_slot: Result<u64, ProgramError>) -> ProgramResult {
            if accounts.len() != 7 || data.get(..4) != Some(&POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC[..])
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
                    crate::SolanaDigest,
                    crate::observer(),
                )
                .map_err(crate::error)?;
                #[cfg(not(feature = "cu-profiling"))]
                verifier::candidate::one_tx::verify_unobserved(
                    validated.statement.semantic_public(),
                    &proof_data[proof_start..proof_end],
                    crate::SolanaDigest,
                )
                .map_err(crate::error)?;
                return emit_result(&validated.statement);
            }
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
            // FUTURE-VERSION EXPERIMENT (feature `one-tx`, default off): the
            // one-transaction verifier has no stage 1. Rejecting here leaves the stage 1
            // pipeline unreachable, so it is not linked into the program.
            {
                let _ = (program_id, accounts, data);
                return Err(ProgramError::InvalidInstructionData);
            }
        }

        #[cfg(not(feature = "one-tx"))]
        pub(super) fn stage2(program_id: &Pubkey, accounts: &[AccountInfo<'_>], data: &[u8]) -> ProgramResult {
            if accounts.len() != 7 || data.get(..4) != Some(&POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC[..]) {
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
        pub(super) fn stage2(program_id: &Pubkey, accounts: &[AccountInfo<'_>], data: &[u8]) -> ProgramResult {
            if accounts.len() != 7 || data.get(..4) != Some(&POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC[..]) {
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

    // ---- wrappers (added; not frozen text) ----
    pub(super) fn t_scan(bytes: &[u8]) -> Result<ScannedAsqaProof, ProgramError> { scan_proof_buffer(bytes) }
    pub(super) fn t_decode_lane(bytes: &[u8]) -> Result<Box<PoolV1PairForestLaneStateV1>, ProgramError> { decode_lane_from_pool_release(bytes) }
    pub(super) fn t_validate_asq8(v: &Pubkey, a: &[AccountInfo<'_>], d: &[u8]) -> Result<ValidatedAsqa, ProgramError> { validate_asq8(v, a, d) }
    pub(super) fn t_registry(
        verifier_program: &Pubkey,
        pool_program: &Pubkey,
        master_account: &AccountInfo<'_>,
        master: &PoolV1PairForestMasterV1,
        registry_account: &AccountInfo<'_>,
        entry_account: &AccountInfo<'_>,
        current_slot: u64,
    ) -> ProgramResult {
        authenticate_invariant_release_registry(verifier_program, pool_program, master_account, master, registry_account, entry_account, current_slot)
    }
    pub(super) fn t_stage1(p: &Pubkey, a: &[AccountInfo<'_>], d: &[u8]) -> ProgramResult { owned_frozen::stage1(p, a, d) }
    pub(super) fn t_stage2(p: &Pubkey, a: &[AccountInfo<'_>], d: &[u8]) -> ProgramResult { owned_frozen::stage2(p, a, d) }
}

// ---------------------------------------------------------------------------
// Harness
// ---------------------------------------------------------------------------

use aspis_statement::pool_v1::*;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::str::FromStr;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Mutex;

/// The tests that install the syscall stubs (a process-wide setting) run one at a time.
static LOCK: Mutex<()> = Mutex::new(());
static RETURN: Mutex<Vec<u8>> = Mutex::new(Vec::new());
static R2I_SETS: Mutex<Vec<Vec<u8>>> = Mutex::new(Vec::new());
static SLOT: AtomicU64 = AtomicU64::new(150);
static CLOCK_UNSUPPORTED: AtomicBool = AtomicBool::new(false);

struct Stubs;
impl solana_program::program_stubs::SyscallStubs for Stubs {
    fn sol_set_return_data(&self, bytes: &[u8]) {
        *RETURN.lock().unwrap() = bytes.to_vec();
        R2I_SETS.lock().unwrap().push(bytes.to_vec());
    }
    fn sol_get_clock_sysvar(&self, address: *mut u8) -> u64 {
        if CLOCK_UNSUPPORTED.load(Ordering::SeqCst) {
            return 17; // UNSUPPORTED_SYSVAR
        }
        unsafe {
            std::ptr::write(address as *mut Clock, Clock { slot: SLOT.load(Ordering::SeqCst), ..Clock::default() });
        }
        0
    }
}

/// The lock over the process-wide syscall stubs, for tests that install their own (poisoning is ignored).
pub(super) fn stub_lock() -> std::sync::MutexGuard<'static, ()> {
    LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

fn with_stubs<R>(f: impl FnOnce() -> R) -> R {
    let guard = stub_lock();
    SLOT.store(150, Ordering::SeqCst);
    CLOCK_UNSUPPORTED.store(false, Ordering::SeqCst);
    let old = solana_program::program_stubs::set_syscall_stubs(Box::new(Stubs));
    let result = catch_unwind(AssertUnwindSafe(f));
    solana_program::program_stubs::set_syscall_stubs(old);
    drop(guard);
    match result {
        Ok(value) => value,
        Err(payload) => std::panic::resume_unwind(payload),
    }
}

#[derive(Clone, Debug, PartialEq)]
struct Rec {
    key: Pubkey,
    owner: Pubkey,
    lamports: u64,
    data: Vec<u8>,
    signer: bool,
    writable: bool,
    executable: bool,
}
impl Rec {
    fn new(key: Pubkey, owner: Pubkey, data: Vec<u8>) -> Self {
        Rec { key, owner, lamports: 1, data, signer: false, writable: false, executable: false }
    }
    fn info(&mut self) -> AccountInfo<'_> {
        AccountInfo::new(&self.key, self.signer, self.writable, &mut self.lamports, &mut self.data, &self.owner, self.executable, 0)
    }
}

/// Everything observable from one call: the result (or the panic message), the final data and lamports of every
/// account and the return data. (`msg!` prints directly on a native target, so the log is not captured.)
#[derive(Debug)]
struct Outcome {
    result: Result<ProgramResult, String>,
    after: Vec<Rec>,
    ret: Vec<u8>,
}

fn panic_text(payload: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "<non-string panic>".to_string()
    }
}

/// `hold`: an account whose data is mutably borrowed for the whole call, so every read of it fails.
fn exec(recs: &[Rec], hold: Option<usize>, f: &dyn Fn(&[AccountInfo<'_>]) -> ProgramResult) -> Outcome {
    let mut recs = recs.to_vec();
    *RETURN.lock().unwrap() = vec![0x72; 3];
    let result = {
        let mut accounts: Vec<AccountInfo<'_>> = recs.iter_mut().map(Rec::info).collect();
        // The SDK deserialises a duplicated account as a clone of the first occurrence.
        for i in 0..accounts.len() {
            for j in 0..i {
                if accounts[i].key == accounts[j].key {
                    accounts[i] = accounts[j].clone();
                    break;
                }
            }
        }
        let _held = hold.and_then(|i| accounts.get(i)).map(|a| a.try_borrow_mut_data().unwrap());
        catch_unwind(AssertUnwindSafe(|| f(&accounts))).map_err(panic_text)
    };
    Outcome { result, after: recs, ret: RETURN.lock().unwrap().clone() }
}

fn proof_len() -> usize {
    #[cfg(feature = "one-tx")]
    {
        verifier::candidate::one_tx::format::PROOF_BYTES
    }
    #[cfg(not(feature = "one-tx"))]
    {
        verifier::PROOF_BYTES
    }
}

const POOL: [u8; 32] = [0x41; 32];
const REGISTRY: [u8; 32] = [0x44; 32];
const EMPTY_ROOTS: [[M31; 8]; POOL_V1_PAIR_TREE_DEPTH + 1] = v7_pair_empty_roots::V7_PAIR_EMPTY_ROOTS;

fn fixture(name: &str) -> Vec<u8> {
    std::fs::read(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../history/research/100bit-spend-path-20261013/evidence/format-adopt-20261019/fixtures")
            .join(name)
            .join("r1-s2-public-asf8.bin"),
    )
    .unwrap()
}

/// Structured accounts of one Pool, the verifier program, and a request, built from a frozen ASF8 statement so
/// that the Pool, registry and request carriers agree with it, as in the native fixtures of `adapter_rw_tests.rs`.
/// The proof buffer is the encoded candidate afterstate followed by a filler of the proof length with the S2
/// variant tag set, so every check up to and including the proof scan passes and the proof verifier then rejects.
#[derive(Clone)]
struct Scenario {
    program: Pubkey,
    master: PoolV1PairForestMasterV1,
    checkpoint: PoolV1PairForestCheckpointV1,
    lane: PoolV1PairForestLaneStateV1,
    master_key: Pubkey,
    checkpoint_key: Pubkey,
    lane_key: Pubkey,
    registry_key: Pubkey,
    entry_key: Pubkey,
    immutable_deployment: bool,
    reg2: VerifierRegistryV2,
    ent2: VerifierRegistryEntryV2,
    reg1: VerifierRegistryV1,
    ent1: VerifierRegistryEntryV1,
    candidate: PoolV1PairVerifiedAfterstateV1,
    request: Vec<u8>,
}

impl Scenario {
    fn new(public: &[u8], immutable_deployment: bool) -> Self {
        assert_eq!(pool_program_id(), POOL, "the fixtures are bound to the default pool program id");
        assert_eq!(registry_program_id(), REGISTRY);
        let program = Pubkey::from_str("7Q2nGsPg8rbjdxKHK4jxTgEWLTyd9o1X4KMSjCieRmue").unwrap();
        let statement = decode_pool_v1_pair_forest_terminal_statement_v1(public).unwrap();
        let c = *statement.common();
        let s = c.lane_transition.live_snapshot;
        let payment = match statement {
            PoolV1PairForestTerminalStatementV1::PrivateTransfer { public, .. } => PoolV1PairForestTerminalPaymentV1::PrivateTransfer(public),
            PoolV1PairForestTerminalStatementV1::Withdrawal { public, .. } => PoolV1PairForestTerminalPaymentV1::Withdrawal(public),
        };
        let asset_id = match payment {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => p.asset_id,
            PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => p.asset_id,
        };
        let pool = Pubkey::new_from_array(POOL);
        let registry_program = Pubkey::new_from_array(REGISTRY);
        let mint = Pubkey::new_from_array([0x42; 32]);
        let (master_key, master_bump) = Pubkey::find_program_address(&[PAIR_FOREST_MASTER_SEED, mint.as_ref()], &pool);
        let (lane_key, lane_bump) = Pubkey::find_program_address(&[PAIR_FOREST_LANE_SEED, master_key.as_ref(), &[c.output_lane]], &pool);
        let (checkpoint_key, checkpoint_bump) = Pubkey::find_program_address(
            &[PAIR_FOREST_CHECKPOINT_SEED, master_key.as_ref(), &c.checkpoint_sequence.to_le_bytes()],
            &pool,
        );
        assert!(master_key.to_bytes() == c.master_account && lane_key.to_bytes() == c.selected_lane_account && checkpoint_key.to_bytes() == c.checkpoint_account);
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
                flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
                    | if immutable_deployment { POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT } else { 0 },
                registry_program: REGISTRY,
                registry_authority: [0; 32],
                policy_binding: [7; 32],
            },
            initialized_lane_mask: 0xff,
            has_checkpoint: true,
            next_checkpoint_sequence: c.checkpoint_sequence + 1,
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
            tree: IncrementalMerkleTreeV1 { next_leaf_index: s.next_pair_index, root: s.current_root, frontier: s.frontier },
        };
        let loader = bpf_loader_upgradeable::id();
        let (registry_key, registry_bump) = Pubkey::find_program_address(
            &[if immutable_deployment { VERIFIER_REGISTRY_V2_SEED } else { VERIFIER_REGISTRY_SEED }, master_key.as_ref()],
            &registry_program,
        );
        let (entry_key, entry_bump) = Pubkey::find_program_address(
            &[
                if immutable_deployment { VERIFIER_ENTRY_V2_SEED } else { VERIFIER_ENTRY_SEED },
                master_key.as_ref(),
                &PROFILE_BINDING,
                &RELEASE_BINDING,
            ],
            &registry_program,
        );
        let (registry_pd, registry_pd_bump) = Pubkey::find_program_address(&[registry_program.as_ref()], &loader);
        let (verifier_pd, verifier_pd_bump) = Pubkey::find_program_address(&[program.as_ref()], &loader);
        let reg2 = VerifierRegistryV2 {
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
        let ent2 = VerifierRegistryEntryV2 {
            bump: entry_bump,
            programdata_bump: verifier_pd_bump,
            status: VerifierEntryStatusV1::Active,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
            pool: master_key.to_bytes(),
            verifier_program: program.to_bytes(),
            profile_binding: PROFILE_BINDING,
            release_binding: RELEASE_BINDING,
            loader_program: loader.to_bytes(),
            programdata_address: verifier_pd.to_bytes(),
            executable_hash: [0x5a; 32],
            expected_upgrade_authority: [0; 32],
            activation_slot: 0,
            retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
            policy_binding: [7; 32],
        };
        let reg1 = VerifierRegistryV1 {
            bump: registry_bump,
            flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
            pool: master_key.to_bytes(),
            authority: [0; 32],
            policy_binding: [7; 32],
            generation: 1,
            minimum_activation_delay_slots: 1,
        };
        let ent1 = VerifierRegistryEntryV1 {
            bump: entry_bump,
            status: VerifierEntryStatusV1::Active,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
            pool: master_key.to_bytes(),
            verifier_program: program.to_bytes(),
            profile_binding: PROFILE_BINDING,
            release_binding: RELEASE_BINDING,
            activation_slot: 0,
            retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
            policy_binding: [7; 32],
        };
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: PROFILE_BINDING,
            verifier_release: RELEASE_BINDING,
            pool_program: POOL,
            public: payment,
        };
        Scenario {
            program,
            master,
            checkpoint,
            lane,
            master_key,
            checkpoint_key,
            lane_key,
            registry_key,
            entry_key,
            immutable_deployment,
            reg2,
            ent2,
            reg1,
            ent1,
            candidate: c.lane_transition.candidate_afterstate,
            request: encode_pool_v1_pair_forest_terminal_request_v1(&request).unwrap().to_vec(),
        }
    }

    /// The seven accounts in the order the adapter reads them: proof buffer, master, pool checkpoint, lane,
    /// registry, entry, verifier checkpoint. `None` when a modified structure no longer encodes.
    fn recs(&self) -> Option<Vec<Rec>> {
        let pool = Pubkey::new_from_array(POOL);
        let registry_program = Pubkey::new_from_array(REGISTRY);
        let mut proof = encode_pool_v1_pair_verified_afterstate_v1(&self.candidate).ok()?.to_vec();
        let mut filler = vec![0u8; proof_len()];
        filler[8] = Variant::S2.tag();
        proof.extend_from_slice(&filler);
        let (registry, entry) = if self.immutable_deployment {
            (encode_verifier_registry_v2(&self.reg2).ok()?.to_vec(), encode_verifier_registry_entry_v2(&self.ent2).ok()?.to_vec())
        } else {
            (encode_verifier_registry_v1(&self.reg1).ok()?.to_vec(), encode_verifier_registry_entry_v1(&self.ent1).ok()?.to_vec())
        };
        Some(vec![
            Rec::new(Pubkey::new_from_array([0x45; 32]), Pubkey::new_from_array([0x55; 32]), proof),
            Rec::new(self.master_key, pool, encode_pool_v1_pair_forest_master_v1(&self.master).ok()?.to_vec()),
            Rec::new(self.checkpoint_key, pool, encode_pool_v1_pair_forest_checkpoint_v1(&self.checkpoint).ok()?.to_vec()),
            Rec::new(self.lane_key, pool, encode_pool_v1_pair_forest_lane_state_v1(&self.lane, &EMPTY_ROOTS).ok()?.to_vec()),
            Rec::new(self.registry_key, registry_program, registry),
            Rec::new(self.entry_key, registry_program, entry),
            Rec::new(Pubkey::new_from_array([0x68; 32]), self.program, vec![0; CHECKPOINT_TAIL_BYTES]),
        ])
    }
}

#[derive(Default, Debug)]
struct Counts {
    cases: usize,
    panics: usize,
    /// outcome category -> number of cases ("Ok", the error value, or "panic")
    by_result: std::collections::BTreeMap<String, usize>,
}
impl Counts {
    fn note(&mut self, o: &Outcome) {
        self.cases += 1;
        let key = match &o.result {
            Err(_) => {
                self.panics += 1;
                "panic".to_string()
            }
            Ok(Ok(())) => "Ok".to_string(),
            Ok(Err(e)) => format!("{e:?}"),
        };
        *self.by_result.entry(key).or_default() += 1;
    }
    fn add(&mut self, o: &Counts) {
        self.cases += o.cases;
        self.panics += o.panics;
        for (k, v) in &o.by_result {
            *self.by_result.entry(k.clone()).or_default() += v;
        }
    }
    fn n(&self, k: &str) -> usize {
        self.by_result.get(k).copied().unwrap_or(0)
    }
}

fn statements() -> Vec<(&'static str, Vec<u8>)> {
    vec![("transfer-1023", fixture("transfer-1023")), ("withdrawal-13", fixture("withdrawal-13"))]
}

// ---------------------------------------------------------------------------
// Test 1: scan_proof_buffer (one-transaction variant against the frozen body)
// ---------------------------------------------------------------------------

#[cfg(feature = "one-tx")]
#[test]
fn differential_scan_proof_buffer_one_tx() {
    fn project(r: Result<ScannedAsqaProof, ProgramError>) -> Result<(Vec<u8>, usize), ProgramError> {
        r.map(|s| (encode_pool_v1_pair_verified_afterstate_v1(&s.candidate_afterstate).unwrap().to_vec(), s.proof_length))
    }
    let both = |bytes: &[u8]| {
        let new = catch_unwind(AssertUnwindSafe(|| project(scan_proof_buffer(bytes)))).map_err(panic_text);
        let old = catch_unwind(AssertUnwindSafe(|| project(frozen::t_scan(bytes)))).map_err(panic_text);
        assert_eq!(new, old, "length {} ", bytes.len());
        new
    };
    let mut cases = 0usize;
    let (mut ok, mut err_length, mut err_decode, mut err_reencode, mut err_tag, mut panics) = (0, 0, 0, 0, 0, 0);
    let a = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;
    let exact = a + proof_len();
    let mut tally = |bytes: &[u8], r: Result<Result<(Vec<u8>, usize), ProgramError>, String>| {
        cases += 1;
        match r {
            Err(_) => panics += 1,
            Ok(Ok(_)) => ok += 1,
            Ok(Err(_)) if bytes.len() != exact => err_length += 1,
            Ok(Err(_)) => match decode_pool_v1_pair_verified_afterstate_v1(&bytes[..a]) {
                Err(_) => err_decode += 1,
                Ok(c) => {
                    if encode_pool_v1_pair_verified_afterstate_v1(&c).unwrap().as_ref() != &bytes[..a] {
                        err_reencode += 1
                    } else {
                        assert_ne!(bytes[a + 8], Variant::S2.tag());
                        err_tag += 1
                    }
                }
            },
        }
    };
    for (_, public) in statements() {
        let sc = Scenario::new(&public, true);
        let candidate = encode_pool_v1_pair_verified_afterstate_v1(&sc.candidate).unwrap().to_vec();
        assert_eq!(candidate.len(), a);
        let mut good = candidate.clone();
        good.extend(vec![0u8; proof_len()]);
        good[a + 8] = Variant::S2.tag();
        // lengths: 0, 1, around the candidate, exact +- 1, +- 2, doubled, maximum account data in practice
        for len in [0, 1, 2, 7, 8, 9, 10, a - 1, a, a + 1, a + 8, a + 9, a + 10, exact - 2, exact - 1, exact, exact + 1, exact + 2, 2 * exact, 10 * 1024 * 1024] {
            let mut bytes = good.clone();
            bytes.resize(len, 0);
            if len > a + 8 {
                bytes[a + 8] = Variant::S2.tag();
            }
            let r = both(&bytes);
            tally(&bytes, r);
        }
        // the variant tag byte: every value
        for tag in 0..=255u8 {
            let mut bytes = good.clone();
            bytes[a + 8] = tag;
            let r = both(&bytes);
            tally(&bytes, r);
        }
        // every byte of the candidate, four corruptions each
        for i in 0..a {
            for f in 0..4u8 {
                let mut bytes = good.clone();
                bytes[i] = match f { 0 => bytes[i] ^ 1, 1 => bytes[i] ^ 0x80, 2 => bytes[i] ^ 0xff, _ => 0xff };
                let r = both(&bytes);
                tally(&bytes, r);
            }
        }
        // the proof area is not inspected beyond the tag byte: random contents, sampled positions
        let mut x = 0x9e3779b97f4a7c15u64;
        for _ in 0..200 {
            let mut bytes = good.clone();
            for _ in 0..64 {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                let i = a + (x as usize % proof_len());
                if i != a + 8 {
                    bytes[i] = (x >> 32) as u8;
                }
            }
            let r = both(&bytes);
            tally(&bytes, r);
        }
        // random candidate prefixes (almost all fail to decode)
        for _ in 0..2000 {
            let mut bytes = good.clone();
            for i in 0..a {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                bytes[i] = (x >> 24) as u8;
            }
            let r = both(&bytes);
            tally(&bytes, r);
        }
    }
    println!(
        "scan_proof_buffer one-tx: cases={cases} ok={ok} err_length={err_length} err_decode={err_decode} err_reencode={err_reencode} err_tag={err_tag} panics={panics}"
    );
    assert!(ok > 0 && err_length > 0 && err_decode > 0 && err_tag > 0);
}

// ---------------------------------------------------------------------------
// Shared sweeps over the account sets
// ---------------------------------------------------------------------------

/// One case of the entry-level sweeps, kept as a small recipe: the label and the mutation. The account images are
/// built from the recipe when the case runs and dropped after it, so the sweep holds one image set at a time
/// (the earlier form built every case's images up front, about 6 GiB for `differential_stage2_entry`). The
/// recipes are produced by the same loops, in the same order, as the earlier eager lists.
#[derive(Clone, Debug)]
enum Mutation {
    Base,
    Signer(usize),
    Writable(usize),
    Executable(usize),
    Owner(usize),
    OwnerDefault(usize),
    Alias(usize, usize),
    Truncate(usize, usize),
    Extend(usize, usize),
    Hold(usize),
    CountChange(usize),
    Flip(usize, usize, u8),
    RequestLength(usize),
    RequestByte(usize, u8),
}

struct Case {
    label: String,
    mutation: Mutation,
}

impl Case {
    fn new(label: String, mutation: Mutation) -> Self {
        Case { label, mutation }
    }

    /// The records, the request bytes and the held account of this case.
    fn build(&self, recs: &[Rec], data: &[u8]) -> (Vec<Rec>, Vec<u8>, Option<usize>) {
        let n = recs.len();
        let mut r = recs.to_vec();
        let mut d = data.to_vec();
        let mut hold = None;
        match self.mutation {
            Mutation::Base => {}
            Mutation::Signer(i) => r[i].signer = true,
            Mutation::Writable(i) => r[i].writable = !r[i].writable,
            Mutation::Executable(i) => r[i].executable = true,
            Mutation::Owner(i) => r[i].owner = Pubkey::new_from_array([0x79; 32]),
            Mutation::OwnerDefault(i) => r[i].owner = Pubkey::default(),
            Mutation::Alias(i, j) => r[i].key = r[j].key,
            Mutation::Truncate(i, cut) => r[i].data.truncate(cut),
            Mutation::Extend(i, extra) => r[i].data.extend(vec![0u8; extra]),
            Mutation::Hold(i) => hold = Some(i),
            Mutation::CountChange(k) => {
                if k < n {
                    r.remove(k);
                } else if k == n {
                    r.push(recs[0].clone());
                } else if k == n + 1 {
                    r.clear();
                } else {
                    r.push(Rec::new(Pubkey::new_unique(), Pubkey::new_unique(), vec![]));
                }
            }
            Mutation::Flip(i, off, p) => r[i].data[off] ^= p,
            Mutation::RequestLength(len) => d.resize(len, 0),
            Mutation::RequestByte(off, p) => d[off] ^= p,
        }
        (r, d, hold)
    }
}

/// Accounts-level mutations shared by the entry-level tests: flags, owners, aliasing, lengths, borrowed data.
fn account_mutations(recs: &[Rec]) -> Vec<Case> {
    let mut out: Vec<Case> = Vec::new();
    out.push(Case::new("base".into(), Mutation::Base));
    let n = recs.len();
    for i in 0..n {
        out.push(Case::new(format!("signer {i}"), Mutation::Signer(i)));
        out.push(Case::new(format!("writable {i}"), Mutation::Writable(i)));
        out.push(Case::new(format!("executable {i}"), Mutation::Executable(i)));
        out.push(Case::new(format!("owner {i}"), Mutation::Owner(i)));
        out.push(Case::new(format!("owner-default {i}"), Mutation::OwnerDefault(i)));
        for j in 0..n {
            if i != j {
                out.push(Case::new(format!("alias {i}={j}"), Mutation::Alias(i, j)));
            }
        }
        let len = recs[i].data.len();
        for cut in [0usize, 1, len / 2, len.saturating_sub(1)] {
            out.push(Case::new(format!("truncate {i} to {cut}"), Mutation::Truncate(i, cut)));
        }
        for extra in [1usize, 2, 8] {
            out.push(Case::new(format!("extend {i} by {extra}"), Mutation::Extend(i, extra)));
        }
        out.push(Case::new(format!("hold {i}"), Mutation::Hold(i)));
    }
    for k in 0..=(n + 2) {
        out.push(Case::new(format!("account count change {k}"), Mutation::CountChange(k)));
    }
    out
}

/// Byte-level corruptions of account `i` (`xor` patterns at every offset) as inputs.
fn byte_flips(recs: &[Rec], i: usize, patterns: &[u8]) -> Vec<Case> {
    let mut out = Vec::new();
    for off in 0..recs[i].data.len() {
        for &p in patterns {
            out.push(Case::new(format!("flip account {i} byte {off} ^ {p:#x}"), Mutation::Flip(i, off, p)));
        }
    }
    out
}

fn request_mutations(data: &[u8]) -> Vec<Case> {
    let mut out = Vec::new();
    for len in [0usize, 1, 3, 4, 5, data.len() - 1, data.len() + 1, data.len() + 2] {
        out.push(Case::new(format!("request length {len}"), Mutation::RequestLength(len)));
    }
    for off in 0..data.len() {
        for p in [0x01u8, 0x80, 0xff] {
            out.push(Case::new(format!("request byte {off} ^ {p:#x}"), Mutation::RequestByte(off, p)));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Test 2: validate_asq8 (the AccountInfo version in r1_pool_adapter.rs)
// ---------------------------------------------------------------------------

#[test]
fn differential_validate_asq8() {
    fn project(r: Result<ValidatedAsqa, ProgramError>) -> ProgramResult {
        // the validated statement and proof length, compared through their encodings, are checked by the caller
        r.map(|_| ())
    }
    fn detail(r: &Result<ValidatedAsqa, ProgramError>) -> Option<(Vec<u8>, usize)> {
        r.as_ref().ok().map(|v| (encode_pool_v1_pair_forest_terminal_statement_v1(&v.statement).unwrap().to_vec(), v.proof_length))
    }
    with_stubs(|| {
        let mut total = Counts::default();
        let mut accepted_detail = 0usize;
        for (name, public) in statements() {
            for immutable in [true, false] {
                let sc = Scenario::new(&public, immutable);
                let recs = sc.recs().unwrap();
                let base_recs = recs.clone();
                let mut cases = account_mutations(&recs);
                cases.extend(request_mutations(&sc.request));
                for i in 0..7 {
                    cases.extend(byte_flips(&recs, i, &[0x01, 0xff]).into_iter().filter(|_| i != 0).collect::<Vec<_>>());
                }
                // the proof buffer: candidate bytes, tag byte, and lengths around exact
                cases.extend(byte_flips(&recs, 0, &[0x01, 0x80, 0xff]).into_iter().filter(|c| {
                    let off: usize = c.label.split_whitespace().nth(4).unwrap().parse().unwrap();
                    off < POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + 16
                }));
                for slot in [0u64, 1, 149, 150, 151, u64::MAX] {
                    cases.push(Case::new(format!("slot {slot}"), Mutation::Base));
                }
                let mut counts = Counts::default();
                for case in &cases {
                    let (recs, data, hold) = case.build(&base_recs, &sc.request);
                    let label = &case.label;
                    let (recs, data, hold) = (&recs, &data, &hold);
                    let slot = if let Some(s) = label.strip_prefix("slot ") { s.parse().unwrap() } else { 150 };
                    SLOT.store(slot, Ordering::SeqCst);
                    let run = |f: &dyn Fn(&[AccountInfo<'_>], &[u8]) -> Result<ValidatedAsqa, ProgramError>| {
                        let detail_cell = std::cell::RefCell::new(None);
                        let o = exec(recs, *hold, &|a| {
                            let r = f(a, data);
                            *detail_cell.borrow_mut() = detail(&r);
                            project(r)
                        });
                        (o, detail_cell.into_inner())
                    };
                    let program = sc.program;
                    let (new, new_detail) = run(&|a, d| validate_asq8(&program, a, d));
                    let (old, old_detail) = run(&|a, d| frozen::t_validate_asq8(&program, a, d));
                    assert_eq!(new, old, "{name} immutable={immutable}: {label}");
                    assert_eq!(new_detail, old_detail, "{name} immutable={immutable}: {label}");
                    if new_detail.is_some() {
                        accepted_detail += 1;
                    }
                    counts.note(&new);
                }
                SLOT.store(150, Ordering::SeqCst);
                // Clock unavailable: the error is deferred past the request checks, in both bodies
                CLOCK_UNSUPPORTED.store(true, Ordering::SeqCst);
                for case in cases.iter().take(60) {
                    let (recs, data, hold) = case.build(&base_recs, &sc.request);
                    let label = &case.label;
                    let (recs, data, hold) = (&recs, &data, &hold);
                    let program = sc.program;
                    let new = exec(recs, *hold, &|a| validate_asq8(&program, a, data).map(|_| ()));
                    let old = exec(recs, *hold, &|a| frozen::t_validate_asq8(&program, a, data).map(|_| ()));
                    assert_eq!(new, old, "{name} clock unsupported: {label}");
                    counts.note(&new);
                }
                CLOCK_UNSUPPORTED.store(false, Ordering::SeqCst);
                println!("validate_asq8 {name} immutable_deployment={immutable}: {counts:?}");
                total.add(&counts);
            }
        }
        println!("validate_asq8 total: {total:?} accepted_with_equal_statement={accepted_detail}");
        // the case set is unchanged by the lazy form: the same total as the eager form (41640 on the earlier record)
        #[cfg(feature = "one-tx")]
        assert_eq!(total.cases, 41640, "validate_asq8 case count");
        assert!(accepted_detail > 0 && total.n("InvalidAccountData") > 0 && total.n("InvalidInstructionData") > 0 && total.panics == 0);
    });
}

// ---------------------------------------------------------------------------
// Test 3: the registry check split into two helpers (entry level and against the frozen single check)
// ---------------------------------------------------------------------------

#[test]
fn differential_registry_check_split() {
    with_stubs(|| {
        let mut total = Counts::default();
        let (mut passed, mut failed) = (0usize, 0usize);
        for (name, public) in statements() {
            for immutable in [true, false] {
                let base = Scenario::new(&public, immutable);
                let mut variants: Vec<(String, Scenario)> = vec![("base".into(), base.clone())];
                let mut push = |label: String, f: &dyn Fn(&mut Scenario)| {
                    let mut s = base.clone();
                    f(&mut s);
                    variants.push((label, s));
                };
                // structured fields of the registry and entry images and of the master policy
                for bump in 0..=255u8 {
                    push(format!("registry bump {bump}"), &|s| {
                        s.reg2.bump = bump;
                        s.reg1.bump = bump;
                    });
                    push(format!("entry bump {bump}"), &|s| {
                        s.ent2.bump = bump;
                        s.ent1.bump = bump;
                    });
                    push(format!("registry programdata bump {bump}"), &|s| s.reg2.programdata_bump = bump);
                    push(format!("entry programdata bump {bump}"), &|s| s.ent2.programdata_bump = bump);
                }
                for flags in 0..=3u8 {
                    push(format!("registry flags {flags}"), &|s| {
                        s.reg2.flags = flags;
                        s.reg1.flags = flags;
                    });
                }
                for status in [VerifierEntryStatusV1::Pending, VerifierEntryStatusV1::Active, VerifierEntryStatusV1::Paused, VerifierEntryStatusV1::Retired] {
                    push(format!("entry status {status:?}"), &|s| {
                        s.ent2.status = status;
                        s.ent1.status = status;
                    });
                }
                for act in [0u64, 149, 150, 151, u64::MAX] {
                    for ret in [POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT, 0, 1, 149, 150, 151, 152] {
                        push(format!("entry window {act}..{ret}"), &|s| {
                            s.ent2.activation_slot = act;
                            s.ent2.retirement_slot = ret;
                            s.ent1.activation_slot = act;
                            s.ent1.retirement_slot = ret;
                        });
                    }
                }
                push("entry statement version".into(), &|s| {
                    s.ent2.statement_version = s.ent2.statement_version.wrapping_add(1);
                    s.ent1.statement_version = s.ent1.statement_version.wrapping_add(1);
                });
                let other = [0x99u8; 32];
                push("registry pool".into(), &|s| {
                    s.reg2.pool = other;
                    s.reg1.pool = other;
                });
                push("entry pool".into(), &|s| {
                    s.ent2.pool = other;
                    s.ent1.pool = other;
                });
                push("registry authority".into(), &|s| {
                    s.reg2.authority = other;
                    s.reg1.authority = other;
                });
                push("registry policy binding".into(), &|s| {
                    s.reg2.policy_binding = other;
                    s.reg1.policy_binding = other;
                });
                push("entry policy binding".into(), &|s| {
                    s.ent2.policy_binding = other;
                    s.ent1.policy_binding = other;
                });
                push("entry verifier program".into(), &|s| {
                    s.ent2.verifier_program = other;
                    s.ent1.verifier_program = other;
                });
                push("entry profile".into(), &|s| {
                    s.ent2.profile_binding = other;
                    s.ent1.profile_binding = other;
                });
                push("entry release".into(), &|s| {
                    s.ent2.release_binding = other;
                    s.ent1.release_binding = other;
                });
                push("registry program (v2)".into(), &|s| s.reg2.registry_program = other);
                push("registry loader (v2)".into(), &|s| s.reg2.loader_program = other);
                push("entry loader (v2)".into(), &|s| s.ent2.loader_program = other);
                push("registry programdata (v2)".into(), &|s| s.reg2.programdata_address = other);
                push("entry programdata (v2)".into(), &|s| s.ent2.programdata_address = other);
                push("entry upgrade authority (v2)".into(), &|s| s.ent2.expected_upgrade_authority = other);
                for bit in 0..8u8 {
                    push(format!("master policy flags ^ {bit}"), &|s| s.master.verifier_policy.flags ^= 1 << bit);
                }
                push("master registry program".into(), &|s| s.master.verifier_policy.registry_program = other);
                push("master registry authority".into(), &|s| s.master.verifier_policy.registry_authority = other);
                push("master policy binding".into(), &|s| s.master.verifier_policy.policy_binding = other);
                drop(push);

                let mut counts = Counts::default();
                let mut check = |label: &str, slot: u64, recs: &[Rec], data: &[u8], hold: Option<usize>, other: &mut Counts| {
                    SLOT.store(slot, Ordering::SeqCst);
                    let program = base.program;
                    let new = exec(recs, hold, &|a| stage2(&program, a, data));
                    let old = exec(recs, hold, &|a| frozen::t_stage2(&program, a, data));
                    assert_eq!(new, old, "{name} immutable={immutable}: {label}");
                    other.note(&new);
                    // the frozen single check on the same accounts, when the other stages cannot be the cause
                    new
                };
                let mut verdict_checked = 0usize;
                for (label, sc) in &variants {
                    let Some(recs) = sc.recs() else { continue };
                    for slot in [150u64, 0] {
                        let new = check(label, slot, &recs, &sc.request, None, &mut counts);
                        // direct comparison with the frozen single check (AccountInfo form), valid whenever the only
                        // difference from the baseline is in the registry, entry or master policy
                        SLOT.store(slot, Ordering::SeqCst);
                        let mut copy = recs.clone();
                        let verdict = {
                            let infos: Vec<AccountInfo<'_>> = copy.iter_mut().map(Rec::info).collect();
                            let master = decode_master_box(&infos[1].try_borrow_data().unwrap()).ok();
                            let r = master.map(|master| {
                                frozen::t_registry(
                                    &sc.program,
                                    &Pubkey::new_from_array(POOL),
                                    &infos[1],
                                    &master,
                                    &infos[4],
                                    &infos[5],
                                    slot,
                                )
                            });
                            r
                        };
                        if let Some(verdict) = verdict {
                            // The frozen single check on the same accounts predicts the entry's result: its error,
                            // returned unchanged, or, when it passes (every other carrier being the baseline's),
                            // the rejection of the filler proof by the proof verifier.
                            let expected: ProgramResult = match &verdict {
                                Err(e) => Err(e.clone()),
                                Ok(()) => Err(ProgramError::InvalidInstructionData),
                            };
                            assert_eq!(new.result, Ok(expected), "{name} immutable={immutable}: {label} slot {slot}: single check {verdict:?}");
                            if verdict.is_err() { failed += 1 } else { passed += 1 }
                            verdict_checked += 1;
                        }
                    }
                }
                // byte-level corruption of the registry (4), entry (5) and master (1) images, both slots implicit
                let recs = base.recs().unwrap();
                for i in [4usize, 5, 1] {
                    for case in byte_flips(&recs, i, &[0x01, 0x80, 0xff]) {
                        let (r, d, hold) = case.build(&recs, &base.request);
                        let label = case.label;
                        let _ = check(&label, 150, &r, &d, hold, &mut counts);
                        let mut copy = r.clone();
                        let verdict = {
                            let infos: Vec<AccountInfo<'_>> = copy.iter_mut().map(Rec::info).collect();
                            let master = decode_master_box(&infos[1].try_borrow_data().unwrap()).ok();
                            SLOT.store(150, Ordering::SeqCst);
                            let v = master.map(|master| frozen::t_registry(&base.program, &Pubkey::new_from_array(POOL), &infos[1], &master, &infos[4], &infos[5], 150));
                            v
                        };
                        if let Some(verdict) = verdict {
                            let new = exec(&r, None, &|a| stage2(&base.program, a, &d));
                            if i != 1 {
                                // a corrupted registry or entry image can only fail in the registry check
                                let expected: ProgramResult = match &verdict {
                                    Err(e) => Err(e.clone()),
                                    Ok(()) => Err(ProgramError::InvalidInstructionData),
                                };
                                assert_eq!(new.result, Ok(expected), "{name} immutable={immutable}: {label}: single check {verdict:?}");
                                verdict_checked += 1;
                                if verdict.is_ok() { passed += 1 } else { failed += 1 }
                            }
                        }
                    }
                }
                // account-level mutations of the registry and entry accounts
                for case in account_mutations(&recs) {
                    let (r, d, hold) = case.build(&recs, &base.request);
                    let label = case.label;
                    let _ = check(&label, 150, &r, &d, hold, &mut counts);
                }
                SLOT.store(150, Ordering::SeqCst);
                CLOCK_UNSUPPORTED.store(true, Ordering::SeqCst);
                let _ = check("clock unsupported", 150, &recs, &base.request, None, &mut counts);
                CLOCK_UNSUPPORTED.store(false, Ordering::SeqCst);
                println!("registry split {name} immutable_deployment={immutable}: {counts:?} verdicts_compared_with_single_check={verdict_checked}");
                total.add(&counts);
            }
        }
        println!("registry split total: {total:?} single check ok={passed} err={failed}");
        assert!(passed > 0 && failed > 0 && total.panics == 0);
    });
}

// ---------------------------------------------------------------------------
// Test 4: the one-transaction adapter entry against the frozen entry
// ---------------------------------------------------------------------------

#[test]
fn differential_stage2_entry() {
    with_stubs(|| {
        let mut total = Counts::default();
        for (name, public) in statements() {
            for immutable in [true, false] {
                let sc = Scenario::new(&public, immutable);
                let recs = sc.recs().unwrap();
                let base_recs = recs.clone();
                let mut cases = account_mutations(&recs);
                cases.extend(request_mutations(&sc.request));
                for i in 0..7 {
                    // the proof buffer: the candidate and the first bytes of the proof only
                    let flips = byte_flips(&recs, i, &[0x01, 0xff]);
                    if i == 0 {
                        cases.extend(flips.into_iter().filter(|c| {
                            let off: usize = c.label.split_whitespace().nth(4).unwrap().parse().unwrap();
                            off < POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + 16
                        }));
                    } else {
                        cases.extend(flips);
                    }
                }
                let mut counts = Counts::default();
                for slot in [150u64, 0, u64::MAX] {
                    SLOT.store(slot, Ordering::SeqCst);
                    for case in &cases {
                        let (recs, data, hold) = case.build(&base_recs, &sc.request);
                        let label = &case.label;
                        let (recs, data, hold) = (&recs, &data, &hold);
                        let program = sc.program;
                        let new = exec(recs, *hold, &|a| stage2(&program, a, data));
                        let old = exec(recs, *hold, &|a| frozen::t_stage2(&program, a, data));
                        assert_eq!(new, old, "{name} immutable={immutable} slot {slot}: {label}");
                        counts.note(&new);
                    }
                }
                SLOT.store(150, Ordering::SeqCst);
                CLOCK_UNSUPPORTED.store(true, Ordering::SeqCst);
                for case in cases.iter().take(80) {
                    let (recs, data, hold) = case.build(&base_recs, &sc.request);
                    let label = &case.label;
                    let (recs, data, hold) = (&recs, &data, &hold);
                    let program = sc.program;
                    let new = exec(recs, *hold, &|a| stage2(&program, a, data));
                    let old = exec(recs, *hold, &|a| frozen::t_stage2(&program, a, data));
                    assert_eq!(new, old, "{name} clock unsupported: {label}");
                    counts.note(&new);
                }
                CLOCK_UNSUPPORTED.store(false, Ordering::SeqCst);
                // stage 1 (rejected in the one-transaction configuration, the checkpoint writer otherwise)
                for data in [&[3u8, 10][..], &[3, 11], &[3, 12], &[], &[3]] {
                    let three: Vec<Rec> = recs.iter().take(3).cloned().collect();
                    for subset in [three, recs.clone()] {
                        let program = sc.program;
                        let new = exec(&subset, None, &|a| stage1(&program, a, data));
                        let old = exec(&subset, None, &|a| frozen::t_stage1(&program, a, data));
                        assert_eq!(new, old, "{name} stage1 {data:?}");
                        counts.note(&new);
                    }
                }
                println!("stage2 entry {name} immutable_deployment={immutable}: {counts:?}");
                total.add(&counts);
            }
        }
        println!("stage2 entry total: {total:?}");
        // the case set is unchanged by the lazy form: the same total as the eager form (116040 on the earlier record)
        #[cfg(feature = "one-tx")]
        assert_eq!(total.cases, 116040, "stage2 entry case count");
        assert!(total.n("InvalidInstructionData") > 0 && total.n("InvalidAccountData") > 0 && total.panics == 0);
    });
}

/// `process`: the dispatch of the rewritten adapter. Under `one-tx` the lifecycle arms (first bytes 4, 5, 6) are
/// compiled out, and the entry's admission gate, which sits in front of `process`, rejects those first bytes.
#[cfg(feature = "one-tx")]
#[test]
fn differential_process_dispatch() {
    with_stubs(|| {
        let sc = Scenario::new(&fixture("transfer-1023"), true);
        let recs = sc.recs().unwrap();
        let mut n = 0usize;
        // requests: process == stage2
        for data in [sc.request.clone(), vec![], b"ASQ8".to_vec(), b"ASQ9".to_vec()] {
            let program = sc.program;
            let a = exec(&recs, None, &|x| process(&program, x, &data));
            let expected = if data.first().copied() == Some(crate::pool_route::CLOSE_CHECKPOINT_TAG) || data == [3, 10] || data == [3, 11] {
                None
            } else {
                Some(exec(&recs, None, &|x| stage2(&program, x, &data)))
            };
            if let Some(e) = expected {
                assert_eq!(a, e);
            }
            n += 1;
        }
        // stage-1 tags
        for data in [[3u8, 10], [3, 11]] {
            let program = sc.program;
            let three: Vec<Rec> = recs.iter().take(3).cloned().collect();
            let a = exec(&three, None, &|x| process(&program, x, &data));
            let e = exec(&three, None, &|x| stage1(&program, x, &data));
            assert_eq!(a, e);
            n += 1;
        }
        // first bytes 4, 5, 6 and any other first byte not otherwise routed: the result of stage 2, and not admitted
        for first in 0..=255u8 {
            for tail in [&[][..], &[0, 1, 2][..], b"SQ8"] {
                let mut data = vec![first];
                data.extend_from_slice(tail);
                let program = sc.program;
                let a = exec(&recs, None, &|x| process(&program, x, &data));
                let routed_elsewhere = first == crate::pool_route::CLOSE_CHECKPOINT_TAG || data == [3, 10] || data == [3, 11];
                if !routed_elsewhere {
                    let e = exec(&recs, None, &|x| stage2(&program, x, &data));
                    assert_eq!(a, e, "first byte {first} tail {tail:?}");
                }
                if (4..=6).contains(&first) {
                    assert!(!crate::pool_route::admitted(&data), "tag {first} is not admitted");
                    assert_eq!(a.result, Ok(Err(ProgramError::InvalidInstructionData)));
                }
                n += 1;
            }
        }
        println!("process dispatch: cases={n}");
    });
}

// ---------------------------------------------------------------------------
// Test 5: decode_lane_from_pool_release (array comparison in place of the iterator `any`)
// ---------------------------------------------------------------------------

#[test]
fn differential_decode_lane_from_pool_release() {
    let mut cases = 0usize;
    let (mut ok, mut err) = (0usize, 0usize);
    let mut cmp = |bytes: &[u8]| {
        let proj = |r: Result<Box<PoolV1PairForestLaneStateV1>, ProgramError>| r.map(|l| encode_pool_v1_pair_forest_lane_state_v1(&l, &EMPTY_ROOTS).ok().map(|b| b.to_vec()));
        let new = catch_unwind(AssertUnwindSafe(|| proj(decode_lane_from_pool_release(bytes)))).map_err(panic_text);
        let old = catch_unwind(AssertUnwindSafe(|| proj(frozen::t_decode_lane(bytes)))).map_err(panic_text);
        assert_eq!(new, old, "length {}", bytes.len());
        cases += 1;
        match new {
            Ok(Ok(_)) => ok += 1,
            _ => err += 1,
        }
    };
    for (_, public) in statements() {
        let sc = Scenario::new(&public, true);
        let good = sc.recs().unwrap()[3].data.clone();
        cmp(&good);
        for len in [0usize, 1, 72, 73, 74, POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES - 1, POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES, good.len() - 1, good.len() + 1, 2 * good.len()] {
            let mut b = good.clone();
            b.resize(len, 0);
            cmp(&b);
            cmp(&b[..len.min(b.len())]);
        }
        for i in 0..good.len() {
            for p in [0x01u8, 0x80, 0xff] {
                let mut b = good.clone();
                b[i] ^= p;
                cmp(&b);
            }
        }
        // the reserved header bytes 73..header: every position set to every value of a small set
        for i in 73..POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES {
            for v in [0u8, 1, 2, 0x7f, 0x80, 0xff] {
                let mut b = good.clone();
                b[i] = v;
                cmp(&b);
            }
        }
    }
    println!("decode_lane_from_pool_release: cases={cases} ok={ok} err={err}");
    assert!(ok > 0 && err > 0);
}

// R2I: failed instructions abort, so return data on those paths is unobservable.
impl PartialEq for Outcome {
    fn eq(&self, other: &Self) -> bool {
        self.result == other.result && self.after == other.after
            && (self.result != Ok(Ok(())) || self.ret == other.ret)
    }
}

#[cfg(feature = "one-tx")]
fn stage2(program: &Pubkey, accounts: &[AccountInfo<'_>], data: &[u8]) -> ProgramResult {
    super::stage2(program, accounts, data).map(|bytes| crate::set_return_data_v1(&bytes))
}

#[cfg(feature = "one-tx")]
fn process(program: &Pubkey, accounts: &[AccountInfo<'_>], data: &[u8]) -> ProgramResult {
    super::process(program, accounts, data).map(|output| {
        if let Some(bytes) = output { crate::set_return_data_v1(&bytes); }
    })
}

#[cfg(feature = "one-tx")]
#[test]
fn r2i_pin_handlers_record_sets_and_seeded_mutants() {
    with_stubs(|| {
        let mut count = 0;
        let mut changed_failures = 0;
        for name in ["transfer-13", "transfer-255", "transfer-1023", "withdrawal-13", "withdrawal-255", "withdrawal-1023"] {
            let scenario = Scenario::new(&fixture(name), true);
            let recs = scenario.recs().unwrap();
            let mut cases = account_mutations(&recs);
            let mut seed = 0x723269u64;
            for i in 0..256 {
                seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
                let account = seed as usize % recs.len();
                if !recs[account].data.is_empty() {
                    let off = (seed >> 8) as usize % recs[account].data.len();
                    cases.push(Case::new(format!("r2i-seeded-{i}"), Mutation::Flip(account,off,1 << (seed % 8))));
                }
            }
            for case in cases {
                let (recs, data, hold) = case.build(&recs, &scenario.request);
                R2I_SETS.lock().unwrap().clear();
                let old = exec(&recs, hold, &|a| super::owned::r2i_reference::stage2(&scenario.program,a,&data));
                let old_sets = R2I_SETS.lock().unwrap().clone();
                R2I_SETS.lock().unwrap().clear();
                let new = exec(&recs, hold, &|a| stage2(&scenario.program,a,&data));
                let new_sets = R2I_SETS.lock().unwrap().clone();
                // Plant a changed result before comparing the real pair.
                let planted = if new.result == Ok(Ok(())) {
                    Ok(Err(ProgramError::Custom(902)))
                } else { Ok(Ok(())) };
                assert_ne!(old.result,planted,"plant escaped");
                assert_eq!(old.result,new.result,"{name}: {}",case.label);
                assert_eq!(old.after,new.after,"{name}: {}",case.label);
                if old.result == Ok(Ok(())) {
                    assert_eq!(old.ret,new.ret);
                    assert_eq!(old_sets,vec![vec![],new.ret.clone()]);
                    assert_eq!(new_sets,vec![new.ret]);
                } else {
                    assert!(new_sets.is_empty());
                    assert!(old_sets.is_empty() || old_sets == vec![Vec::<u8>::new()]);
                    changed_failures += usize::from(old_sets != new_sets);
                }
                count += 1;
            }
        }
        println!("R2I pin handler differential: {count} cases; {changed_failures} failed paths omit clear");
    });
}

#[cfg(feature = "one-tx")]
#[test]
fn r2i_result_value_matches_pin_and_boundary_sets_once() {
    with_stubs(|| {
        for name in ["transfer-13", "transfer-255", "transfer-1023", "withdrawal-13", "withdrawal-255", "withdrawal-1023"] {
            let statement = decode_pool_v1_pair_forest_terminal_statement_v1(&fixture(name)).unwrap();
            R2I_SETS.lock().unwrap().clear();
            let old = super::owned::r2i_reference::emit_result(&statement);
            let sets = R2I_SETS.lock().unwrap().clone();
            R2I_SETS.lock().unwrap().clear();
            let output = super::emit_result(&statement).unwrap();
            let mut planted = output.clone(); planted[0] ^= 1;
            assert_ne!(sets,vec![planted.to_vec()],"planted output mutation escaped");
            assert_eq!(old,Ok(()));
            assert!(R2I_SETS.lock().unwrap().is_empty(),"handler still sets data");
            crate::set_return_data_v1(&output);
            assert_eq!(sets,vec![output.to_vec()]);
            assert_eq!(sets,*R2I_SETS.lock().unwrap());
        }
        // Entry admission errors and the removed stage1 path never set output.
        for data in [&[][..], &[3,10], &[3,11], &[4], b"ASQ8"] {
            R2I_SETS.lock().unwrap().clear();
            assert!(crate::process_r1_cost_probe_instruction(&Pubkey::new_unique(),&[],data).is_err());
            assert!(R2I_SETS.lock().unwrap().is_empty());
        }
        // The boundary preserves an explicit empty set, distinct from no call.
        R2I_SETS.lock().unwrap().clear();
        crate::set_return_data_v1(&[]);
        assert_eq!(*R2I_SETS.lock().unwrap(),vec![Vec::<u8>::new()]);
    });
}

// These real one-tx fixtures bind the deployed Aspis ids. Run with `aspis,no-entrypoint`
// and the Aspis Pool/registry compile-time ids; no-entrypoint changes only the SDK entry macro.
#[cfg(all(feature = "one-tx", feature = "no-entrypoint"))]
#[test]
fn r2i_real_proof_handlers_and_seeded_mutants() {
    fn bytes(s: &str) -> Vec<u8> {
        if s == "-" { return vec![]; }
        assert_eq!(s.len() % 2, 0);
        (0..s.len()/2).map(|i| u8::from_str_radix(&s[2*i..2*i+2],16).unwrap()).collect()
    }
    fn key(s: &str) -> Pubkey { Pubkey::new_from_array(bytes(s).try_into().unwrap()) }
    with_stubs(|| {
        assert_eq!(pool_program_id(), Pubkey::from_str("4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1").unwrap().to_bytes());
        assert_eq!(registry_program_id(), Pubkey::from_str("9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q").unwrap().to_bytes());
        let mut count=0usize;
        let mut accepted=0usize;
        for text in [include_str!("r2i_real_fixtures/transfer.txt"), include_str!("r2i_real_fixtures/withdrawal.txt")] {
            let mut program=Pubkey::default();
            let mut request=vec![];
            let mut expected=vec![];
            let mut records=vec![];
            for line in text.lines().filter(|l| !l.starts_with('#')) {
                let fields: Vec<_>=line.split_whitespace().collect();
                match fields[0] {
                    "program" => program=key(fields[1]),
                    "slot" => SLOT.store(fields[1].parse().unwrap(),Ordering::SeqCst),
                    "request" => request=bytes(fields[1]),
                    "expected" => expected=bytes(fields[1]),
                    "account" => {
                        let mut r=Rec::new(key(fields[1]),key(fields[3]),bytes(fields[5]));
                        r.lamports=fields[2].parse().unwrap();
                        records.push(r);
                    }
                    _ => panic!("unknown fixture field"),
                }
            }
            assert_eq!(records.len(),7);
            let mut seed=0x7232697265616cu64;
            for mutation in 0..=128 {
                let mut recs=records.clone();
                let mut data=request.clone();
                if mutation>0 {
                    seed^=seed<<13; seed^=seed>>7; seed^=seed<<17;
                    if mutation%8==0 { let at=seed as usize%data.len(); data[at]^=1 << (seed%8); }
                    else { let at=seed as usize%recs.len(); if !recs[at].data.is_empty() { let off=(seed>>8) as usize%recs[at].data.len(); recs[at].data[off]^=1 << (seed%8); } }
                }
                R2I_SETS.lock().unwrap().clear();
                let old=exec(&recs,None,&|a| super::owned::r2i_reference::stage2(&program,a,&data));
                let old_sets=R2I_SETS.lock().unwrap().clone();
                R2I_SETS.lock().unwrap().clear();
                let new=exec(&recs,None,&|a| stage2(&program,a,&data));
                let new_sets=R2I_SETS.lock().unwrap().clone();
                let planted=if new.result==Ok(Ok(())) { Ok(Err(ProgramError::Custom(903))) } else { Ok(Ok(())) };
                assert_ne!(old.result,planted,"real-fixture result plant escaped");
                assert_eq!(old.result,new.result,"real fixture mutation {mutation}");
                assert_eq!(old.after,new.after,"real fixture accounts mutation {mutation}");
                if mutation==0 { assert_eq!(new.result,Ok(Ok(()))); assert_eq!(new.ret,expected); }
                if old.result==Ok(Ok(())) {
                    assert_eq!(old.ret,new.ret);
                    assert_eq!(old_sets,vec![vec![],new.ret.clone()]);
                    assert_eq!(new_sets,vec![new.ret]);
                    accepted+=1;
                } else {
                    assert!(new_sets.is_empty());
                    assert!(old_sets.is_empty() || old_sets==vec![Vec::<u8>::new()]);
                }
                count+=1;
            }
        }
        assert_eq!(count,258);
        assert!(accepted>=2);
        println!("R2I real-proof differential: {count} cases; {accepted} accepted; explicit old/new set sequences checked");
    });
}

// Status: target not yet established. Verbatim base bodies, test-only scope.
#[cfg(all(feature = "one-tx", feature = "no-entrypoint"))]
mod r2ib_close_base {
    use super::*;
fn close_checkpoint(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    data: &[u8],
) -> ProgramResult {
    if !crate::pool_route::is_close_checkpoint(data) {
        return Err(ProgramError::InvalidInstructionData);
    }
    if accounts.len() != 2 { // indexed form of `let [checkpoint, base] = accounts else`
        return Err(ProgramError::NotEnoughAccountKeys);
    } let (checkpoint, base) = (&accounts[0], &accounts[1]);
    if *checkpoint.owner != *program_id || !checkpoint.is_writable || checkpoint.executable {
        return Err(ProgramError::InvalidAccountData);
    }
    if !base.is_signer {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let seed = core::str::from_utf8(&data[2..])
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    if Pubkey::create_with_seed(base.key, seed, program_id)? != *checkpoint.key {
        return Err(ProgramError::InvalidSeeds);
    }
    // Checked before any write, so a rejected close leaves both accounts as
    // they were even outside the runtime's rollback.
    let total = match base
        .try_lamports()?
        .checked_add(checkpoint.try_lamports()?)
        { Some(total) => total, None => return Err(ProgramError::ArithmeticOverflow) };
    write_zero_data(checkpoint)?; // the frozen three writes, in order,
    write_lamports(checkpoint, 0)?; // each through an account write boundary
    write_lamports(base, total)?; // (opaque to the translator)
    Ok(())
}
pub(super) fn process(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    data: &[u8],
) -> ProgramResult {
    match data.first().copied() {
        #[cfg(not(feature = "one-tx"))] Some(4) => lifecycle_init(program_id, accounts, data),
        #[cfg(not(feature = "one-tx"))] Some(5) => lifecycle_write(program_id, accounts, data),
        #[cfg(not(feature = "one-tx"))] Some(6) => lifecycle_finalize(program_id, accounts, data),
        Some(crate::pool_route::CLOSE_CHECKPOINT_TAG) => close_checkpoint(program_id, accounts, data),
        _ if data == &[3, 10] || data == &[3, 11] => stage1(program_id, accounts, data),
        _ => stage2(program_id, accounts, data),
    }
}
}

#[cfg(all(feature = "one-tx", feature = "no-entrypoint"))]
#[test]
fn r2ib_successful_close_real_entry_matches_base() {
    with_stubs(|| {
        let program = Pubkey::new_unique();
        let base_key = Pubkey::new_unique();
        let seed = "r2ib-close";
        let checkpoint_key = Pubkey::create_with_seed(&base_key, seed, &program).unwrap();
        let mut checkpoint = Rec::new(checkpoint_key, program, vec![0x5a; 1768]);
        checkpoint.writable = true;
        checkpoint.lamports = 12345;
        let mut base = Rec::new(base_key, solana_program::system_program::id(), vec![]);
        base.signer = true;
        base.writable = true;
        base.lamports = 67890;
        let records = vec![checkpoint, base];
        let mut data = vec![7, seed.len() as u8];
        data.extend_from_slice(seed.as_bytes());
        R2I_SETS.lock().unwrap().clear();
        let old = exec(&records, None, &|a| r2ib_close_base::process(&program, a, &data));
        let old_sets = R2I_SETS.lock().unwrap().clone();
        // Challenge the exact comparator with a set and a failed refund first.
        let matches = |o: &Outcome, sets: &[Vec<u8>]| {
            o.result == old.result && o.after == old.after && o.ret == old.ret && sets == old_sets
        };
        assert!(!matches(&old, &[vec![]]), "extra-set plant escaped");
        let mut planted = exec(&records, None, &|a| r2ib_close_base::process(&program, a, &data));
        planted.after[1].lamports -= 1;
        assert!(!matches(&planted, &old_sets), "refund plant escaped");
        R2I_SETS.lock().unwrap().clear();
        let new = exec(&records, None, &|a| crate::process_r1_cost_probe_instruction(&program, a, &data));
        assert!(matches(&new, &R2I_SETS.lock().unwrap()));
        assert_eq!(new.result, Ok(Ok(())));
        assert!(old_sets.is_empty());
        assert_eq!(new.ret, vec![0x72; 3]);
        assert_eq!(new.after[0].lamports, 0);
        assert!(new.after[0].data.iter().all(|b| *b == 0));
        assert_eq!(new.after[1].lamports, 80235);
        println!("R2IB close: 1 real-entry success; no sets; seeded return buffer and full post-state equal; 2 plants detected");
    });
}
