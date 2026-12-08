//! Status: target not yet established. Effect boundaries for one-approval payment.
use crate::{
    delivery::terminal_with_delivery,
    spend::ProofArtifact,
    terminal::Deployment,
    upload::SelectedUpload,
    Error,
};
use solana_program::{
    hash::Hash, instruction::Instruction, message::AddressLookupTableAccount, pubkey::Pubkey,
};

/// Finalized execution only. RPC timeout/unknown outcome is Err and retains all
/// authority; callers reconcile it before any retry or cleanup.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Finalized {
    Success,
    Rejected,
}

/// A transport signs only the supplied instructions, with one explicit user
/// approval for funding and ephemeral base signatures for the remaining path.
/// execute_batch may submit writes concurrently. It returns after every
/// transaction is finalized, with one permitted exception: a transport may
/// return at `confirmed` for the batches whose effect is checked again before
/// the payment's outcome is known (funding, OPEN and the proof writes, which
/// the read-back and the terminal itself depend on) and for the close, which
/// follows the outcome. The terminal batch is always awaited to finalized: its
/// finalized result alone is the outcome. Retain public signed bytes until the
/// transaction is finalized (not merely confirmed); inspect every transaction
/// for unused-key disclosure in tests.
pub trait Rpc {
    /// Explicit v1 capability gate. Never select an alternate wire plan.
    fn require_transaction_v1(&mut self) -> Result<(), Error> {
        Err(Error::TransactionV1Unsupported)
    }
    /// One approval for an immutable payment and its whole finite session.
    fn approve_payment(
        &mut self,
        _request: &[u8],
        _allowance: u64,
        _calls: u32,
    ) -> Result<(), Error> {
        Err(Error::Failed)
    }
    /// Uses the previously approved delegation; must never prompt again.
    fn fund_authorized(
        &mut self,
        _payer: Pubkey,
        _signer: &SelectedUpload,
        _instructions: &[Instruction],
    ) -> Result<Finalized, Error> {
        Err(Error::Failed)
    }
    fn rent(&mut self, bytes: usize) -> Result<u64, Error>;
    fn slot(&mut self) -> Result<u64, Error>;
    /// An actual ancestor in SlotHashes, e.g. the finalized slot, not the
    /// current bank's own slot (which is not yet in its ancestor list).
    fn recent_slot(&mut self) -> Result<u64, Error>;
    fn wait_until_slot(&mut self, slot: u64) -> Result<(), Error>;
    /// Persist public recovery instructions before any account can be funded.
    fn retain_plan(&mut self, instructions: &[Instruction]) -> Result<(), Error>;
    /// One user signature covers OPEN: funding, both creates and the proof tail.
    fn approve_funding(
        &mut self,
        payer: Pubkey,
        signer: &SelectedUpload,
        instructions: &[Instruction],
    ) -> Result<Finalized, Error>;
    fn execute_batch(
        &mut self,
        batches: &[Vec<Instruction>],
        signer: &SelectedUpload,
        lookup: Option<&AddressLookupTableAccount>,
    ) -> Result<Vec<Finalized>, Error>;
    fn read_owned(&mut self, address: Pubkey, owner: Pubkey) -> Result<Vec<u8>, Error>;
    /// Several `read_owned` calls, results in the order given. The default makes them one at a time; a transport may
    /// make them as one request (one slot), with the same per-account result (owner checked for each account).
    fn read_owned_many(&mut self, addresses: &[Pubkey], owner: Pubkey) -> Vec<Result<Vec<u8>, Error>> {
        addresses.iter().map(|a| self.read_owned(*a, owner)).collect()
    }
    fn balance(&mut self, address: Pubkey) -> Result<u64, Error>;
    fn fee(&mut self, instructions: &[Instruction], payer: Pubkey) -> Result<u64, Error>;
    /// Relayed path only: fund the base (`fund`, paid by `payer`) and run OPEN (`open`, the base's creates and the
    /// proof tail). The default sends them as two transactions, funding first, exactly as before. A transport whose
    /// payer can sign may send `fund` followed by `open` as ONE transaction (payer = fee payer and first signer, base
    /// second): the same instructions in the same order, executed atomically, so either the base is funded and both
    /// accounts exist, or nothing changed. It returns Success only if every instruction succeeded.
    fn fund_and_open(
        &mut self,
        payer: Pubkey,
        signer: &SelectedUpload,
        fund: &[Instruction],
        open: &[Instruction],
    ) -> Result<Finalized, Error> {
        if self.approve_funding(payer, signer, fund)? != Finalized::Success {
            return Err(Error::Failed);
        }
        require_success(self.execute_batch(&[open.to_vec()], signer, None)?, 1)?;
        Ok(Finalized::Success)
    }
}

/// V1 only, with the session base as sole signer. Unsupported transports must
/// return TransactionV1Unsupported; no alternate upload plan is available.
pub fn signed_transaction(
    instructions: &[Instruction],
    signer: &SelectedUpload,
    blockhash: [u8; 32],
    lookup: Option<&AddressLookupTableAccount>,
) -> Result<Vec<u8>, Error> {
    if lookup.is_some() {
        return Err(Error::TransactionV1LookupForbidden);
    }
    let m = crate::transaction_v1::message(instructions, signer.base(), blockhash)?;
    if m.header().num_required_signatures != 1
        || m.static_account_keys()[0].as_ref() != signer.base().as_ref()
    {
        return Err(Error::InvalidBinding);
    }
    let sig = signer.sign(&m.serialize());
    crate::transaction_v1::wire(m, vec![sig])
}

/// Upload after successful proving. There is no API accepting a failed prover
/// result, an arbitrary key list, or modified request fields. The base is funded
/// by one approval; the caller's explicit reserve bounds additional fees/rent.
/// A finalized rejected terminal requires a fresh PreparedSpend::prove call.
/// This function consumes the artifact, preventing accidental cached re-submit.
#[allow(clippy::too_many_arguments)]
pub fn submit(
    rpc: &mut impl Rpc,
    artifact: ProofArtifact,
    deployment: &Deployment,
    retained_payer: Pubkey,
    verifier_checkpoint: Pubkey,
    resources: &[Instruction],
    reserve_lamports: u64,
) -> Result<Finalized, Error> {
    submit_inner(
        rpc,
        artifact,
        deployment,
        retained_payer,
        verifier_checkpoint,
        resources,
        reserve_lamports,
        None,
        None,
    )
}

/// Submission from a previously approved, bounded session.
#[allow(clippy::too_many_arguments)]
pub fn submit_session(
    session: &mut crate::session::PaymentSession,
    rpc: &mut impl Rpc,
    artifact: ProofArtifact,
    deployment: &Deployment,
    retained_payer: Pubkey,
    verifier_checkpoint: Pubkey,
    resources: &[Instruction],
    reserve_lamports: u64,
) -> Result<Finalized, Error> {
    session.budget.consume_artifact(&artifact, retained_payer)?;
    submit_inner(
        rpc,
        artifact,
        deployment,
        retained_payer,
        verifier_checkpoint,
        resources,
        reserve_lamports,
        Some(&mut session.budget),
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn submit_inner(
    rpc: &mut impl Rpc,
    artifact: ProofArtifact,
    deployment: &Deployment,
    retained_payer: Pubkey,
    verifier_checkpoint: Pubkey,
    resources: &[Instruction],
    reserve_lamports: u64,
    session: Option<&mut crate::session::SessionBudget>,
    relayed: Option<&crate::relayer::PublicationRequest>,
) -> Result<Finalized, Error> {
    let signer = artifact.upload();
    // Retain the old argument for source compatibility; a payment now owns its
    // verifier buffer, derived from the same already-public selected seed.
    let _ = verifier_checkpoint;
    let verifier_checkpoint =
        Pubkey::create_with_seed(&signer.base(), signer.seed(), &deployment.verifier)
            .map_err(|_| Error::InvalidBinding)?;
    if retained_payer == signer.base() {
        return Err(Error::InvalidBinding);
    }
    validate_resources(resources)?;
    if !resources
        .iter()
        .any(|ix| ix.data == [vec![1], 262144u32.to_le_bytes().to_vec()].concat())
    {
        return Err(Error::InvalidBinding);
    }
    rpc.require_transaction_v1()?;
    // Finish all pure validation before even asking for funding.
    let pair = if let Some(request) = relayed {
        request.terminal_pair(&artifact, deployment, verifier_checkpoint)?
    } else { terminal_with_delivery(
        &artifact,
        deployment,
        signer.base(),
        verifier_checkpoint,
        0,
    )? };
    let mut terminal = resources.to_vec();
    terminal.extend(pair);
    signed_transaction(&terminal, signer, [1; 32], None)?;
    let mut writes = signer.writes(artifact.proof())?;
    let tail = if artifact.proof().len() % crate::upload::WRITE_CHUNK != 0 {
        writes.pop()
    } else {
        None
    };
    let rent = rpc.rent(artifact.proof().len())?;
    let checkpoint_rent = rpc.rent(1768)?;
    let funding = rent
        .checked_add(checkpoint_rent)
        .and_then(|v| v.checked_add(reserve_lamports))
        .ok_or(Error::InvalidValue)?;
    let create = signer.create(signer.base(), rent, artifact.proof().len())?;
    #[allow(deprecated)]
    let create_checkpoint = solana_program::system_instruction::create_account_with_seed(
        &signer.base(),
        &verifier_checkpoint,
        &signer.base(),
        signer.seed(),
        checkpoint_rent,
        1768,
        &deployment.verifier,
    );
    #[allow(deprecated)]
    let fund =
        solana_program::system_instruction::transfer(&retained_payer, &signer.base(), funding);
    let mut funding_instructions = if relayed.is_some() {
        vec![create.clone(), create_checkpoint.clone()]
    } else { vec![fund.clone(), create.clone(), create_checkpoint.clone()] };
    if let Some(tail) = tail {
        funding_instructions.push(tail);
    }
    // Size/keys checked before asking the user to sign OPEN.
    let open = crate::transaction_v1::message(&funding_instructions, retained_payer, [1; 32])?;
    crate::transaction_v1::wire(
        open.clone(),
        vec![[0; 64]; usize::from(open.header().num_required_signatures)],
    )?;
    rpc.retain_plan(&[create, create_checkpoint])?;
    // Authenticate public lane/page state before any upload or funding. A relayed request was checked once by its
    // caller (`PublicationRequest::submit` or `preflight`) before this call, with nothing sent since.
    if relayed.is_none() {
        crate::keeper::check_output_lane(
            rpc,
            deployment,
            artifact.request(),
            artifact.next_pair_index(),
        )?;
    }
    let approved = if relayed.is_some() {
        rpc.fund_and_open(retained_payer, signer, &[fund], &funding_instructions)?
    } else if let Some(session) = session {
        let fee = rpc.fee(&funding_instructions, retained_payer)?;
        session.debit(funding.checked_add(fee).ok_or(Error::SessionAllowance)?)?;
        rpc.fund_authorized(retained_payer, signer, &funding_instructions)?
    } else {
        rpc.approve_funding(retained_payer, signer, &funding_instructions)?
    };
    if approved != Finalized::Success {
        return Err(Error::Failed);
    }
    let batches: Vec<_> = writes.into_iter().map(|ix| vec![ix]).collect();
    require_success(rpc.execute_batch(&batches, signer, None)?, batches.len())?;
    if rpc.read_owned(signer.address(), signer.program())? != artifact.proof() {
        return Err(Error::Failed);
    }
    let result = rpc.execute_batch(&[terminal], signer, None)?;
    if result.len() != 1 {
        return Err(Error::Failed);
    }
    // Known finalized result: selected proof can be safely closed in either case.
    // On any ambiguous transport error above, retain the base and funded account.
    let mut close_data = vec![7, 32];
    close_data.extend_from_slice(signer.seed().as_bytes());
    let close_checkpoint = Instruction {
        program_id: deployment.verifier,
        accounts: vec![
            solana_program::instruction::AccountMeta::new(verifier_checkpoint, false),
            solana_program::instruction::AccountMeta::new(signer.base(), true),
        ],
        data: close_data,
    };
    let balance = rpc
        .balance(signer.base())?
        .checked_add(rpc.balance(signer.address())?)
        .and_then(|v| v.checked_add(checkpoint_rent))
        .ok_or(Error::Failed)?;
    #[allow(deprecated)]
    let provisional =
        solana_program::system_instruction::transfer(&signer.base(), &retained_payer, balance);
    let mut close = vec![signer.close(), close_checkpoint, provisional];
    let fee = rpc.fee(&close, signer.base())?;
    #[allow(deprecated)]
    {
        close[2] = solana_program::system_instruction::transfer(
            &signer.base(),
            &retained_payer,
            balance.checked_sub(fee).ok_or(Error::Failed)?,
        );
    }
    require_success(rpc.execute_batch(&[close], signer, None)?, 1)?;
    if rpc.balance(signer.address())? != 0
        || rpc.balance(verifier_checkpoint)? != 0
        || rpc.balance(signer.base())? != 0
    {
        return Err(Error::Failed);
    }
    Ok(result[0])
}
fn require_success(results: Vec<Finalized>, count: usize) -> Result<(), Error> {
    if results.len() != count || results.iter().any(|x| *x != Finalized::Success) {
        return Err(Error::Failed);
    }
    Ok(())
}

/// The pinned verifier's allocator is fixed at 256 KiB. Request that frame
/// explicitly; the runtime default is 32 KiB. Resource ordinals remain bound
/// by terminal_with_delivery. A low unit limit is allowed for rejection tests.
pub fn terminal_resources(compute_units: u32) -> Result<Vec<Instruction>, Error> {
    let program_id = solana_program::pubkey!("ComputeBudget111111111111111111111111111111");
    let instructions = vec![
        Instruction {
            program_id,
            accounts: vec![],
            data: [vec![1], 262144u32.to_le_bytes().to_vec()].concat(),
        },
        Instruction {
            program_id,
            accounts: vec![],
            data: [vec![2], compute_units.to_le_bytes().to_vec()].concat(),
        },
    ];
    validate_resources(&instructions)?;
    Ok(instructions)
}

/// Only canonical compute-unit/heap resource instructions may precede ASC8.
/// Arbitrary instructions would enlarge the observable honest-wallet transcript.
pub fn validate_resources(resources: &[Instruction]) -> Result<(), Error> {
    let budget = solana_program::pubkey!("ComputeBudget111111111111111111111111111111");
    let mut seen = [false; 3];
    for ix in resources {
        if ix.program_id != budget || !ix.accounts.is_empty() || ix.data.len() != 5 {
            return Err(Error::InvalidBinding);
        }
        let tag = usize::from(ix.data[0]);
        if tag != 1 && tag != 2 {
            return Err(Error::InvalidBinding);
        }
        if seen[tag] {
            return Err(Error::InvalidBinding);
        }
        seen[tag] = true;
        let value = u32::from_le_bytes(
            ix.data[1..5]
                .try_into()
                .map_err(|_| Error::InvalidBinding)?,
        );
        if (tag == 1 && (!(32768..=262144).contains(&value) || value % 1024 != 0))
            || (tag == 2 && !(1..=1_400_000).contains(&value))
        {
            return Err(Error::InvalidBinding);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{notes::generate_note, ChangeNoteKey};
    use aspis_core::field::M31;
    use aspis_statement::pool_v1::*;
    use crate::delivery::Delivery;
    // The ciphertexts are sealed before proving and travel in the artifact; these shims keep the
    // historical test call shapes (the passed notes are no longer used to encrypt at submit time).
    #[allow(clippy::too_many_arguments)]
    fn submit(
        rpc: &mut impl Rpc,
        artifact: ProofArtifact,
        deployment: &Deployment,
        payer: Pubkey,
        checkpoint: Pubkey,
        _recipient: Option<Delivery<'_>>,
        _change: Delivery<'_>,
        resources: &[Instruction],
        reserve: u64,
    ) -> Result<Finalized, Error> {
        super::submit(rpc, artifact, deployment, payer, checkpoint, resources, reserve)
    }
    #[allow(clippy::too_many_arguments)]
    fn submit_inner(
        rpc: &mut impl Rpc,
        artifact: ProofArtifact,
        deployment: &Deployment,
        payer: Pubkey,
        checkpoint: Pubkey,
        _recipient: Option<Delivery<'_>>,
        _change: Option<Delivery<'_>>,
        resources: &[Instruction],
        reserve: u64,
        session: Option<&mut crate::session::SessionBudget>,
        relayed: Option<&crate::relayer::PublicationRequest>,
    ) -> Result<Finalized, Error> {
        super::submit_inner(rpc, artifact, deployment, payer, checkpoint, resources, reserve, session, relayed)
    }
    fn terminal_with_delivery(
        artifact: &ProofArtifact,
        deployment: &Deployment,
        payer: Pubkey,
        checkpoint: Pubkey,
        _recipient: Option<Delivery<'_>>,
        _change: Delivery<'_>,
        ordinal: u16,
    ) -> Result<[Instruction; 2], Error> {
        super::terminal_with_delivery(artifact, deployment, payer, checkpoint, ordinal)
    }
    struct Mock {
        trace: Vec<Vec<u8>>,
        proof: Vec<u8>,
        public_accounts: Vec<(Pubkey, Vec<u8>)>,
        proof_address: Pubkey,
        base: Pubkey,
        proof_balance: u64,
        base_balance: u64,
        terminal: Finalized,
        corrupt: bool,
        uncertain: bool,
        approvals: usize,
        v1: bool,
        batch_sizes: Vec<usize>,
    }
    impl Rpc for Mock {
        fn require_transaction_v1(&mut self) -> Result<(), Error> {
            if self.v1 {
                Ok(())
            } else {
                Err(Error::TransactionV1Unsupported)
            }
        }
        fn approve_payment(&mut self, _: &[u8], _: u64, _: u32) -> Result<(), Error> {
            self.approvals += 1;
            Ok(())
        }
        fn fund_authorized(
            &mut self,
            payer: Pubkey,
            signer: &SelectedUpload,
            instructions: &[Instruction],
        ) -> Result<Finalized, Error> {
            let approvals = self.approvals;
            let result = self.approve_funding(payer, signer, instructions);
            self.approvals = approvals;
            result
        }
        fn slot(&mut self) -> Result<u64, Error> {
            Ok(100)
        }
        fn recent_slot(&mut self) -> Result<u64, Error> {
            Ok(68)
        }
        fn wait_until_slot(&mut self, _: u64) -> Result<(), Error> {
            panic!("payment must never wait for ALT activation/deactivation")
        }
        fn retain_plan(&mut self, _: &[Instruction]) -> Result<(), Error> {
            Ok(())
        }
        fn rent(&mut self, _: usize) -> Result<u64, Error> {
            Ok(10000)
        }
        fn approve_funding(
            &mut self,
            _: Pubkey,
            s: &SelectedUpload,
            ixs: &[Instruction],
        ) -> Result<Finalized, Error> {
            self.approvals += 1;
            self.base = s.base();
            self.base_balance = 1_000_000;
            let payer = Pubkey::new_from_array(
                ed25519_dalek::SigningKey::from_bytes(&[14; 32])
                    .verifying_key()
                    .to_bytes(),
            );
            let m = crate::transaction_v1::message(ixs, payer, [1; 32])?;
            use ed25519_dalek::Signer;
            let bytes = m.serialize();
            let user = ed25519_dalek::SigningKey::from_bytes(&[14; 32])
                .sign(&bytes)
                .to_bytes();
            self.trace
                .push(crate::transaction_v1::wire(m, vec![user, s.sign(&bytes)])?); // WALLET7 user signature plant point
            Ok(Finalized::Success)
        }
        fn execute_batch(
            &mut self,
            batches: &[Vec<Instruction>],
            s: &SelectedUpload,
            lookup: Option<&AddressLookupTableAccount>,
        ) -> Result<Vec<Finalized>, Error> {
            self.batch_sizes.push(batches.len());
            let mut results = Vec::new();
            for batch in batches {
                self.trace
                    .push(signed_transaction(batch, s, [1; 32], lookup)?);
                let mut result = Finalized::Success;
                for ix in batch {
                    if ix.program_id == s.program() && ix.data[0] == 2 {
                        self.proof_balance = 0;
                    } else if ix.data.starts_with(b"ASQ8") {
                        if self.uncertain {
                            return Err(Error::Failed);
                        }
                        result = self.terminal;
                    } else if ix.program_id == Pubkey::default()
                        && ix.data.starts_with(&2u32.to_le_bytes())
                    {
                        self.base_balance = 0;
                    }
                }
                results.push(result);
            }
            Ok(results)
        }
        fn read_owned(&mut self, address: Pubkey, _: Pubkey) -> Result<Vec<u8>, Error> {
            if let Some((_, bytes)) = self.public_accounts.iter().find(|(key, _)| *key == address) {
                return Ok(bytes.clone());
            }
            if self.corrupt {
                Ok(vec![0])
            } else {
                Ok(self.proof.clone())
            }
        }
        fn balance(&mut self, a: Pubkey) -> Result<u64, Error> {
            Ok(if a == self.proof_address {
                self.proof_balance
            } else if a == self.base {
                self.base_balance
            } else {
                0
            })
        }
        fn fee(&mut self, _: &[Instruction], _: Pubkey) -> Result<u64, Error> {
            Ok(5000)
        }
    }
    fn fixture() -> (
        ProofArtifact,
        Deployment,
        crate::NoteOpeningV1,
        ChangeNoteKey,
        Mock,
    ) {
        let d = Deployment {
            pool: Pubkey::new_from_array([1; 32]),
            mint: Pubkey::new_from_array([2; 32]),
            registry_program: Pubkey::new_from_array([3; 32]),
            verifier: Pubkey::new_from_array([5; 32]),
            token_program: Pubkey::new_from_array([6; 32]),
        };
        let note = generate_note(100, 77).unwrap();
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [10; 32],
            verifier_release: [11; 32],
            pool_program: d.pool.to_bytes(),
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(PoolV1WithdrawalPublicV1 {
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: [0; 32],
                pool: aspis_pool::pool_v1_pair_forest_master_address(&d.pool, &d.mint)
                    .0
                    .to_bytes(),
                deployment_domain: [7; 32],
                anchor_sequence: 1,
                anchor_root: [M31(8); 8],
                nullifier: [M31(9); 8],
                asset_id: M31(77),
                amount: 100,
                destination_token_account: [12; 32],
                change_commitment: note.commitment(),
            }),
        };
        let proof = vec![42; 1701];
        let artifact = crate::spend::test_artifact(request, proof.clone());
        let id = pool_v1_pair_forest_output_lane_v1(request.public.nullifier()).unwrap();
        let master = aspis_pool::pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
        let (lane_address, bump) =
            aspis_pool::pool_v1_pair_forest_lane_address(&d.pool, &master, id).unwrap();
        let root = aspis_pool::POOL_V1_PAIR_EMPTY_ROOTS[20];
        let lane = PoolV1PairForestLaneStateV1 {
            bump,
            master: master.to_bytes(),
            lane_id: id,
            tree: IncrementalMerkleTreeV1 {
                next_leaf_index: 20,
                root,
                frontier: core::array::from_fn(|i| aspis_pool::POOL_V1_PAIR_EMPTY_ROOTS[i]),
            },
        };
        let mut page = vec![0; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES];
        root_history::initialize_root_history_page_bytes_v1(
            &mut page,
            lane_address.to_bytes(),
            0,
            &vec![root; 21],
        )
        .unwrap();
        let public_accounts = vec![
            (
                lane_address,
                encode_pool_v1_pair_forest_lane_state_v1(
                    &lane,
                    &aspis_pool::POOL_V1_PAIR_EMPTY_ROOTS,
                )
                .unwrap()
                .to_vec(),
            ),
            (
                aspis_pool::pool_v1_root_page_address(&d.pool, &lane_address, 0).0,
                page,
            ),
        ];
        let mock = Mock {
            public_accounts,
            trace: Vec::new(),
            proof,
            proof_address: artifact.upload().address(),
            base: artifact.upload().base(),
            proof_balance: 10000,
            base_balance: 0,
            terminal: Finalized::Success,
            corrupt: false,
            uncertain: false,
            approvals: 0,
            v1: true,
            batch_sizes: Vec::new(),
        };
        let ck = ChangeNoteKey::from_bytes([13; 32]);
        (
            artifact,
            d,
            NoteOpeningV1::new(*note.opening().owner_key(), 100, 77, *note.opening().salt())
                .unwrap(),
            ck,
            mock,
        )
    }
    #[test]
    fn wallet6_session_call_cap() {
        let (artifact, _, _, _, mut rpc) = fixture();
        let payer = Pubkey::new_from_array(
            ed25519_dalek::SigningKey::from_bytes(&[14; 32])
                .verifying_key()
                .to_bytes(),
        );
        assert!(matches!(
            crate::session::SessionBudget::approve(&mut rpc, *artifact.request(), payer, 100, 3),
            Err(Error::ProverCallBudgetExceeded)
        ));
        for calls in [1, 2, 3] {
            let prepared =
                crate::spend::entry_failure_tests::redemption_budget(1, 1, 0, 2).unwrap();
            let result =
                crate::session::PaymentSession::approve(&mut rpc, prepared, payer, 100, calls);
            if calls == 3 {
                assert!(matches!(result, Err(Error::ProverCallBudgetExceeded)));
            } else {
                assert!(result.is_ok());
            }
        }
        assert_eq!(rpc.approvals, 2);
    }
    use crate::NoteOpeningV1;
    fn run(
        mock: &mut Mock,
        artifact: ProofArtifact,
        d: &Deployment,
        n: &NoteOpeningV1,
        k: &ChangeNoteKey,
    ) -> Result<Finalized, Error> {
        submit(
            mock,
            artifact,
            d,
            Pubkey::new_from_array(
                ed25519_dalek::SigningKey::from_bytes(&[14; 32])
                    .verifying_key()
                    .to_bytes(),
            ),
            Pubkey::new_from_array([15; 32]),
            None,
            Delivery {
                opening: n,
                change_key: k,
            },
            &terminal_resources(1_400_000).unwrap(),
            1_000_000,
        )
    }
    #[test]
    fn session_one_approval_reproof_binding_budget_and_allowance() {
        let (a, d, n, k, mut m) = fixture();
        let request = *a.request();
        let payer = Pubkey::new_from_array(
            ed25519_dalek::SigningKey::from_bytes(&[14; 32])
                .verifying_key()
                .to_bytes(),
        );
        let mut session =
            crate::session::SessionBudget::approve(&mut m, request, payer, 3_000_000, 2).unwrap();
        for rejected in [true, false] {
            session.begin_call().unwrap();
            let a = crate::spend::test_artifact(request, m.proof.clone());
            session.record_test_artifact(&a);
            assert_eq!(
                session.consume_artifact(&a, Pubkey::new_unique()),
                Err(Error::InvalidBinding)
            );
            let mut changed = request;
            if let PoolV1PairForestTerminalPaymentV1::Withdrawal(ref mut p) = changed.public {
                p.amount += 1;
            }
            let wrong = crate::spend::test_artifact(changed, m.proof.clone());
            assert_eq!(
                session.consume_artifact(&wrong, payer),
                Err(Error::InvalidBinding)
            );
            session.consume_artifact(&a, payer).unwrap();
            assert_eq!(
                session.consume_artifact(&a, payer),
                Err(Error::InvalidBinding)
            );
            m.terminal = if rejected {
                Finalized::Rejected
            } else {
                Finalized::Success
            };
            let result = submit_inner(
                &mut m,
                a,
                &d,
                payer,
                Pubkey::new_from_array([15; 32]),
                None,
                Some(Delivery {
                    opening: &n,
                    change_key: &k,
                }),
                &terminal_resources(1_400_000).unwrap(),
                1_000_000,
                Some(&mut session),
                None,
            );
            assert_eq!(result, Ok(m.terminal));
        }
        assert_eq!(session.begin_call(), Err(Error::ReproofLimit));
        assert_eq!(m.approvals, 1);
        // Exhausted allowance fails before funding even though a proof exists.
        let a = crate::spend::test_artifact(request, m.proof.clone());
        let mut tiny =
            crate::session::SessionBudget::approve(&mut m, request, payer, 1, 1).unwrap();
        let before = m.trace.len();
        assert_eq!(
            submit_inner(
                &mut m,
                a,
                &d,
                payer,
                Pubkey::new_from_array([15; 32]),
                None,
                Some(Delivery {
                    opening: &n,
                    change_key: &k
                }),
                &terminal_resources(1_400_000).unwrap(),
                1_000_000,
                Some(&mut tiny),
                None,
            ),
            Err(Error::SessionAllowance)
        );
        assert_eq!(m.trace.len(), before);
    }
    #[test]
    fn keeper_missing_page_stops_before_funding_and_upload() {
        for transfer in [false, true] {
            let (a, d, n, k, mut m) = fixture();
            let mut request = *a.request();
            if transfer {
                if let PoolV1PairForestTerminalPaymentV1::Withdrawal(p) = request.public {
                    request.public = PoolV1PairForestTerminalPaymentV1::PrivateTransfer(
                        PoolV1PrivateTransferPublicV1 {
                            fee_amount: 0,
                            fee_payout_token_account: [0; 32],
                            delivery_digest: [0; 32],
                            pool: p.pool,
                            deployment_domain: p.deployment_domain,
                            anchor_sequence: p.anchor_sequence,
                            anchor_root: p.anchor_root,
                            nullifier: p.nullifier,
                            asset_id: p.asset_id,
                            recipient_commitment: p.change_commitment,
                            change_commitment: p.change_commitment,
                        },
                    );
                }
            }
            let a = crate::spend::test_artifact(request, m.proof.clone());
            m.public_accounts.pop();
            let before = m.trace.len();
            let result = submit(
                &mut m,
                a,
                &d,
                Pubkey::new_from_array(
                    ed25519_dalek::SigningKey::from_bytes(&[14; 32])
                        .verifying_key()
                        .to_bytes(),
                ),
                Pubkey::new_from_array([15; 32]),
                if transfer {
                    Some(Delivery {
                        opening: &n,
                        change_key: &k,
                    })
                } else {
                    None
                },
                Delivery {
                    opening: &n,
                    change_key: &k,
                },
                &terminal_resources(1_400_000).unwrap(),
                1_000_000,
            );
            assert_eq!(result, Err(Error::OutputLaneUnprovisioned));
            assert_eq!(m.trace.len(), before);
            assert_eq!(m.approvals, 0);
        }
    }
    fn real_length_fixture() -> (
        ProofArtifact,
        Deployment,
        NoteOpeningV1,
        ChangeNoteKey,
        Mock,
    ) {
        let (a, d, n, k, mut m) = fixture();
        // Library frame_for_publication adds the encoded 688-byte afterstate;
        // retained WALLET-5 create-account space is 56503, body is 55815.
        m.proof = vec![42; POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + 55815];
        let a = crate::spend::test_artifact(*a.request(), m.proof.clone());
        m.proof_address = a.upload().address();
        m.base = a.upload().base();
        (a, d, n, k, m)
    }
    fn decode(w: &[u8]) -> solana_transaction_v1::versioned::VersionedTransaction {
        wincode::deserialize(w).unwrap()
    }
    #[test]
    fn wallet7_transaction_count_and_plan() {
        let (a, d, n, k, mut m) = real_length_fixture();
        assert_eq!(a.proof().len(), 56503);
        assert_eq!(a.proof().len() / crate::upload::WRITE_CHUNK, 15);
        assert_eq!(a.proof().len() % crate::upload::WRITE_CHUNK, 58);
        let base = a.upload().base();
        assert_eq!(run(&mut m, a, &d, &n, &k), Ok(Finalized::Success));
        assert_eq!(
            m.batch_sizes,
            [15, 1, 1],
            "one batch of full writes, then settle and close"
        );
        assert_eq!(m.trace.len(), 18, "OPEN + 15 full writes + settle + close");
        let open = decode(&m.trace[0]);
        assert_eq!(open.message.instructions().len(), 4); // transfer, both creates, tail
        let instructions = open.message.instructions();
        let tail = &instructions[3].data;
        assert_eq!(tail.len(), 38 + 58);
        assert_eq!(
            u32::from_le_bytes(tail[34..38].try_into().unwrap()),
            15 * 3763
        );
        let hashes: Vec<_> = m.trace[1..16]
            .iter()
            .map(|w| {
                let t = decode(w);
                assert_eq!(t.message.header().num_required_signatures, 1);
                assert_eq!(t.message.static_account_keys()[0].as_ref(), base.as_ref());
                assert_eq!(t.message.instructions()[0].data.len(), 38 + 3763);
                assert!(w.len() > 1232); // detection control: v1 upload cannot fit classic
                t.message.recent_blockhash().to_bytes()
            })
            .collect();
        assert!(hashes.iter().all(|h| *h == hashes[0]));
        let settle = decode(&m.trace[16]);
        assert_eq!(settle.message.instructions().len(), 2); // ASC8 / ASQ8, config carries resources
        assert_eq!(decode(&m.trace[17]).message.instructions().len(), 3); // both closes + sweep
        assert_eq!(m.proof_balance, 0);
        assert_eq!(m.base_balance, 0);
        println!("wallet7 uploaded=56503 split=15x3763+58 total=18 session=17 settle_wire={} settle_keys={}",m.trace[16].len(),settle.message.static_account_keys().len());
    }
    #[test]
    fn wallet7_one_user_signature_whole_payment() {
        let (a, d, n, k, mut m) = real_length_fixture();
        let payer = Pubkey::new_from_array(
            ed25519_dalek::SigningKey::from_bytes(&[14; 32])
                .verifying_key()
                .to_bytes(),
        );
        run(&mut m, a, &d, &n, &k).unwrap();
        let mut user_signatures = 0;
        for wire in &m.trace {
            let tx = decode(wire);
            let message = tx.message.serialize();
            for (key, sig) in tx.message.static_account_keys().iter().zip(&tx.signatures) {
                let key_bytes: [u8; 32] = key.as_ref().try_into().unwrap();
                let verifying = ed25519_dalek::VerifyingKey::from_bytes(&key_bytes).unwrap();
                let sig_bytes: [u8; 64] = sig.as_ref().try_into().unwrap();
                verifying
                    .verify_strict(&message, &ed25519_dalek::Signature::from_bytes(&sig_bytes))
                    .unwrap();
                if key.as_ref() == payer.as_ref() {
                    user_signatures += 1;
                }
            }
        }
        assert_eq!(user_signatures, 1, "only OPEN may carry a user signature");
    }
    #[test]
    fn wallet7_static_settle_transfer_with_rollover() {
        let (a, d, n, k, _) = real_length_fixture();
        let mut request = *a.request();
        if let PoolV1PairForestTerminalPaymentV1::Withdrawal(p) = request.public {
            request.public =
                PoolV1PairForestTerminalPaymentV1::PrivateTransfer(PoolV1PrivateTransferPublicV1 {
                    fee_amount: 0,
                    fee_payout_token_account: [0; 32],
                    delivery_digest: [0; 32],
                    pool: p.pool,
                    deployment_domain: p.deployment_domain,
                    anchor_sequence: p.anchor_sequence,
                    anchor_root: p.anchor_root,
                    nullifier: p.nullifier,
                    asset_id: p.asset_id,
                    recipient_commitment: p.change_commitment,
                    change_commitment: p.change_commitment,
                });
        }
        let a = crate::spend::test_artifact_at(request, vec![42; 56503], 255);
        let cp =
            Pubkey::create_with_seed(&a.upload().base(), a.upload().seed(), &d.verifier).unwrap();
        let ixs = terminal_with_delivery(
            &a,
            &d,
            a.upload().base(),
            cp,
            Some(Delivery {
                opening: &n,
                change_key: &k,
            }),
            Delivery {
                opening: &n,
                change_key: &k,
            },
            0,
        )
        .unwrap();
        let wire = signed_transaction(&ixs, a.upload(), [1; 32], None).unwrap();
        let tx = decode(&wire);
        assert!(wire.len() <= crate::transaction_v1::MAX_SIGNED_TRANSACTION_WIRE_BYTES_V1);
        assert!(tx.message.static_account_keys().len() <= 64);
        println!(
            "wallet7 transfer_rollover_settle_wire={} keys={}",
            wire.len(),
            tx.message.static_account_keys().len()
        );
    }
    #[test]
    fn wallet7_wire_limit_and_explicit_refusal() {
        let (a, d, n, k, mut m) = real_length_fixture();
        let write = a.upload().writes(a.proof()).unwrap().remove(0);
        let wire = signed_transaction(&[write], a.upload(), [1; 32], None).unwrap();
        assert!(wire.len() <= crate::transaction_v1::MAX_SIGNED_TRANSACTION_WIRE_BYTES_V1);
        println!("wallet7 full_write_wire={}", wire.len());
        m.v1 = false;
        assert_eq!(
            run(&mut m, a, &d, &n, &k),
            Err(Error::TransactionV1Unsupported)
        );
        assert!(m.trace.is_empty());
        assert_eq!(m.approvals, 0);
    }

    #[test]
    fn b1_submission_one_approval_upload_readback_terminal_close_refund() {
        let (a, d, n, k, mut m) = fixture();
        assert_eq!(run(&mut m, a, &d, &n, &k), Ok(Finalized::Success));
        assert_eq!(m.approvals, 1);
        assert_eq!(m.proof_balance, 0);
        assert_eq!(m.base_balance, 0);
        assert!(m.trace.iter().any(|b| b.windows(4).any(|w| w == b"ASC8")));
        assert!(m.trace.iter().any(|b| b.windows(4).any(|w| w == b"ASQ8")));
        // Synthetic proof fits entirely into OPEN.
        assert_eq!(m.trace.len(), 3);
    }
    #[test]
    fn r2_bad_binding_is_empty_public_transcript() {
        let (a, mut d, n, k, mut m) = fixture();
        d.pool = Pubkey::new_from_array([99; 32]);
        assert_eq!(run(&mut m, a, &d, &n, &k), Err(Error::InvalidBinding));
        assert!(m.trace.is_empty());
        assert_eq!(m.approvals, 0);
    }
    #[test]
    fn b1_corrupt_readback_never_submits_terminal_and_retains_authority() {
        let (a, d, n, k, mut m) = fixture();
        m.corrupt = true;
        assert_eq!(run(&mut m, a, &d, &n, &k), Err(Error::Failed));
        assert!(!m.trace.iter().any(|b| b.windows(4).any(|w| w == b"ASQ8")));
        assert_eq!(m.proof_balance, 10000);
    }
    #[test]
    fn p1_finalized_rejection_refunds_but_unknown_outcome_retains() {
        let (a, d, n, k, mut m) = fixture();
        m.terminal = Finalized::Rejected;
        assert_eq!(run(&mut m, a, &d, &n, &k), Ok(Finalized::Rejected));
        assert_eq!(m.proof_balance, 0);
        let (a, d, n, k, mut m) = fixture();
        m.uncertain = true;
        assert_eq!(run(&mut m, a, &d, &n, &k), Err(Error::Failed));
        assert_eq!(m.proof_balance, 10000);
        assert_ne!(m.base_balance, 0);
    }
    #[test]
    fn b1_pinned_heap_frame_is_required_before_funding() {
        let resources = terminal_resources(1_400_000).unwrap();
        assert_eq!(
            resources[0].data,
            [vec![1], 262144u32.to_le_bytes().to_vec()].concat()
        );
        assert!(include_str!("../../../programs/r1-cost-probe/src/lib.rs").contains("len:256*1024"));
        let (a, d, n, k, mut m) = fixture();
        let result = submit(
            &mut m,
            a,
            &d,
            Pubkey::new_from_array(
                ed25519_dalek::SigningKey::from_bytes(&[14; 32])
                    .verifying_key()
                    .to_bytes(),
            ),
            Pubkey::new_from_array([15; 32]),
            None,
            Delivery {
                opening: &n,
                change_key: &k,
            },
            &resources[1..],
            1_000_000,
        );
        assert_eq!(result, Err(Error::InvalidBinding));
        assert_eq!(m.approvals, 0);
        assert!(m.trace.is_empty());
    }
    #[test]
    fn b1_only_resource_instructions_precede_delivery() {
        let b = solana_program::pubkey!("ComputeBudget111111111111111111111111111111");
        let good = Instruction {
            program_id: b,
            accounts: vec![],
            data: [vec![2], 1_400_000u32.to_le_bytes().to_vec()].concat(),
        };
        assert_eq!(validate_resources(core::slice::from_ref(&good)), Ok(()));
        assert!(validate_resources(&[good.clone(), good.clone()]).is_err());
        let mut bad = good.clone();
        bad.program_id = Pubkey::new_unique();
        assert!(validate_resources(&[bad]).is_err());
        let mut bad = good.clone();
        bad.data[0] = 3;
        assert!(validate_resources(&[bad]).is_err());
        let mut bad = good;
        bad.accounts
            .push(solana_program::instruction::AccountMeta::new(
                Pubkey::new_unique(),
                false,
            ));
        assert!(validate_resources(&[bad]).is_err());
    }
}
