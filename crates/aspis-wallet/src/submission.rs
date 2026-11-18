//! Status: target not yet established. Effect boundaries for one-approval payment.
use crate::{
    delivery::{terminal_with_delivery, Delivery},
    spend::ProofArtifact,
    terminal::Deployment,
    upload::SelectedUpload,
    Error,
};
use solana_program::{
    hash::Hash,
    instruction::Instruction,
    message::{v0, AddressLookupTableAccount, Message, VersionedMessage},
    pubkey::Pubkey,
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
/// execute_batch may submit writes concurrently, but returns only after every
/// transaction is finalized. Implementations must retain public signed bytes
/// and inspect all of them for unused-key disclosure in conformance tests.
pub trait Rpc {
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
    /// One approval covers funding and creation/extension of the used-only table.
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
    fn balance(&mut self, address: Pubkey) -> Result<u64, Error>;
    fn fee(&mut self, instructions: &[Instruction], payer: Pubkey) -> Result<u64, Error>;
}

/// Exactly serialized Solana transaction, with the base as sole signer. A v0
/// table may contain only previously public identities and the used address.
pub fn signed_transaction(
    instructions: &[Instruction],
    signer: &SelectedUpload,
    blockhash: [u8; 32],
    lookup: Option<&AddressLookupTableAccount>,
) -> Result<Vec<u8>, Error> {
    let message = if let Some(table) = lookup {
        VersionedMessage::V0(
            v0::Message::try_compile(
                &signer.base(),
                instructions,
                core::slice::from_ref(table),
                Hash::new_from_array(blockhash),
            )
            .map_err(|_| Error::InvalidBinding)?,
        )
    } else {
        VersionedMessage::Legacy(Message::new_with_blockhash(
            instructions,
            Some(&signer.base()),
            &Hash::new_from_array(blockhash),
        ))
    };
    if message.header().num_required_signatures != 1
        || message.static_account_keys()[0] != signer.base()
    {
        return Err(Error::InvalidBinding);
    }
    let bytes = message.serialize();
    let mut wire = vec![1];
    wire.extend_from_slice(&signer.sign(&bytes));
    wire.extend_from_slice(&bytes);
    if wire.len() > 1232 {
        return Err(Error::InvalidBinding);
    }
    Ok(wire)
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
    recipient: Option<Delivery<'_>>,
    change: Delivery<'_>,
    resources: &[Instruction],
    reserve_lamports: u64,
) -> Result<Finalized, Error> {
    submit_inner(
        rpc,
        artifact,
        deployment,
        retained_payer,
        verifier_checkpoint,
        recipient,
        change,
        resources,
        reserve_lamports,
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
    recipient: Option<Delivery<'_>>,
    change: Delivery<'_>,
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
        recipient,
        change,
        resources,
        reserve_lamports,
        Some(&mut session.budget),
    )
}

#[allow(clippy::too_many_arguments)]
fn submit_inner(
    rpc: &mut impl Rpc,
    artifact: ProofArtifact,
    deployment: &Deployment,
    retained_payer: Pubkey,
    verifier_checkpoint: Pubkey,
    recipient: Option<Delivery<'_>>,
    change: Delivery<'_>,
    resources: &[Instruction],
    reserve_lamports: u64,
    session: Option<&mut crate::session::SessionBudget>,
) -> Result<Finalized, Error> {
    let signer = artifact.upload();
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
    // Finish all pure validation before even asking for funding.
    let pair = terminal_with_delivery(
        &artifact,
        deployment,
        signer.base(),
        verifier_checkpoint,
        recipient,
        change,
        u16::try_from(resources.len()).map_err(|_| Error::InvalidBinding)?,
    )?;
    let mut terminal = resources.to_vec();
    terminal.extend(pair);
    #[allow(deprecated)]
    use solana_program::address_lookup_table::instruction as alt;
    let slot = rpc.recent_slot()?;
    let (create_table, table_key) = alt::create_lookup_table(signer.base(), retained_payer, slot);
    let mut addresses = Vec::new();
    for ix in &terminal {
        for account in &ix.accounts {
            if !account.is_signer && !addresses.contains(&account.pubkey) {
                addresses.push(account.pubkey);
            }
        }
    }
    let lookup = AddressLookupTableAccount {
        key: table_key,
        addresses,
    };
    signed_transaction(&terminal, signer, [1; 32], Some(&lookup))?;
    let writes = signer.writes(artifact.proof())?;
    let rent = rpc.rent(artifact.proof().len())?;
    let funding = rent
        .checked_add(reserve_lamports)
        .ok_or(Error::InvalidValue)?;
    let create = signer.create(signer.base(), rent, artifact.proof().len())?;
    #[allow(deprecated)]
    let fund =
        solana_program::system_instruction::transfer(&retained_payer, &signer.base(), funding);
    let extend = alt::extend_lookup_table(
        table_key,
        signer.base(),
        Some(retained_payer),
        lookup.addresses.clone(),
    );
    rpc.retain_plan(core::slice::from_ref(&create))?;
    // Authenticate public lane/page state before any upload or funding.
    crate::keeper::check_output_lane(
        rpc,
        deployment,
        artifact.request(),
        artifact.next_pair_index(),
    )?;
    let funding_instructions = [fund, create_table, extend];
    let approved = if let Some(session) = session {
        // Count gross outlay, never credit an expected future refund. The table
        // has a 56-byte metadata prefix and 32 bytes per address at this pin.
        let table_rent = rpc.rent(56 + 32 * lookup.addresses.len())?;
        let fee = rpc.fee(&funding_instructions, retained_payer)?;
        session.debit(
            funding
                .checked_add(table_rent)
                .and_then(|v| v.checked_add(fee))
                .ok_or(Error::SessionAllowance)?,
        )?;
        rpc.fund_authorized(retained_payer, signer, &funding_instructions)?
    } else {
        rpc.approve_funding(retained_payer, signer, &funding_instructions)?
    };
    if approved != Finalized::Success {
        return Err(Error::Failed);
    }
    // A newly extended address cannot be loaded in the extension's own slot.
    let activated = rpc.slot()?.checked_add(1).ok_or(Error::Failed)?;
    rpc.wait_until_slot(activated)?;
    require_success(rpc.execute_batch(&[vec![create]], signer, None)?, 1)?;
    let batches: Vec<_> = writes.into_iter().map(|ix| vec![ix]).collect();
    require_success(rpc.execute_batch(&batches, signer, None)?, batches.len())?;
    if rpc.read_owned(signer.address(), signer.program())? != artifact.proof() {
        return Err(Error::Failed);
    }
    let result = rpc.execute_batch(&[terminal], signer, Some(&lookup))?;
    if result.len() != 1 {
        return Err(Error::Failed);
    }
    // Known finalized result: selected proof can be safely closed in either case.
    // On any ambiguous transport error above, retain the base and funded account.
    require_success(rpc.execute_batch(&[vec![signer.close()]], signer, None)?, 1)?;
    if rpc.balance(signer.address())? != 0 {
        return Err(Error::Failed);
    }
    require_success(
        rpc.execute_batch(
            &[vec![alt::deactivate_lookup_table(table_key, signer.base())]],
            signer,
            None,
        )?,
        1,
    )?;
    let deactivated = rpc.slot()?;
    rpc.wait_until_slot(deactivated.checked_add(514).ok_or(Error::Failed)?)?;
    require_success(
        rpc.execute_batch(
            &[vec![alt::close_lookup_table(
                table_key,
                signer.base(),
                retained_payer,
            )]],
            signer,
            None,
        )?,
        1,
    )?;
    if rpc.balance(table_key)? != 0 {
        return Err(Error::Failed);
    }
    let balance = rpc.balance(signer.base())?;
    #[allow(deprecated)]
    let provisional =
        solana_program::system_instruction::transfer(&signer.base(), &retained_payer, balance);
    let fee = rpc.fee(core::slice::from_ref(&provisional), signer.base())?;
    let refund = balance.checked_sub(fee).ok_or(Error::Failed)?;
    #[allow(deprecated)]
    let transfer =
        solana_program::system_instruction::transfer(&signer.base(), &retained_payer, refund);
    require_success(rpc.execute_batch(&[vec![transfer]], signer, None)?, 1)?;
    if rpc.balance(signer.base())? != 0 {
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
    use crate::{envelope::ViewingSecretKeyV1, notes::generate_note};
    use aspis_core::field::M31;
    use aspis_statement::pool_v1::*;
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
    }
    impl Rpc for Mock {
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
            Ok(())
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
            if !ixs.is_empty() {
                assert_eq!(
                    u64::from_le_bytes(ixs[1].data[4..12].try_into().unwrap()),
                    68
                );
            }
            self.approvals += 1;
            self.base = s.base();
            self.base_balance = 1_000_000;
            // The real approval has two signatures; retain its entire serialized
            // message for unused-key inspection without inventing a payer secret.
            self.trace.push(
                Message::new_with_blockhash(
                    ixs,
                    Some(
                        &ixs.first()
                            .map(|i| i.accounts[0].pubkey)
                            .unwrap_or(s.base()),
                    ),
                    &Hash::new_from_array([1; 32]),
                )
                .serialize(),
            );
            Ok(Finalized::Success)
        }
        fn execute_batch(
            &mut self,
            batches: &[Vec<Instruction>],
            s: &SelectedUpload,
            lookup: Option<&AddressLookupTableAccount>,
        ) -> Result<Vec<Finalized>, Error> {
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
        crate::ViewingPublicKeyV1,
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
        };
        let pk = ViewingSecretKeyV1::from_bytes([13; 32])
            .unwrap()
            .public_key()
            .unwrap();
        (
            artifact,
            d,
            NoteOpeningV1::new(*note.opening().owner_key(), 100, 77, *note.opening().salt())
                .unwrap(),
            pk,
            mock,
        )
    }
    #[test]
    fn wallet6_session_call_cap() {
        let (artifact, _, _, _, mut rpc) = fixture();
        let payer = Pubkey::new_from_array([14;32]);
        assert!(matches!(crate::session::SessionBudget::approve(&mut rpc, *artifact.request(), payer, 100, 3), Err(Error::ProverCallBudgetExceeded)));
        for calls in [1, 2, 3] {
            let prepared = crate::spend::entry_failure_tests::redemption_budget(1, 1, 0, 2).unwrap();
            let result = crate::session::PaymentSession::approve(&mut rpc, prepared, payer, 100, calls);
            if calls == 3 { assert!(matches!(result, Err(Error::ProverCallBudgetExceeded))); }
            else { assert!(result.is_ok()); }
        }
        assert_eq!(rpc.approvals, 2);
    }
    use crate::NoteOpeningV1;
    fn run(
        mock: &mut Mock,
        artifact: ProofArtifact,
        d: &Deployment,
        n: &NoteOpeningV1,
        k: &crate::ViewingPublicKeyV1,
    ) -> Result<Finalized, Error> {
        submit(
            mock,
            artifact,
            d,
            Pubkey::new_from_array([14; 32]),
            Pubkey::new_from_array([15; 32]),
            None,
            Delivery {
                opening: n,
                viewing_key: k,
            },
            &terminal_resources(1_400_000).unwrap(),
            1_000_000,
        )
    }
    #[test]
    fn session_one_approval_reproof_binding_budget_and_allowance() {
        let (a, d, n, k, mut m) = fixture();
        let request = *a.request();
        let payer = Pubkey::new_from_array([14; 32]);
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
                Delivery {
                    opening: &n,
                    viewing_key: &k,
                },
                &terminal_resources(1_400_000).unwrap(),
                1_000_000,
                Some(&mut session),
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
                Delivery {
                    opening: &n,
                    viewing_key: &k
                },
                &terminal_resources(1_400_000).unwrap(),
                1_000_000,
                Some(&mut tiny)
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
                Pubkey::new_from_array([14; 32]),
                Pubkey::new_from_array([15; 32]),
                if transfer {
                    Some(Delivery {
                        opening: &n,
                        viewing_key: &k,
                    })
                } else {
                    None
                },
                Delivery {
                    opening: &n,
                    viewing_key: &k,
                },
                &terminal_resources(1_400_000).unwrap(),
                1_000_000,
            );
            assert_eq!(result, Err(Error::OutputLaneUnprovisioned));
            assert_eq!(m.trace.len(), before);
            assert_eq!(m.approvals, 0);
        }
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
        // The fixture's synthetic proof is split into three parallelizable writes.
        assert_eq!(m.trace.len(), 10);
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
            Pubkey::new_from_array([14; 32]),
            Pubkey::new_from_array([15; 32]),
            None,
            Delivery {
                opening: &n,
                viewing_key: &k,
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
