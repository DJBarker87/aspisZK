//! Status: target not yet established. One approval, immutable request, gross
//! lamport allowance and finite entry-call budget. Errors never replenish either.
use crate::{
    ledger::DeviceLedger,
    spend::{PreparedSpend, ProofArtifact},
    submission::Rpc,
    terminal::Deployment,
    upload::RetainBase,
    Error,
};
use aspis_statement::pool_v1::*;
use solana_program::pubkey::Pubkey;

// This wrapper permits public reads and local key retention only.
struct ReadOnly<'a, R>(&'a mut R);
impl<R: Rpc> Rpc for ReadOnly<'_, R> {
    fn require_transaction_v1(&mut self) -> Result<(), Error> {
        Err(Error::Failed)
    }
    fn approve_payment(&mut self, _: &[u8], _: u64, _: u32) -> Result<(), Error> {
        Err(Error::Failed)
    }
    fn fund_authorized(
        &mut self,
        _: Pubkey,
        _: &crate::upload::SelectedUpload,
        _: &[solana_program::instruction::Instruction],
    ) -> Result<crate::submission::Finalized, Error> {
        Err(Error::Failed)
    }
    fn rent(&mut self, bytes: usize) -> Result<u64, Error> {
        self.0.rent(bytes)
    }
    fn slot(&mut self) -> Result<u64, Error> {
        self.0.slot()
    }
    fn recent_slot(&mut self) -> Result<u64, Error> {
        self.0.recent_slot()
    }
    fn wait_until_slot(&mut self, _: u64) -> Result<(), Error> {
        Err(Error::Failed)
    }
    fn retain_plan(&mut self, _: &[solana_program::instruction::Instruction]) -> Result<(), Error> {
        Err(Error::Failed)
    }
    fn approve_funding(
        &mut self,
        _: Pubkey,
        _: &crate::upload::SelectedUpload,
        _: &[solana_program::instruction::Instruction],
    ) -> Result<crate::submission::Finalized, Error> {
        Err(Error::Failed)
    }
    fn execute_batch(
        &mut self,
        _: &[Vec<solana_program::instruction::Instruction>],
        _: &crate::upload::SelectedUpload,
        _: Option<&solana_program::message::AddressLookupTableAccount>,
    ) -> Result<Vec<crate::submission::Finalized>, Error> {
        Err(Error::Failed)
    }
    fn read_owned(&mut self, address: Pubkey, owner: Pubkey) -> Result<Vec<u8>, Error> {
        self.0.read_owned(address, owner)
    }
    fn balance(&mut self, address: Pubkey) -> Result<u64, Error> {
        self.0.balance(address)
    }
    fn fee(
        &mut self,
        _: &[solana_program::instruction::Instruction],
        _: Pubkey,
    ) -> Result<u64, Error> {
        Err(Error::Failed)
    }
}
// Retention is local device storage, not a network or funding operation.
impl<R: RetainBase> RetainBase for ReadOnly<'_, R> {
    fn retain(&mut self, public: Pubkey, secret: &[u8; 32]) -> Result<(), Error> {
        self.0.retain(public, secret)
    }
    fn retain_call(
        &mut self,
        public: Pubkey,
        secret: &[u8; 32],
        keys: &[[u8; 32]; 8],
    ) -> Result<(), Error> {
        self.0.retain_call(public, secret, keys)
    }
}

pub struct EarlyProof {
    prepared: PreparedSpend,
    artifact: Option<ProofArtifact>,
}
impl EarlyProof {
    pub fn start(
        mut prepared: PreparedSpend,
        rpc: &mut (impl Rpc + RetainBase),
        deployment: &Deployment,
        ledger: &DeviceLedger,
        upload_program: Pubkey,
    ) -> Result<Self, Error> {
        if prepared.calls() != 0 {
            return Err(Error::InvalidBinding);
        }
        let mut reader = ReadOnly(rpc);
        crate::keeper::check_output_lane(
            &mut reader,
            deployment,
            prepared.request(),
            prepared.next_pair_index(),
        )?;
        let artifact = prepared.prove(ledger, upload_program, &mut reader)?;
        Ok(Self {
            prepared,
            artifact: Some(artifact),
        })
    }
    pub fn is_ready(&self) -> bool {
        self.artifact.is_some()
    }
    pub fn request(&self) -> &PoolV1PairForestTerminalRequestV1 {
        self.prepared.request()
    }
    pub fn cancel(self) -> Option<Pubkey> {
        // The device layer may delete this retained record: no account was created
        // or funded under the key before approval.
        self.artifact.as_ref().map(|a| a.upload().base())
    }
}

pub struct PaymentSession {
    prepared: PreparedSpend,
    pub(crate) budget: SessionBudget,
}
pub(crate) struct SessionBudget {
    request: PoolV1PairForestTerminalRequestV1,
    payer: Pubkey,
    allowance: u64,
    remaining_calls: u32,
    pending: Vec<[u8; 32]>,
}
impl PaymentSession {
    pub fn approve(
        rpc: &mut impl Rpc,
        prepared: PreparedSpend,
        payer: Pubkey,
        allowance: u64,
        calls: u32,
    ) -> Result<Self, Error> {
        crate::validate_call_budget(calls)?;
        if allowance == 0 || calls == 0 || prepared.calls() != 0 {
            return Err(Error::InvalidBinding);
        }
        let budget = SessionBudget::approve(rpc, *prepared.request(), payer, allowance, calls)?;
        Ok(Self { prepared, budget })
    }
    #[allow(clippy::too_many_arguments)]
    pub fn approve_early(
        rpc: &mut impl Rpc,
        deployment: &Deployment,
        mut early: EarlyProof,
        expected_request: &PoolV1PairForestTerminalRequestV1,
        payer: Pubkey,
        allowance: u64,
        calls: u32,
    ) -> Result<(Self, ProofArtifact), (Error, Option<Pubkey>)> {
        let base = early.artifact.as_ref().map(|a| a.upload().base());
        let mut run = || -> Result<SessionBudget, Error> {
            // The approval covers every semantic field. The delivery digest belongs to the ciphertexts
            // sealed at prepare time (which stay on the device with the artifact), so it is checked
            // against the artifact's own sealed delivery instead of being part of what the user saw.
            let actual = encode_pool_v1_pair_forest_terminal_request_v1(&crate::delivery::without_delivery(
                *early.request(),
            ))
            .map_err(|_| Error::InvalidBinding)?;
            let expected = encode_pool_v1_pair_forest_terminal_request_v1(
                &crate::delivery::without_delivery(*expected_request),
            )
            .map_err(|_| Error::InvalidBinding)?;
            if actual != expected {
                return Err(Error::InvalidBinding);
            }
            match early.artifact.as_ref() {
                Some(artifact) if artifact.delivery().matches(early.request()) => {}
                _ => return Err(Error::InvalidBinding),
            }
            crate::keeper::check_output_lane(
                &mut ReadOnly(&mut *rpc),
                deployment,
                early.request(),
                early.prepared.next_pair_index(),
            )?;
            crate::validate_call_budget(calls)?;
            if allowance == 0
                || calls == 0
                || early.prepared.calls() != 1
                || early.artifact.is_none()
            {
                return Err(Error::InvalidBinding);
            }
            SessionBudget::approve(rpc, *early.request(), payer, allowance, calls)
        };
        let mut budget = run().map_err(|e| (e, base))?;
        budget.begin_call().map_err(|e| (e, base))?;
        let artifact = early.artifact.take().ok_or((Error::InvalidBinding, base))?;
        budget.pending.push(artifact.used_key());
        Ok((
            Self {
                prepared: early.prepared,
                budget,
            },
            artifact,
        ))
    }
    pub fn request(&self) -> &PoolV1PairForestTerminalRequestV1 {
        self.prepared.request()
    }
    pub fn calls(&self) -> u32 {
        self.prepared.calls()
    }
    pub fn remaining_allowance(&self) -> u64 {
        self.budget.allowance
    }
    /// Fresh ciphertexts for the next `prove` call (the previous call consumed its own). The approved
    /// request is unchanged except for its delivery digest.
    pub fn reseal(&mut self, delivery: crate::delivery::SealedDelivery) -> Result<(), Error> {
        self.prepared.reseal(delivery)
    }
    pub fn prove(
        &mut self,
        rpc: &mut (impl Rpc + RetainBase),
        deployment: &Deployment,
        ledger: &DeviceLedger,
        upload: Pubkey,
    ) -> Result<ProofArtifact, Error> {
        self.budget.begin_call()?;
        crate::keeper::check_output_lane(
            rpc,
            deployment,
            self.prepared.request(),
            self.prepared.next_pair_index(),
        )?;
        let artifact = self.prepared.prove(ledger, upload, rpc)?;
        self.budget.pending.push(artifact.used_key());
        Ok(artifact)
    }
}
impl SessionBudget {
    pub(crate) fn approve(
        rpc: &mut impl Rpc,
        request: PoolV1PairForestTerminalRequestV1,
        payer: Pubkey,
        allowance: u64,
        calls: u32,
    ) -> Result<Self, Error> {
        crate::validate_call_budget(calls)?;
        if allowance == 0 || calls == 0 {
            return Err(Error::InvalidBinding);
        }
        // The approval hook receives the semantic request only: nothing derived from the sealed ciphertexts
        // (their digest) is handed to any transport hook before the approval has succeeded.
        let bytes = encode_pool_v1_pair_forest_terminal_request_v1(&crate::delivery::without_delivery(request))
            .map_err(|_| Error::InvalidBinding)?;
        rpc.approve_payment(&bytes, allowance, calls)?;
        Ok(Self {
            request,
            payer,
            allowance,
            remaining_calls: calls,
            pending: Vec::new(),
        })
    }
    pub(crate) fn begin_call(&mut self) -> Result<(), Error> {
        crate::spend::charge_call(&mut self.remaining_calls)
    }
    #[cfg(test)]
    pub(crate) fn record_test_artifact(&mut self, artifact: &ProofArtifact) {
        self.pending.push(artifact.used_key());
    }
    pub(crate) fn consume_artifact(
        &mut self,
        artifact: &ProofArtifact,
        payer: Pubkey,
    ) -> Result<(), Error> {
        // The approval covers every semantic field; the delivery digest differs between prover calls
        // (fresh ciphertexts each call) and is compared through the artifact's own sealed delivery.
        if crate::delivery::without_delivery(*artifact.request())
            != crate::delivery::without_delivery(self.request)
            || !artifact.delivery().matches(artifact.request())
            || payer != self.payer
        {
            return Err(Error::InvalidBinding);
        }
        let index = self
            .pending
            .iter()
            .position(|key| *key == artifact.used_key())
            .ok_or(Error::InvalidBinding)?;
        self.pending.remove(index);
        Ok(())
    }
    pub(crate) fn debit(&mut self, gross: u64) -> Result<(), Error> {
        self.allowance = debit(self.allowance, gross)?;
        Ok(())
    }
}
fn debit(remaining: u64, gross: u64) -> Result<u64, Error> {
    remaining.checked_sub(gross).ok_or(Error::SessionAllowance)
}
#[cfg(test)]
mod tests {
    use super::*;
    use aspis_core::field::M31;
    use aspis_pool::POOL_V1_PAIR_EMPTY_ROOTS;
    use aspis_statement::derive_owner_key;
    fn redemption(
        d: &Deployment,
        value: u32,
        amount: u32,
        change_value: u32,
        calls: u32,
    ) -> Result<(PreparedSpend, PreparedSpend), Error> {
        let input_note = crate::notes::generate_note(value, 77).unwrap();
        let change_note = crate::notes::generate_change(change_value, 77).unwrap();
        let salt = aspis_statement::decode_digest_canonical(input_note.opening().salt()).unwrap();
        let leaf = PoolV1PairLeafWitnessV1::single_output(input_note.commitment()).unwrap();
        let lane = pool_v1_pair_forest_deposit_lane_v1(&input_note.commitment()).unwrap() as usize;
        let mut root = leaf.leaf_digest().unwrap();
        for level in 0..20 {
            root = pool_v1_tree_parent(&root, &POOL_V1_PAIR_EMPTY_ROOTS[level]);
        }
        let mut roots = [POOL_V1_PAIR_EMPTY_ROOTS[20]; 8];
        roots[lane] = root;
        let mut supers = [root; 3];
        let mut directions = [false; 3];
        let mut idx = lane;
        let mut count = 8;
        for level in 0..3 {
            supers[level] = roots[idx ^ 1];
            directions[level] = idx % 2 == 1;
            idx >>= 1;
            for j in 0..count / 2 {
                roots[j] = pool_v1_tree_parent(&roots[j * 2], &roots[j * 2 + 1]);
            }
            count /= 2;
        }
        let nf = pool_v1_nullifier(input_note.nullifier_key(), &salt);
        let public = PoolV1WithdrawalPublicV1 {
            fee_amount: 0,
            fee_payout_token_account: [0;32],
            delivery_digest: [0; 32],
            pool: aspis_pool::pool_v1_pair_forest_master_address(&d.pool, &d.mint)
                .0
                .to_bytes(),
            deployment_domain: [5; 32],
            anchor_sequence: 0,
            anchor_root: roots[0],
            nullifier: nf,
            asset_id: M31(77),
            amount,
            destination_token_account: [8; 32],
            change_commitment: change_note.commitment(),
        };
        let witness = PoolV1PairForestWithdrawalWitnessV1 {
            input: PoolV1PairForestInputNoteWitnessV1 {
                pair: aspis_statement::pool_v1::pair_trace::PoolV1PairInputNoteWitnessV1 {
                    nullifier_key: *input_note.nullifier_key(),
                    salt,
                    value,
                    pair_leaf: leaf,
                    selected_second: false,
                    membership: PoolV1MembershipWitnessV1 {
                        siblings: core::array::from_fn(|i| POOL_V1_PAIR_EMPTY_ROOTS[i]),
                        index: 0,
                    },
                },
                super_root_siblings: supers,
                super_root_directions: directions,
            },
            change: PoolV1OutputNoteWitnessV1 {
                owner_key: derive_owner_key(change_note.nullifier_key()),
                salt: aspis_statement::decode_digest_canonical(change_note.opening().salt())
                    .unwrap(),
                value: change_value,
            },
        };
        let context = PoolV1PaymentRelationContextV1 {
            runtime_binding: PoolV1PaymentRuntimeBindingV1 {
                pool: aspis_pool::pool_v1_pair_forest_master_address(&d.pool, &d.mint)
                    .0
                    .to_bytes(),
                deployment_domain: [5; 32],
                anchor_sequence: 0,
                anchor_root: roots[0],
                asset_id: M31(77),
            },
            spent_nullifiers: &[],
        };
        let live = PoolV1PairLiveSnapshotV1 {
            pool: aspis_pool::pool_v1_pair_forest_master_address(&d.pool, &d.mint)
                .0
                .to_bytes(),
            deployment_domain: [5; 32],
            sequence: 0,
            next_pair_index: 0,
            current_root: POOL_V1_PAIR_EMPTY_ROOTS[20],
            frontier: core::array::from_fn(|i| POOL_V1_PAIR_EMPTY_ROOTS[i]),
        };
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: d.pool.to_bytes(),
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(public),
        };
        let viewing = crate::envelope::ViewingSecretKeyV1::from_bytes([13; 32]).unwrap().public_key().unwrap();
        let delivery = crate::delivery::SealedDelivery::seal(&request, live.next_pair_index, None, crate::delivery::Delivery { opening: change_note.opening(), viewing_key: &viewing })?;
        let request = delivery.bind(request);
        let second = crate::delivery::SealedDelivery::seal(&request, live.next_pair_index, None, crate::delivery::Delivery { opening: change_note.opening(), viewing_key: &viewing })?;
        let request2 = second.bind(request);
        Ok((
            PreparedSpend::withdrawal(request, delivery, &witness, context, live, calls)?,
            PreparedSpend::withdrawal(request2, second, &witness, context, live, calls)?,
        ))
    }

    struct Mock;
    impl Rpc for Mock {
        fn rent(&mut self, _: usize) -> Result<u64, Error> {
            Ok(1)
        }
        fn slot(&mut self) -> Result<u64, Error> {
            Ok(2)
        }
        fn recent_slot(&mut self) -> Result<u64, Error> {
            Ok(3)
        }
        fn wait_until_slot(&mut self, _: u64) -> Result<(), Error> {
            Ok(())
        }
        fn retain_plan(
            &mut self,
            _: &[solana_program::instruction::Instruction],
        ) -> Result<(), Error> {
            Ok(())
        }
        fn approve_funding(
            &mut self,
            _: Pubkey,
            _: &crate::upload::SelectedUpload,
            _: &[solana_program::instruction::Instruction],
        ) -> Result<crate::submission::Finalized, Error> {
            Ok(crate::submission::Finalized::Success)
        }
        fn execute_batch(
            &mut self,
            _: &[Vec<solana_program::instruction::Instruction>],
            _: &crate::upload::SelectedUpload,
            _: Option<&solana_program::message::AddressLookupTableAccount>,
        ) -> Result<Vec<crate::submission::Finalized>, Error> {
            Ok(vec![])
        }
        fn read_owned(&mut self, _: Pubkey, _: Pubkey) -> Result<Vec<u8>, Error> {
            Ok(vec![4])
        }
        fn balance(&mut self, _: Pubkey) -> Result<u64, Error> {
            Ok(5)
        }
        fn fee(
            &mut self,
            _: &[solana_program::instruction::Instruction],
            _: Pubkey,
        ) -> Result<u64, Error> {
            Ok(6)
        }
    }
    #[test]
    fn read_only_rejects_effects() {
        let mut mock = Mock;
        let mut reader = ReadOnly(&mut mock);
        let key = Pubkey::default();
        let signer = crate::upload::test_call().select(0).unwrap();
        assert!(reader.require_transaction_v1().is_err());
        assert!(reader.approve_payment(&[], 1, 1).is_err());
        assert!(reader.fund_authorized(key, &signer, &[]).is_err());
        assert!(reader.wait_until_slot(0).is_err());
        assert!(reader.retain_plan(&[]).is_err());
        assert!(reader.approve_funding(key, &signer, &[]).is_err());
        assert!(reader.execute_batch(&[], &signer, None).is_err());
        assert!(reader.fee(&[], key).is_err());
        assert_eq!(reader.rent(0), Ok(1));
        assert_eq!(reader.slot(), Ok(2));
        assert_eq!(reader.recent_slot(), Ok(3));
        assert_eq!(reader.read_owned(key, key), Ok(vec![4]));
        assert_eq!(reader.balance(key), Ok(5));
    }
    struct LaneRpc {
        accounts: Vec<(Pubkey, Vec<u8>)>,
        approvals: usize,
        trace: Vec<&'static str>,
        retention: Option<std::path::PathBuf>,
        fail_approval: bool,
        approved_bytes: Vec<Vec<u8>>,
        reads: Vec<(Pubkey, Pubkey)>,
    }
    impl Rpc for LaneRpc {
        fn approve_payment(&mut self, bytes: &[u8], _: u64, _: u32) -> Result<(), Error> {
            self.approvals += 1;
            self.trace.push("approve");
            self.approved_bytes.push(bytes.to_vec());
            if self.fail_approval {
                return Err(Error::Failed);
            }
            Ok(())
        }
        fn rent(&mut self, _: usize) -> Result<u64, Error> {
            Ok(0)
        }
        fn slot(&mut self) -> Result<u64, Error> {
            Ok(0)
        }
        fn recent_slot(&mut self) -> Result<u64, Error> {
            Ok(0)
        }
        fn wait_until_slot(&mut self, _: u64) -> Result<(), Error> {
            self.trace.push("effect");
            Err(Error::Failed)
        }
        fn retain_plan(
            &mut self,
            _: &[solana_program::instruction::Instruction],
        ) -> Result<(), Error> {
            self.trace.push("effect");
            Err(Error::Failed)
        }
        fn approve_funding(
            &mut self,
            _: Pubkey,
            _: &crate::upload::SelectedUpload,
            _: &[solana_program::instruction::Instruction],
        ) -> Result<crate::submission::Finalized, Error> {
            self.trace.push("effect");
            Err(Error::Failed)
        }
        fn execute_batch(
            &mut self,
            _: &[Vec<solana_program::instruction::Instruction>],
            _: &crate::upload::SelectedUpload,
            _: Option<&solana_program::message::AddressLookupTableAccount>,
        ) -> Result<Vec<crate::submission::Finalized>, Error> {
            self.trace.push("effect");
            Err(Error::Failed)
        }
        fn read_owned(&mut self, key: Pubkey, owner: Pubkey) -> Result<Vec<u8>, Error> {
            self.trace.push("read");
            self.reads.push((key, owner));
            self.accounts
                .iter()
                .find(|(k, _)| *k == key)
                .map(|(_, v)| v.clone())
                .ok_or(Error::Failed)
        }
        fn balance(&mut self, _: Pubkey) -> Result<u64, Error> {
            Ok(0)
        }
        fn fee(
            &mut self,
            _: &[solana_program::instruction::Instruction],
            _: Pubkey,
        ) -> Result<u64, Error> {
            Err(Error::Failed)
        }
    }
    impl RetainBase for LaneRpc {
        fn retain(&mut self, public: Pubkey, secret: &[u8; 32]) -> Result<(), Error> {
            use std::io::Write;
            use std::os::unix::fs::OpenOptionsExt;
            self.trace.push("retain");
            let path = self
                .retention
                .as_ref()
                .ok_or(Error::Failed)?
                .join(format!("base-{public}"));
            let mut file = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(path)
                .map_err(|_| Error::Failed)?;
            file.write_all(secret)
                .and_then(|_| file.sync_all())
                .map_err(|_| Error::Failed)
        }
    }
    fn lane_fixture() -> (Deployment, PreparedSpend, PreparedSpend, LaneRpc) {
        let d = Deployment {
            pool: Pubkey::new_from_array([1; 32]),
            mint: Pubkey::new_from_array([2; 32]),
            registry_program: Pubkey::new_from_array([3; 32]),
            verifier: Pubkey::new_from_array([5; 32]),
            token_program: Pubkey::new_from_array([6; 32]),
        };
        let (prepared, second) = redemption(&d, 1, 1, 0, 1).unwrap();
        let id = pool_v1_pair_forest_output_lane_v1(prepared.request().public.nullifier()).unwrap();
        let master = aspis_pool::pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
        let (address, bump) =
            aspis_pool::pool_v1_pair_forest_lane_address(&d.pool, &master, id).unwrap();
        let root = POOL_V1_PAIR_EMPTY_ROOTS[20];
        let lane = PoolV1PairForestLaneStateV1 {
            bump,
            master: master.to_bytes(),
            lane_id: id,
            tree: IncrementalMerkleTreeV1 {
                next_leaf_index: 0,
                root,
                frontier: core::array::from_fn(|i| POOL_V1_PAIR_EMPTY_ROOTS[i]),
            },
        };
        let mut page = vec![0; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES];
        root_history::initialize_root_history_page_bytes_v1(
            &mut page,
            address.to_bytes(),
            0,
            &[root],
        )
        .unwrap();
        let accounts = vec![
            (
                address,
                encode_pool_v1_pair_forest_lane_state_v1(&lane, &POOL_V1_PAIR_EMPTY_ROOTS)
                    .unwrap()
                    .to_vec(),
            ),
            (
                aspis_pool::pool_v1_root_page_address(&d.pool, &address, 0).0,
                page,
            ),
        ];
        (
            d,
            prepared,
            second,
            LaneRpc {
                accounts,
                approvals: 0,
                trace: Vec::new(),
                retention: None,
                fail_approval: false,
                approved_bytes: Vec::new(),
                reads: Vec::new(),
            },
        )
    }
    // These focused tests use the existing test artifact fixture; they do not
    // exercise publication proving or ledger reservation.
    fn synthetic_early(mut prepared: PreparedSpend) -> EarlyProof {
        struct Refuse;
        impl RetainBase for Refuse {
            fn retain(&mut self, _: Pubkey, _: &[u8; 32]) -> Result<(), Error> {
                Err(Error::Failed)
            }
        }
        use std::os::unix::fs::DirBuilderExt;
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().canonicalize().unwrap().join(format!(
            "wallet-early-unit-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::DirBuilder::new()
            .mode(0o700)
            .create(&path)
            .unwrap();
        let ledger = DeviceLedger::open(&path).unwrap();
        assert!(prepared
            .prove(&ledger, Pubkey::new_unique(), &mut Refuse)
            .is_err());
        // The early proof's artifact owns the ciphertexts sealed for this request.
        let delivery = crate::delivery::test_delivery(false);
        prepared.reseal(delivery.clone()).unwrap();
        let mut artifact = crate::spend::test_artifact_at(*prepared.request(), vec![1], 0);
        artifact.request = *prepared.request();
        artifact.delivery = delivery;
        EarlyProof {
            prepared,
            artifact: Some(artifact),
        }
    }
    #[test]
    fn pre_approval_reads_do_not_depend_on_the_note_lane() {
        // Two notes in different output lanes: the RPC server sees the same read sequence (addresses and
        // owners) before approval, so it learns nothing about the lane (3 bits) or the note.
        let (d, first, _, mut rpc_a) = lane_fixture();
        let lane_a = pool_v1_pair_forest_output_lane_v1(first.request().public.nullifier()).unwrap();
        let (second, mut rpc_b) = loop {
            let (_, p, _, r) = lane_fixture();
            if pool_v1_pair_forest_output_lane_v1(p.request().public.nullifier()).unwrap() != lane_a {
                break (p, r);
            }
        };
        for (prepared, rpc) in [(first, &mut rpc_a), (second, &mut rpc_b)] {
            let early = synthetic_early(prepared);
            let expected = *early.request();
            let _ = PaymentSession::approve_early(rpc, &d, early, &expected, Pubkey::new_unique(), 1, 1);
        }
        assert_eq!(rpc_a.reads.len(), 16);
        assert_eq!(rpc_a.reads, rpc_b.reads);
        assert!(rpc_a.reads.iter().all(|(_, owner)| *owner == d.pool));
        let master = aspis_pool::pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
        for lane in 0..8u8 {
            assert_eq!(
                rpc_a.reads[usize::from(lane)].0,
                aspis_pool::pool_v1_pair_forest_lane_address(&d.pool, &master, lane).unwrap().0
            );
        }
    }
    #[test]
    fn mismatched_requests_refused_before_approval() {
        for field in 0..2 {
            let (d, prepared, _, mut rpc) = lane_fixture();
            let early = synthetic_early(prepared);
            let base = early.artifact.as_ref().unwrap().upload().base();
            let mut expected = *early.request();
            if let PoolV1PairForestTerminalPaymentV1::Withdrawal(ref mut p) = expected.public {
                if field == 0 {
                    p.amount += 1;
                } else {
                    p.destination_token_account = [9; 32];
                }
            } else {
                panic!("withdrawal fixture");
            }
            let err = PaymentSession::approve_early(
                &mut rpc,
                &d,
                early,
                &expected,
                Pubkey::default(),
                1,
                1,
            )
            .err()
            .unwrap();
            assert_eq!(err, (Error::InvalidBinding, Some(base)));
            assert_eq!(rpc.approvals, 0);
        }
    }
    #[test]
    fn approved_artifact_consumed_once_and_call_charged() {
        let (d, prepared, _, mut rpc) = lane_fixture();
        let early = synthetic_early(prepared);
        let request = *early.request();
        let payer = Pubkey::new_unique();
        let (mut session, artifact) =
            PaymentSession::approve_early(&mut rpc, &d, early, &request, payer, 1, 1)
                .ok()
                .unwrap();
        assert_eq!(rpc.approvals, 1);
        assert_eq!(session.budget.remaining_calls, 0);
        assert_eq!(session.budget.consume_artifact(&artifact, payer), Ok(()));
        assert_eq!(
            session.budget.consume_artifact(&artifact, payer),
            Err(Error::InvalidBinding)
        );
    }
    /// EarlyProof: the proof artifact and its ciphertexts are created at prepare time and stay on the
    /// device. The prover runs behind `ReadOnly`, whose every funding, publication, approval and plan
    /// method fails before reaching the transport; the artifact (with its sealed delivery) is only moved
    /// out of the EarlyProof by `approve_early` after `SessionBudget::approve` has succeeded.
    #[test]
    fn early_proof_sends_nothing_before_approval_and_never_releases_ciphertexts_on_failure() {
        // 1. Every effectful method is refused by the wrapper without reaching the transport.
        let (d, prepared, second, mut rpc) = lane_fixture();
        {
            let mut reader = ReadOnly(&mut rpc);
            let key = Pubkey::default();
            let signer = crate::upload::test_call().select(0).unwrap();
            assert!(reader.approve_payment(&[1], 1, 1).is_err());
            assert!(reader.fund_authorized(key, &signer, &[]).is_err());
            assert!(reader.wait_until_slot(0).is_err());
            assert!(reader.retain_plan(&[]).is_err());
            assert!(reader.approve_funding(key, &signer, &[]).is_err());
            assert!(reader.execute_batch(&[], &signer, None).is_err());
        }
        assert!(rpc.trace.is_empty(), "the wrapper let an effect reach the transport: {:?}", rpc.trace);
        assert_eq!(rpc.approvals, 0);
        // 2. A failed approval releases neither artifact nor ciphertexts: only the retained base key comes back,
        //    and the approval hook saw the semantic request only (neither the ciphertexts nor their digest).
        let early = synthetic_early(prepared);
        let request = *early.request();
        let ciphertext = early.artifact.as_ref().unwrap().delivery().change_ciphertext().to_vec();
        let base = early.artifact.as_ref().unwrap().upload().base();
        rpc.fail_approval = true;
        let err = PaymentSession::approve_early(&mut rpc, &d, early, &request, Pubkey::default(), 1, 1)
            .err()
            .unwrap();
        assert_eq!(err, (Error::Failed, Some(base)));
        assert_eq!(rpc.approvals, 1);
        assert!(!rpc.trace.contains(&"effect"), "an effect preceded a successful approval: {:?}", rpc.trace);
        for bytes in &rpc.approved_bytes {
            assert!(!bytes.windows(144).any(|w| w == ciphertext.as_slice()), "ciphertext bytes reached the approval transport");
            assert!(!bytes.windows(32).any(|w| w == &crate::delivery::request_delivery_digest(&request)[..]), "the digest reached the approval hook");
        }
        // 3. The ciphertexts of a wrong request are never released either (mismatch refused before approval).
        let early = synthetic_early(second);
        let mut other = *early.request();
        if let PoolV1PairForestTerminalPaymentV1::Withdrawal(ref mut p) = other.public {
            p.amount += 1;
        }
        rpc.fail_approval = false;
        let before = rpc.approvals;
        assert!(PaymentSession::approve_early(&mut rpc, &d, early, &other, Pubkey::default(), 1, 1).is_err());
        assert_eq!(rpc.approvals, before);
    }
    /// approve_early compares requests modulo the delivery digest (the user approved the semantic request)
    /// but refuses an artifact whose sealed delivery does not match its own statement.
    #[test]
    fn approve_early_checks_artifact_delivery_against_statement() {
        let (d, prepared, _, mut rpc) = lane_fixture();
        let mut early = synthetic_early(prepared);
        let request = crate::delivery::without_delivery(*early.request());
        early.artifact.as_mut().unwrap().delivery = crate::delivery::test_delivery(false);
        let base = early.artifact.as_ref().unwrap().upload().base();
        let err = PaymentSession::approve_early(&mut rpc, &d, early, &request, Pubkey::default(), 1, 1)
            .err()
            .unwrap();
        assert_eq!(err, (Error::InvalidBinding, Some(base)));
        assert_eq!(rpc.approvals, 0);
    }
    #[test]
    fn stale_lane_refused_before_approval() {
        let (d, prepared, _, mut rpc) = lane_fixture();
        let early = synthetic_early(prepared);
        let request = *early.request();
        let base = early.artifact.as_ref().unwrap().upload().base();
        let mut lane =
            decode_pool_v1_pair_forest_lane_state_v1(&rpc.accounts[0].1, &POOL_V1_PAIR_EMPTY_ROOTS)
                .unwrap();
        lane.tree = lane
            .tree
            .append_one_with_empty_roots([M31(7); 8], &POOL_V1_PAIR_EMPTY_ROOTS)
            .unwrap()
            .0;
        rpc.accounts[0].1 =
            encode_pool_v1_pair_forest_lane_state_v1(&lane, &POOL_V1_PAIR_EMPTY_ROOTS)
                .unwrap()
                .to_vec();
        let err =
            PaymentSession::approve_early(&mut rpc, &d, early, &request, Pubkey::default(), 1, 1)
                .err()
                .unwrap();
        assert_eq!(err.1, Some(base));
        assert_eq!(rpc.approvals, 0);
    }
    // Calls the pinned real prover; run this test in release mode.
    #[test]
    #[ignore = "real prover: run explicitly in release mode"]
    fn real_early_approval_and_consumption() {
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(|| {
                use std::os::unix::fs::DirBuilderExt;
                let (d, prepared, _, mut rpc) = lane_fixture();
                let path = std::env::temp_dir()
                    .canonicalize()
                    .unwrap()
                    .join(format!("wallet-early-real-{}", std::process::id()));
                std::fs::DirBuilder::new()
                    .mode(0o700)
                    .create(&path)
                    .unwrap();
                let ledger = DeviceLedger::open(&path).unwrap();
                rpc.retention = Some(path);
                let early = EarlyProof::start(
                    prepared,
                    &mut rpc,
                    &d,
                    &ledger,
                    Pubkey::new_from_array([88; 32]),
                )
                .unwrap();
                assert!(early.is_ready());
                assert!(rpc.trace.contains(&"retain"));
                assert!(rpc
                    .trace
                    .iter()
                    .all(|event| *event == "read" || *event == "retain"));
                let request = *early.request();
                let payer = Pubkey::new_unique();
                let (mut session, artifact) =
                    PaymentSession::approve_early(&mut rpc, &d, early, &request, payer, 1, 1)
                        .ok()
                        .unwrap();
                assert_eq!(
                    rpc.trace
                        .iter()
                        .filter(|event| **event != "read" && **event != "retain")
                        .next(),
                    Some(&"approve")
                );
                assert_eq!(session.budget.remaining_calls, 0);
                assert_eq!(session.budget.consume_artifact(&artifact, payer), Ok(()));
                assert_eq!(
                    session.budget.consume_artifact(&artifact, payer),
                    Err(Error::InvalidBinding)
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }
    // Two real prover calls with the same immutable payment.
    #[test]
    #[ignore = "real prover: run explicitly in release mode"]
    fn real_cancel_burns_reservation() {
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(|| {
                use std::os::unix::fs::DirBuilderExt;
                let (d, first, second, mut rpc) = lane_fixture();
                let path = std::env::temp_dir()
                    .canonicalize()
                    .unwrap()
                    .join(format!("wallet-early-cancel-{}", std::process::id()));
                std::fs::DirBuilder::new()
                    .mode(0o700)
                    .create(&path)
                    .unwrap();
                let ledger = DeviceLedger::open(&path).unwrap();
                rpc.retention = Some(path.clone());
                let early = EarlyProof::start(
                    first,
                    &mut rpc,
                    &d,
                    &ledger,
                    Pubkey::new_from_array([88; 32]),
                )
                .unwrap();
                let first_key = early.artifact.as_ref().unwrap().used_key();
                let inventory_first = std::fs::read(path.join("wallet.inventory")).unwrap();
                assert!(!inventory_first.is_empty());
                let base = early.artifact.as_ref().unwrap().upload().base();
                assert_eq!(early.cancel(), Some(base));
                let early = EarlyProof::start(
                    second,
                    &mut rpc,
                    &d,
                    &ledger,
                    Pubkey::new_from_array([88; 32]),
                )
                .unwrap();
                assert_ne!(first_key, early.artifact.as_ref().unwrap().used_key());
                let inventory_second = std::fs::read(path.join("wallet.inventory")).unwrap();
                assert!(inventory_second.starts_with(&inventory_first));
                assert!(inventory_second.len() > inventory_first.len());
                let request = *early.request();
                let base = early.artifact.as_ref().unwrap().upload().base();
                let mut lane = decode_pool_v1_pair_forest_lane_state_v1(
                    &rpc.accounts[0].1,
                    &POOL_V1_PAIR_EMPTY_ROOTS,
                )
                .unwrap();
                lane.tree = lane
                    .tree
                    .append_one_with_empty_roots([M31(7); 8], &POOL_V1_PAIR_EMPTY_ROOTS)
                    .unwrap()
                    .0;
                rpc.accounts[0].1 =
                    encode_pool_v1_pair_forest_lane_state_v1(&lane, &POOL_V1_PAIR_EMPTY_ROOTS)
                        .unwrap()
                        .to_vec();
                let err = PaymentSession::approve_early(
                    &mut rpc,
                    &d,
                    early,
                    &request,
                    Pubkey::default(),
                    1,
                    1,
                )
                .err()
                .unwrap();
                assert_eq!(err, (Error::InvalidBinding, Some(base)));
                assert_eq!(rpc.approvals, 0);
                assert_eq!(
                    std::fs::read(path.join("wallet.inventory")).unwrap(),
                    inventory_second
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }
    #[test]
    fn session_gross_allowance_never_replenished() {
        let left = debit(100, 60).unwrap();
        assert_eq!(left, 40);
        assert_eq!(debit(left, 41), Err(Error::SessionAllowance));
        assert_eq!(debit(left, u64::MAX), Err(Error::SessionAllowance));
        assert_eq!(debit(left, 40), Ok(0));
    }
}
