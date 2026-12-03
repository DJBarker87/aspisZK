//! Status: target not yet established. Immutable compilation/publication boundary.
use crate::{
    delivery::SealedDelivery,
    ledger::DeviceLedger,
    notes::{accepted_commitment, positive_value, change_value},
    upload::{CallKeys, RetainBase, SelectedUpload},
    Error,
};
use aspis_r1_cost_probe::{publication_binding, RealR1_client};
use aspis_statement::pool_v1::*;

pub struct PreparedSpend {
    request: PoolV1PairForestTerminalRequestV1,
    compiled: PoolV1PairForestMergedC1CompilationV1,
    remaining_calls: u32,
    calls: u32,
    /// The ciphertexts sealed for this request's `delivery_digest`. Consumed by `prove`: one carrier per
    /// prover call, never reused by a later call (see `reseal`).
    delivery: Option<SealedDelivery>,
}
impl PreparedSpend {
    pub fn transfer(
        request: PoolV1PairForestTerminalRequestV1,
        delivery: SealedDelivery,
        witness: &PoolV1PairForestPrivateTransferWitnessV1,
        context: PoolV1PaymentRelationContextV1<'_>,
        live: PoolV1PairLiveSnapshotV1,
        max_calls: u32,
    ) -> Result<Self, Error> {
        crate::validate_call_budget(max_calls)?;
        let public = match request.public {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => p,
            _ => return Err(Error::InvalidBinding),
        };
        positive_value(witness.input.pair.value)?;
        positive_value(witness.recipient.value)?;
        change_value(witness.change.value)?;
        if !accepted_commitment(&public.recipient_commitment)
            || !accepted_commitment(&public.change_commitment)
        {
            return Err(Error::InvalidCommitment);
        }
        let compiled = compile_pool_v1_pair_forest_private_transfer_merged_c1_v1(
            &public, witness, context, live,
        )
        .map_err(|_| Error::Failed)?;
        Self::new(request, delivery, compiled, max_calls)
    }
    pub fn withdrawal(
        request: PoolV1PairForestTerminalRequestV1,
        delivery: SealedDelivery,
        witness: &PoolV1PairForestWithdrawalWitnessV1,
        context: PoolV1PaymentRelationContextV1<'_>,
        live: PoolV1PairLiveSnapshotV1,
        max_calls: u32,
    ) -> Result<Self, Error> {
        crate::validate_call_budget(max_calls)?;
        let public = match request.public {
            PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => p,
            _ => return Err(Error::InvalidBinding),
        };
        positive_value(witness.input.pair.value)?;
        change_value(witness.change.value)?;
        positive_value(public.amount)?;
        if !accepted_commitment(&public.change_commitment) {
            return Err(Error::InvalidCommitment);
        }
        let compiled =
            compile_pool_v1_pair_forest_withdrawal_merged_c1_v1(&public, witness, context, live)
                .map_err(|_| Error::Failed)?;
        Self::new(request, delivery, compiled, max_calls)
    }
    fn new(
        request: PoolV1PairForestTerminalRequestV1,
        delivery: SealedDelivery,
        compiled: PoolV1PairForestMergedC1CompilationV1,
        max_calls: u32,
    ) -> Result<Self, Error> {
        crate::validate_call_budget(max_calls)?;
        // The proved statement must carry exactly the digest of the ciphertexts that will be carried.
        if !delivery.matches(&request) {
            return Err(Error::InvalidBinding);
        }
        Ok(Self {
            request,
            compiled,
            remaining_calls: max_calls,
            calls: 0,
            delivery: Some(delivery),
        })
    }
    /// Install freshly sealed ciphertexts for the next prover call. The digest is part of the proved
    /// statement, so the request changes with it; identical ciphertext bytes (an unchanged digest) are
    /// refused: a reproof after a refusal or a moved lane must not repeat the earlier carrier.
    /// The trace and compilation do not depend on the digest, which only enters the transcript's public bytes.
    pub fn reseal(&mut self, delivery: SealedDelivery) -> Result<(), Error> {
        if crate::delivery::request_delivery_digest(&self.request) == delivery.digest()
            || !delivery.matches(&delivery.bind(self.request))
        {
            return Err(Error::InvalidBinding);
        }
        self.request = delivery.bind(self.request);
        self.delivery = Some(delivery);
        Ok(())
    }
    pub fn request(&self) -> &PoolV1PairForestTerminalRequestV1 {
        &self.request
    }
    pub fn next_pair_index(&self) -> u64 {
        self.compiled.public_statement.live_snapshot.next_pair_index
    }
    pub fn calls(&self) -> u32 {
        self.calls
    }

    /// One explicit fresh Prove_h invocation, including after a chain failure.
    /// Failures consume budget too. No mutable public-field access and no RPC.
    /// The returned artifact cannot be rebound to another request.
    pub fn prove(
        &mut self,
        ledger: &DeviceLedger,
        upload_program: solana_program::pubkey::Pubkey,
        retain: &mut impl RetainBase,
    ) -> Result<ProofArtifact, Error> {
        // The sealed ciphertexts are single use: take them before anything else, so a failed call
        // cannot leave them available to a later call.
        let delivery = self.delivery.take().ok_or(Error::DeliveryConsumed)?;
        charge_call(&mut self.remaining_calls)?;
        self.calls += 1;
        let path = ledger.checked_path()?;
        let call = CallKeys::fresh(upload_program, retain)?;
        let keys = call.keys;
        // Public is formed inside the pinned client library from this compilation
        // and the request payload, never supplied independently by a caller (the
        // pinned entry's binding obligation).
        let result = publication_binding::prove_payment_for_publication_os(
            &self.request.public,
            &self.compiled,
            path,
            keys,
        );
        // Record even failed calls. A durable anchor precedes publication.
        ledger.checked_path()?;
        let result = result.map_err(|_| Error::Failed)?;
        project_publication(
            self.request,
            delivery,
            self.compiled.public_statement.live_snapshot.next_pair_index,
            keys,
            result,
            call,
        )
    }
}

pub fn charge_call(remaining: &mut u32) -> Result<(), Error> {
    if *remaining == 0 {
        return Err(Error::ReproofLimit);
    }
    *remaining -= 1;
    Ok(())
}

pub struct ProofArtifact {
    pub(crate) request: PoolV1PairForestTerminalRequestV1,
    pub(crate) delivery: SealedDelivery,
    pub(crate) proof: Vec<u8>,
    pub(crate) upload: SelectedUpload,
    pub(crate) next_pair_index: u64,
}
impl ProofArtifact {
    pub fn request(&self) -> &PoolV1PairForestTerminalRequestV1 {
        &self.request
    }
    pub fn upload(&self) -> &SelectedUpload {
        &self.upload
    }
    /// The sealed ciphertexts whose digest is in `request()`; they stay on the device with the artifact.
    pub fn delivery(&self) -> &SealedDelivery {
        &self.delivery
    }
    pub fn proof(&self) -> &[u8] {
        &self.proof
    }
    pub fn next_pair_index(&self) -> u64 {
        self.next_pair_index
    }
    pub fn used_key(&self) -> [u8; 32] {
        self.upload.address().to_bytes()
    }
}
fn project_publication(
    request: PoolV1PairForestTerminalRequestV1,
    delivery: SealedDelivery,
    next_pair_index: u64,
    keys: [[u8; 32]; 8],
    result: RealR1_client::Publication,
    call: CallKeys,
) -> Result<ProofArtifact, Error> {
    if result.attempts == 0
        || result.attempts > 8
        || result.selected_account_index != result.attempts - 1
    {
        return Err(Error::InvalidPublication);
    }
    // Audit, attempt order and unused keys do not enter the returned object.
    Ok(ProofArtifact {
        request,
        delivery,
        next_pair_index,
        proof: result.proof,
        upload: {
            let selected = call.select(result.selected_account_index)?;
            if selected.address().to_bytes() != keys[result.selected_account_index] {
                return Err(Error::InvalidPublication);
            }
            selected
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn request() -> PoolV1PairForestTerminalRequestV1 {
        use aspis_core::field::M31;
        PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(PoolV1WithdrawalPublicV1 {
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: [0; 32],
                pool: [4; 32],
                deployment_domain: [5; 32],
                anchor_sequence: 0,
                anchor_root: [M31(6); 8],
                nullifier: [M31(7); 8],
                asset_id: M31(77),
                amount: 100,
                destination_token_account: [8; 32],
                change_commitment: [M31(9); 8],
            }),
        }
    }
    fn publication(attempts: usize, selected_account_index: usize) -> RealR1_client::Publication {
        RealR1_client::Publication {
            proof: vec![42; 8],
            attempts,
            selected_account_index,
            audit: aspis_r1_cost_probe::prover::MaskedFixtureAudit {
                c1_columns_inactive_balanced: 0,
                mask_only_columns_inactive_balanced: 0,
                d_inactive_balanced: false,
                g_inactive_balanced: false,
                h1_padding_inactive_balanced: false,
                h1_total_balanced: false,
            },
        }
    }
    #[test]
    fn b3_unused_keys_order_and_audit_not_projected() {
        for attempts in [1, 2, 8] {
            let call = crate::upload::test_call();
            let keys = call.keys;
            let artifact = project_publication(
                request(),
                crate::delivery::test_delivery(false),
                20,
                keys,
                publication(attempts, attempts - 1),
                call,
            )
            .unwrap();
            assert_eq!(artifact.used_key(), keys[attempts - 1]);
            assert_eq!(artifact.proof(), &[42; 8]);
            assert_eq!(*artifact.request(), request());
        }
    }
    #[test]
    fn r1_invalid_attempt_counts_have_no_artifact() {
        for (count, index) in [(0, 0), (9, 8), (2, 0), (1, 8)] {
            let call = crate::upload::test_call();
            let keys = call.keys;
            assert!(
                project_publication(request(), crate::delivery::test_delivery(false), 0, keys, publication(count, index), call).is_err()
            );
        }
    }
    #[test]
    fn p1_explicit_finite_budget() {
        let mut calls = 1;
        assert_eq!(charge_call(&mut calls), Ok(()));
        assert_eq!(charge_call(&mut calls), Err(Error::ReproofLimit));
    }
}

#[cfg(test)]
pub(crate) fn test_artifact(
    request: PoolV1PairForestTerminalRequestV1,
    proof: Vec<u8>,
) -> ProofArtifact {
    test_artifact_at(request, proof, 20)
}

#[cfg(test)]
pub(crate) fn test_artifact_at(request: PoolV1PairForestTerminalRequestV1, proof: Vec<u8>, next_pair_index: u64) -> ProofArtifact {
    let call = crate::upload::test_call();
    let transfer = matches!(request.public, PoolV1PairForestTerminalPaymentV1::PrivateTransfer(_));
    let delivery = crate::delivery::test_delivery(transfer);
    ProofArtifact {
        request: delivery.bind(request),
        delivery,
        proof,
        upload: call.select(3).unwrap(),
        next_pair_index,
    }
}

#[cfg(test)]
pub(crate) mod entry_failure_tests {
    use super::*;
    use aspis_core::field::M31;
    use aspis_pool::POOL_V1_PAIR_EMPTY_ROOTS;
    use aspis_statement::{derive_owner_key, encode_digest_canonical};
    use solana_program::pubkey::Pubkey;
    use std::{
        fs,
        io::Write,
        os::unix::fs::{DirBuilderExt, OpenOptionsExt},
    };
    fn redemption(value: u32, amount: u32, change_value: u32) -> Result<PreparedSpend, Error> {
        redemption_budget(value, amount, change_value, 1)
    }
    pub(crate) fn redemption_budget(value: u32, amount: u32, change_value: u32, calls: u32) -> Result<PreparedSpend, Error> {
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
            fee_payout_token_account: [0; 32],
            delivery_digest: [0; 32],
            pool: [4; 32],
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
                pool: [4; 32],
                deployment_domain: [5; 32],
                anchor_sequence: 0,
                anchor_root: roots[0],
                asset_id: M31(77),
            },
            spent_nullifiers: &[],
        };
        let live = PoolV1PairLiveSnapshotV1 {
            pool: [4; 32],
            deployment_domain: [5; 32],
            sequence: 0,
            next_pair_index: 0,
            current_root: POOL_V1_PAIR_EMPTY_ROOTS[20],
            frontier: core::array::from_fn(|i| POOL_V1_PAIR_EMPTY_ROOTS[i]),
        };
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(public),
        };
        let viewing = crate::envelope::ViewingSecretKeyV1::from_bytes([13; 32]).unwrap().public_key().unwrap();
        let delivery = crate::delivery::SealedDelivery::seal(&request, live.next_pair_index, None, crate::delivery::Delivery { opening: change_note.opening(), viewing_key: &viewing })?;
        let request = delivery.bind(request);
        PreparedSpend::withdrawal(request, delivery, &witness, context, live, calls)
    }
    #[test]
    fn wallet6_call_cap() {
        assert!(matches!(redemption_budget(1, 1, 0, 3), Err(Error::ProverCallBudgetExceeded)));
        for calls in [1, 2] { assert!(redemption_budget(1, 1, 0, calls).is_ok()); }
    }
    #[test]
    fn wallet6_third_prove_refused() {
        struct Fail;
        impl crate::upload::RetainBase for Fail {
            fn retain(&mut self, _: Pubkey, _: &[u8;32]) -> Result<(), Error> { Err(Error::Failed) }
        }
        let root = std::env::temp_dir().canonicalize().unwrap().join(format!("wallet6-budget-{}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
        let ledger = DeviceLedger::open(&root).unwrap();
        let mut prepared = redemption_budget(1, 1, 0, 2).unwrap();
        assert!(matches!(prepared.prove(&ledger, Pubkey::new_from_array([88;32]), &mut Fail), Err(Error::Failed)));
        // The first call consumed the sealed ciphertexts, even though it failed: no call without fresh ones.
        assert!(matches!(prepared.prove(&ledger, Pubkey::new_from_array([88;32]), &mut Fail), Err(Error::DeliveryConsumed)));
        assert_eq!(prepared.calls(), 1);
        prepared.reseal(crate::delivery::test_delivery(false)).unwrap();
        assert!(matches!(prepared.prove(&ledger, Pubkey::new_from_array([88;32]), &mut Fail), Err(Error::Failed)));
        prepared.reseal(crate::delivery::test_delivery(false)).unwrap();
        assert!(matches!(prepared.prove(&ledger, Pubkey::new_from_array([88;32]), &mut Fail), Err(Error::ReproofLimit)));
        assert_eq!(prepared.calls(), 2);
    }
    #[test]
    fn wallet5_full_value_one() { assert!(redemption(1, 1, 0).is_ok()); }
    #[test]
    fn wallet5_full_larger() { assert!(redemption(1000, 1000, 0).is_ok()); }
    #[test]
    fn wallet5_refusals() {
        for (value, amount, change) in [(1, 2, 0), (1000, 1001, 0), (1, 0, 0), (1000, 999, 0)] {
            assert!(redemption(value, amount, change).is_err(), "{value}/{amount}/{change}");
        }
    }
    #[test]
    fn r2_real_os_entry_nonce_refusal_has_no_publication() {
        let input_note = crate::notes::generate_note(2, 77).unwrap();
        let change_note = crate::notes::generate_note(1, 77).unwrap();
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
            fee_payout_token_account: [0; 32],
            delivery_digest: [0; 32],
            pool: [4; 32],
            deployment_domain: [5; 32],
            anchor_sequence: 0,
            anchor_root: roots[0],
            nullifier: nf,
            asset_id: M31(77),
            amount: 1,
            destination_token_account: [8; 32],
            change_commitment: change_note.commitment(),
        };
        let witness = PoolV1PairForestWithdrawalWitnessV1 {
            input: PoolV1PairForestInputNoteWitnessV1 {
                pair: aspis_statement::pool_v1::pair_trace::PoolV1PairInputNoteWitnessV1 {
                    nullifier_key: *input_note.nullifier_key(),
                    salt,
                    value: 2,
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
                value: 1,
            },
        };
        let context = PoolV1PaymentRelationContextV1 {
            runtime_binding: PoolV1PaymentRuntimeBindingV1 {
                pool: [4; 32],
                deployment_domain: [5; 32],
                anchor_sequence: 0,
                anchor_root: roots[0],
                asset_id: M31(77),
            },
            spent_nullifiers: &[],
        };
        let live = PoolV1PairLiveSnapshotV1 {
            pool: [4; 32],
            deployment_domain: [5; 32],
            sequence: 0,
            next_pair_index: 0,
            current_root: POOL_V1_PAIR_EMPTY_ROOTS[20],
            frontier: core::array::from_fn(|i| POOL_V1_PAIR_EMPTY_ROOTS[i]),
        };
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(public),
        };
        let viewing = crate::envelope::ViewingSecretKeyV1::from_bytes([13; 32]).unwrap().public_key().unwrap();
        let delivery = crate::delivery::SealedDelivery::seal(&request, live.next_pair_index, None, crate::delivery::Delivery { opening: change_note.opening(), viewing_key: &viewing }).unwrap();
        let request = delivery.bind(request);
        let mut prepared = PreparedSpend::withdrawal(request, delivery, &witness, context, live, 1).unwrap();
        let root = std::env::temp_dir()
            .canonicalize()
            .unwrap()
            .join(format!("wallet-real-refusal-{}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
        let ledger = DeviceLedger::open(&root).unwrap();
        struct Refusal {
            root: std::path::PathBuf,
            calls: usize,
        }
        impl RetainBase for Refusal {
            fn retain(&mut self, base: Pubkey, secret: &[u8; 32]) -> Result<(), Error> {
                let mut f = fs::OpenOptions::new()
                    .create_new(true)
                    .write(true)
                    .mode(0o600)
                    .open(self.root.join(format!("base-{base}")))
                    .map_err(|_| Error::Failed)?;
                f.write_all(secret).map_err(|_| Error::Failed)?;
                f.sync_all().map_err(|_| Error::Failed)?;
                Ok(())
            }
            fn retain_call(
                &mut self,
                base: Pubkey,
                secret: &[u8; 32],
                keys: &[[u8; 32]; 8],
            ) -> Result<(), Error> {
                self.retain(base, secret)?;
                use aspis_prover::state_only_entropy::DurableStateOnlyMaskNonceStore;
                let mut store =
                    DurableStateOnlyMaskNonceStore::open(&self.root).map_err(|_| Error::Failed)?;
                assert!(store
                    .reserve_fallible([123; 32], keys[0])
                    .map_err(|_| Error::Failed)?);
                self.calls += 1;
                Ok(())
            }
        }
        let mut refusal = Refusal {
            root: root.clone(),
            calls: 0,
        };
        // This calls the actual pinned OS publication entry. The freshly drawn
        // key's deliberately pre-existing reservation must abort it before any
        // publication can be returned to a transport. No RPC exists in this test.
        assert!(matches!(
            prepared.prove(&ledger, Pubkey::new_from_array([88; 32]), &mut refusal),
            Err(Error::Failed)
        ));
        assert_eq!(prepared.calls(), 1);
        assert_eq!(refusal.calls, 1);
        prepared.reseal(crate::delivery::test_delivery(false)).unwrap();
        assert!(matches!(
            prepared.prove(&ledger, Pubkey::new_from_array([88; 32]), &mut refusal),
            Err(Error::ReproofLimit)
        ));
        let _ = encode_digest_canonical(&nf);
        // Keep keys, ledger reservations and crash interpretation intact.
    }
}

// The compiled witness is private session state; public outputs need no wiping.
impl zeroize::Zeroize for PreparedSpend {
    fn zeroize(&mut self) {
        use zeroize::Zeroize;
        let trace = &mut self.compiled.trace;
        for columns in [&mut trace.stable.c1, &mut trace.late, &mut self.compiled.semantic_c1.c1] {
            for column in columns { for limb in column { limb.0.zeroize(); } }
        }
        for limb in &mut trace.private_directions { limb.0.zeroize(); }
        for bits in &mut trace.value_bits { for limb in bits { limb.0.zeroize(); } }
    }
}
impl Drop for PreparedSpend { fn drop(&mut self) { zeroize::Zeroize::zeroize(self); } }
impl zeroize::ZeroizeOnDrop for PreparedSpend {}
