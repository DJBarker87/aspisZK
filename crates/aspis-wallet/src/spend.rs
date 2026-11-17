//! Status: target not yet established. Immutable compilation/publication boundary.
use crate::{
    ledger::DeviceLedger,
    notes::{accepted_commitment, positive_value},
    Error, OsRandom, Random,
};
use aspis_r1_cost_probe::RealR1_client;
use aspis_statement::pool_v1::*;

pub struct PreparedSpend {
    request: PoolV1PairForestTerminalRequestV1,
    compiled: PoolV1PairForestMergedC1CompilationV1,
    remaining_calls: u32,
    calls: u32,
}
impl PreparedSpend {
    pub fn transfer(
        request: PoolV1PairForestTerminalRequestV1,
        witness: &PoolV1PairForestPrivateTransferWitnessV1,
        context: PoolV1PaymentRelationContextV1<'_>,
        live: PoolV1PairLiveSnapshotV1,
        max_calls: u32,
    ) -> Result<Self, Error> {
        let public = match request.public {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => p,
            _ => return Err(Error::InvalidBinding),
        };
        positive_value(witness.input.pair.value)?;
        positive_value(witness.recipient.value)?;
        positive_value(witness.change.value)?;
        if !accepted_commitment(&public.recipient_commitment)
            || !accepted_commitment(&public.change_commitment)
        {
            return Err(Error::InvalidCommitment);
        }
        let compiled = compile_pool_v1_pair_forest_private_transfer_merged_c1_v1(
            &public, witness, context, live,
        )
        .map_err(|_| Error::Failed)?;
        Self::new(request, compiled, max_calls)
    }
    pub fn withdrawal(
        request: PoolV1PairForestTerminalRequestV1,
        witness: &PoolV1PairForestWithdrawalWitnessV1,
        context: PoolV1PaymentRelationContextV1<'_>,
        live: PoolV1PairLiveSnapshotV1,
        max_calls: u32,
    ) -> Result<Self, Error> {
        let public = match request.public {
            PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => p,
            _ => return Err(Error::InvalidBinding),
        };
        positive_value(witness.input.pair.value)?;
        positive_value(witness.change.value)?;
        positive_value(public.amount)?;
        if !accepted_commitment(&public.change_commitment) {
            return Err(Error::InvalidCommitment);
        }
        let compiled =
            compile_pool_v1_pair_forest_withdrawal_merged_c1_v1(&public, witness, context, live)
                .map_err(|_| Error::Failed)?;
        Self::new(request, compiled, max_calls)
    }
    fn new(
        request: PoolV1PairForestTerminalRequestV1,
        compiled: PoolV1PairForestMergedC1CompilationV1,
        max_calls: u32,
    ) -> Result<Self, Error> {
        if max_calls == 0 {
            return Err(Error::ReproofLimit);
        }
        Ok(Self {
            request,
            compiled,
            remaining_calls: max_calls,
            calls: 0,
        })
    }
    pub fn request(&self) -> &PoolV1PairForestTerminalRequestV1 {
        &self.request
    }
    pub fn calls(&self) -> u32 {
        self.calls
    }

    /// One explicit fresh Prove_h invocation, including after a chain failure.
    /// Failures consume budget too. No mutable public-field access and no RPC.
    /// The returned artifact cannot be rebound to another request.
    pub fn prove(&mut self, ledger: &DeviceLedger) -> Result<ProofArtifact, Error> {
        charge_call(&mut self.remaining_calls)?;
        self.calls += 1;
        let path = ledger.checked_path()?;
        let keys = fresh_nonce_keys(&mut OsRandom)?;
        // Public is constructed directly from this compilation, never supplied
        // independently by a caller (the pinned entry's binding obligation).
        use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
        let public = match &self.request.public {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => {
                Public::Transfer(p, &self.compiled.public_statement)
            }
            PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => {
                Public::Withdrawal(p, &self.compiled.public_statement)
            }
        };
        let result = RealR1_client::prove_for_publication_os(public, &self.compiled, path, keys)
            .map_err(|_| Error::Failed)?;
        ledger.checked_path()?;
        project_publication(
            self.request,
            self.compiled.public_statement.live_snapshot.next_pair_index,
            keys,
            result,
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
fn fresh_nonce_keys(rng: &mut impl Random) -> Result<[[u8; 32]; 8], Error> {
    let mut keys = [[0; 32]; 8];
    for key in &mut keys {
        rng.fill(key)?;
    }
    // Collision is an abort, never a key-dependent resampling loop. Cross-call
    // reservations are checked by the pinned durable ledger before proving.
    for i in 0..8 {
        if keys[i] == [0; 32] || keys[..i].contains(&keys[i]) {
            return Err(Error::Failed);
        }
    }
    Ok(keys)
}

pub struct ProofArtifact {
    request: PoolV1PairForestTerminalRequestV1,
    proof: Vec<u8>,
    used_key: [u8; 32],
    next_pair_index: u64,
}
impl ProofArtifact {
    pub fn request(&self) -> &PoolV1PairForestTerminalRequestV1 {
        &self.request
    }
    pub fn proof(&self) -> &[u8] {
        &self.proof
    }
    pub fn next_pair_index(&self) -> u64 {
        self.next_pair_index
    }
    pub fn used_key(&self) -> [u8; 32] {
        self.used_key
    }
}
fn project_publication(
    request: PoolV1PairForestTerminalRequestV1,
    next_pair_index: u64,
    keys: [[u8; 32]; 8],
    result: RealR1_client::Publication,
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
        next_pair_index,
        proof: result.proof,
        used_key: keys[result.selected_account_index],
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    struct Keys {
        n: u8,
        repeat: bool,
        fail: bool,
    }
    impl Random for Keys {
        fn fill(&mut self, out: &mut [u8]) -> Result<(), Error> {
            if self.fail {
                return Err(Error::Failed);
            }
            out.fill(self.n);
            if !self.repeat {
                self.n += 1;
            }
            Ok(())
        }
    }
    fn request() -> PoolV1PairForestTerminalRequestV1 {
        use aspis_core::field::M31;
        PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(PoolV1WithdrawalPublicV1 {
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
        let keys = core::array::from_fn(|i| [i as u8 + 10; 32]);
        for attempts in [1, 2, 8] {
            let artifact =
                project_publication(request(), 20, keys, publication(attempts, attempts - 1))
                    .unwrap();
            assert_eq!(artifact.used_key(), keys[attempts - 1]);
            assert_eq!(artifact.proof(), &[42; 8]);
            assert_eq!(*artifact.request(), request());
        }
    }
    #[test]
    fn r1_invalid_attempt_counts_have_no_artifact() {
        let keys = [[9; 32]; 8];
        for (count, index) in [(0, 0), (9, 8), (2, 0), (1, 8)] {
            assert!(project_publication(request(), 0, keys, publication(count, index)).is_err());
        }
    }
    #[test]
    fn e1_e1_prime_independent_keys() {
        let keys = fresh_nonce_keys(&mut Keys {
            n: 1,
            repeat: false,
            fail: false,
        })
        .unwrap();
        for i in 0..8 {
            assert_eq!(keys[i], [i as u8 + 1; 32]);
        }
    }
    #[test]
    fn e1_reuse_aborts_without_retry() {
        assert!(fresh_nonce_keys(&mut Keys {
            n: 1,
            repeat: true,
            fail: false
        })
        .is_err());
    }
    #[test]
    fn r2_rng_failure_has_no_artifact() {
        assert!(fresh_nonce_keys(&mut Keys {
            n: 1,
            repeat: false,
            fail: true
        })
        .is_err());
    }
    #[test]
    fn p1_explicit_finite_budget() {
        let mut calls = 1;
        assert_eq!(charge_call(&mut calls), Ok(()));
        assert_eq!(charge_call(&mut calls), Err(Error::ReproofLimit));
    }
}
