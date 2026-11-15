import AspisR33CleanJoin

/-! NEW causal model, packed verify_hooked, two-fold only. External-certificate
and one-fold paths excluded. No Rust refinement or campaign accounting. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FailureBound.Joined
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound AspisV8PairedCommitment
open AspisR1 OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts

/-- The one hypothesis still open: decoding of rows 33 to 39 on the charged
run. Its body is the premise of `AspisR33.CleanJoin.hit_in_prefix40`. -/
def FinalDecoding40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) : Prop :=
  ∀ H : Bytes → State,
    firstReads emptyTable (eval H (AspisR33.ChargePrefix.base D P)).1 ≤ Q+1111 →
    ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
        BinRawByteCollisionTargets.pred (Q+1111)) emptyTable
        (eval H (AspisR33.ChargePrefix.base D P)).1 →
    RWireCheckedFormat.Format (eval H (AspisR33.ChargePrefix.base D P)).2.1.2 →
    (eval H (AspisR33.ChargePrefix.base D P)).2.1.1.tag = 2 →
    AspisR33.FinalShape.LatePayload (eval H (AspisR33.ChargePrefix.base D P)).2.1.2 →
    AspisR33.FinalDecoding.FinalDecodes D (eval H (OraclePortStoredAdmissionC4.canon P)).2.stored H (eval H (AspisR33.ChargePrefix.charged D P))

/-- Form (P) with one open hypothesis. -/
theorem failure_bound40P_of_final (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hfinal : FinalDecoding40 D P Q) :
    lazyMean (AspisR33.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454 :=
  AspisR33.FailureBound.failure_bound40P D P Q hq
    (AspisR33.CleanJoin.accepted_checks40 D P Q hq)
    (AspisR33.CleanJoin.word_alignment40 D P Q hq)
    (AspisR33.CleanJoin.hit_in_prefix40 D P Q hq hfinal)

#print axioms failure_bound40P_of_final
end AspisR33.FailureBound.Joined
end
