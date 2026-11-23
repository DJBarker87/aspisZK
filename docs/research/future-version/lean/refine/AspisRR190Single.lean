import AspisRR190Extract
import AspisCollisionFailureBound
import AspisRRCostedKS

/-! Round 190, step 3: the model knowledge-soundness endpoint stated for the
SINGLE-PASS verifier experiment. Generic in the prover. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round190
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33

/-- The KS endpoint's explicit right-hand side at trace-length budget `Q`; the
same expression as `Stage2.RRKS.epsilonKS` and as the right-hand side of
`AspisRefine.Collision.failure_union_collision_bound40P_model`. -/
def ksEps (Q : Nat) : ℚ :=
  BinCombinedMerkleCollision.kappa (Q+1111) +
    ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
      1/(2:ℚ)^126 + 1/(2:ℚ)^454

theorem accepts_single_iff (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (exp D P)).2.2 = (singleView D P H).2.2 := by
  rw [CleanFacts.accepts_eq, original_canon33]
  rfl

/-- Pointwise in the oracle: the single-pass extraction failure is inside the
recorded experiment's failure-or-collision event, coin by coin. -/
theorem single_failure_le (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    RawRecordedOracleExtractionMassBin.failureMass (singleView D P H) ≤
      AspisRefine.Collision.failureOrCollisionMass (Q+1111) (eval H (exp D P)) := by
  classical
  unfold RawRecordedOracleExtractionMassBin.failureMass
    AspisRefine.Collision.failureOrCollisionMass
  apply mean_mono
  intro coins
  apply indicator_mono
  rintro ⟨ha, hf⟩
  by_cases hc : RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (exp D P))
  · exact Or.inr hc
  · have hacc : (eval H (exp D P)).2.2 = true := (accepts_single_iff D P H).trans ha
    refine Or.inl ⟨hacc, ?_⟩
    rw [extract_exp_eq D P Q hq H hacc hc coins]
    exact hf

/-- The KS endpoint for the single-pass experiment `HitMass.original`. -/
theorem single_pass_KS (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (HitMass.original D dV_aspisR33 P) FS.emptyTable
        (fun run => RawRecordedOracleExtractionMassBin.failureMass (view run)) +
      QueryScanModelFailure.failureProbability (2^18) ≤ ksEps Q := by
  have h := AspisRefine.Collision.failure_union_collision_bound40P_model D P Q hq
  have hmono : lazyMean (HitMass.original D dV_aspisR33 P) FS.emptyTable
        (fun run => RawRecordedOracleExtractionMassBin.failureMass (view run)) ≤
      lazyMean (exp D P) FS.emptyTable
        (AspisRefine.Collision.failureOrCollisionMass (Q+1111)) :=
    OracleProgramLawExt.lazyMean_le_of_eval
      (HitMass.original D dV_aspisR33 P) (exp D P)
      (fun run => RawRecordedOracleExtractionMassBin.failureMass (view run))
      (AspisRefine.Collision.failureOrCollisionMass (Q+1111))
      (fun H => single_failure_le D P Q hq H)
  have h2 := add_le_add hmono (le_refl (QueryScanModelFailure.failureProbability (2^18)))
  exact h2.trans h

#print axioms accepts_single_iff
#print axioms single_failure_le
#print axioms single_pass_KS
#check @AspisRefine.Stage2.RRKS.epsilonKS
end AspisRR.Round190
end
