import AspisR33FailureBoundJoined
import AspisNumeric

/-! NEW causal model, packed verify_hooked, two-fold only. External-certificate
and one-fold paths excluded. No Rust refinement or campaign accounting. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.Numeric.Bound
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound AspisV8PairedCommitment
open AspisR1 OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts

/-- Form (P) per query: for `Q ≤ 2^150`, under `FinalDecoding40`, the failure
mass plus the query-scan failure is at most `(Q + 1) / 2^100`. -/
theorem failure_le_per_query (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hQ : Q ≤ 2^150)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hfinal : AspisR33.FailureBound.Joined.FinalDecoding40 D P Q) :
    lazyMean (AspisR33.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      ((Q : ℚ) + 1) / 2^100 :=
  le_trans (AspisR33.FailureBound.Joined.failure_bound40P_of_final D P Q hq hfinal)
    (AspisNumeric.rhs_per_query Q hQ)

#print axioms failure_le_per_query
end AspisR33.Numeric.Bound
end
