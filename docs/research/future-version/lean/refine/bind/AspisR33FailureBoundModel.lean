import AspisR33FailureBoundJoined
import AspisR33NumericBound
import AspisR33ChargedFinalDecoding

/-! NEW causal model, packed verify_hooked, two-fold only. External-certificate
and one-fold paths excluded. No Rust refinement or campaign accounting. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FailureBoundModel
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound AspisV8PairedCommitment
open AspisR1 OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts

theorem final_decoding40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (_hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    AspisR33.FailureBound.Joined.FinalDecoding40 D P Q :=
  fun H hQ hout format tag hlate =>
    AspisR33.ChargedFinalDecoding.final_decodes D P (Q+1111) H hQ hout format tag hlate

theorem failure_bound40P_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisR33.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454 :=
  AspisR33.FailureBound.Joined.failure_bound40P_of_final D P Q hq (final_decoding40 D P Q hq)

theorem failure_le_per_query_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hQ : Q ≤ 2^150)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisR33.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      ((Q : ℚ) + 1) / 2^100 :=
  AspisR33.Numeric.Bound.failure_le_per_query D P Q hQ hq (final_decoding40 D P Q hq)

/-- Non-vacuity of `hq`: a prover that makes no oracle query and outputs any
statement and proof satisfies `hq` at every budget, so both model theorems
apply to it; any prover whose query count is bounded by `Q` in every oracle
world satisfies `hq` at `Q`. -/
theorem hq_of_done (x : Input) (Q : Nat) :
    ∀ H : Bytes → State, (eval H (Program.done x : Prover)).1.length ≤ Q :=
  fun _ => Nat.zero_le Q


end AspisR33.FailureBoundModel
end
