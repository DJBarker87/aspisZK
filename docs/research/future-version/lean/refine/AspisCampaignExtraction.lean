import AspisCampaignExecution
import RawRecordedOracleExtractionMassBin
import OracleProgramReplay

/-! A concrete offline extractor observable, with a private independent
RawCoins vector, one coordinate per submission. The snapshot-to-clean-model
transport is a separate obligation; this file proves only normalization of
the probability law, not a cryptographic estimate. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- Replay the addresses of the actual prior log, retaining the answers
returned by the replay oracle. No call is made to the campaign's real oracle. -/
def prefixProgram (pre : List (Bytes × State)) (input : Input) : Prover :=
  match pre with
  | [] => .done input
  | cell :: rest => .ask cell.1 (fun _ => prefixProgram rest input)

/-- Reconstruct the existing recorded R33 extractor input from the submission
snapshot. Canonicalization and word enrichment are those of `AspisR33.exp`.
This definition does not claim the replay's verdict equals the actual verdict. -/
def extractionView (D : LiteralByteProtocol.Decoder) (item : Submission) :
    RawCutProverCompiler.RunView :=
  eval (OracleProgramReplay.oracleOf (erase item.before ++ item.reads))
    (AspisR33.exp D (prefixProgram (erase item.before) item.input))

abbrev PrivateCoins (k : Nat) := Fin k → GSConcreteByteDecoderBank.RawCoins

/-- The actual verdict gates failure. A coordinate is used only for the
submission at that position. Coins never enter the strategy continuations. -/
def failureEvent (D : LiteralByteProtocol.Decoder) {k : Nat}
    (items : List Submission) (coins : PrivateCoins k) : Prop :=
  ∃ j : Fin k, ∃ item, items[j.val]? = some item ∧ item.verdict = true ∧
    RawRecordedPublicSpendExtractorBin.extract (extractionView D item) (coins j) = none

def campaignFailureMass (D : LiteralByteProtocol.Decoder) (k : Nat)
    (items : List Submission) : ℚ :=
  mean (fun coins : PrivateCoins k => indicator (failureEvent D items coins))

/-- One shared memoized oracle law outside, independent uniform private
extraction randomness inside. k is a budget, and unused coordinates are ignored. -/
def failureProbability (D : LiteralByteProtocol.Decoder) (s : Strategy) (k : Nat) : ℚ :=
  lazyMean (run D s []) emptyTable (fun v => campaignFailureMass D k v.2.2)

theorem campaignFailureMass_nonneg (D : LiteralByteProtocol.Decoder) (k : Nat)
    (items : List Submission) : 0 ≤ campaignFailureMass D k items :=
  mean_nonneg (fun _ => indicator_nonneg _)

theorem campaignFailureMass_le_one (D : LiteralByteProtocol.Decoder) (k : Nat)
    (items : List Submission) : campaignFailureMass D k items ≤ 1 := by
  unfold campaignFailureMass
  apply (mean_mono (g := fun _ => (1 : ℚ)) ?_).trans
  · rw [mean_const]
  · intro coins
    unfold indicator
    split <;> norm_num

theorem failureProbability_le_one (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (k : Nat) : failureProbability D s k ≤ 1 := by
  unfold failureProbability
  calc
    _ ≤ lazyMean (run D s []) emptyTable (fun _ => (1 : ℚ)) :=
      AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _
        (fun H => campaignFailureMass_le_one D k (eval H (run D s [])).2.2)
    _ = 1 := lazyMean_const _ _ _

/-- The large-work part of the adopted target needs no cryptographic bound.
The remaining range is precisely where containment must be proved. -/
theorem failureProbability_le_work_of_large (D : LiteralByteProtocol.Decoder)
    (s : Strategy) (Q k : Nat) (large : 2^100 ≤ Q+k) :
    failureProbability D s k ≤ ((Q : ℚ)+(k : ℚ))/(2:ℚ)^100 := by
  apply (failureProbability_le_one D s k).trans
  apply (le_div_iff₀ (by positivity : (0 : ℚ) < 2^100)).mpr
  have h : (2:ℚ)^100 ≤ (Q : ℚ)+(k : ℚ) := by exact_mod_cast large
  simpa only [one_mul] using h

#print axioms campaignFailureMass_nonneg
#print axioms campaignFailureMass_le_one
#print axioms failureProbability_le_one
#print axioms failureProbability_le_work_of_large
end AspisCampaign
end
