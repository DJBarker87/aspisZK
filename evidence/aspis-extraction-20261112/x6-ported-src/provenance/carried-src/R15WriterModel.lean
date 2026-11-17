import BinHonestQueryBudget
import BinPerQueryNumeric
import RawChecksAdaptiveCleanModelBin
import AspisLib_Recorded
import RawRecordedExtractorBranchTraceBin
import RawRecordedLogLengthBin
import R1FinalSoundnessNumericBin
import R1LiteralQuerySample
import R1LiteralByteRunFacts

/-! R15 model facts and the precise acceptance-only obstruction.
No assertion of frozen-source reachability or writer refinement. -/
set_option autoImplicit false
noncomputable section
namespace AspisR1.R15WriterModel
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open FS FS2
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps
open RawCutProverCompiler RawCutTranscriptRun RecordedBinaryExperimentBin
abbrev E := AspisWideTower.WideExact

/-- Only these four fields occur in first matching. Other checkpoint fields
still need their own consumers' preservation proofs. -/
structure FirstMatchState (before after : MatchingSupport.Data E) : Prop where
  word : before.W = after.W
  finalWord : before.V = after.V
  gamma : before.gamma = after.gamma
  alpha0 : before.alpha0 = after.alpha0

/-- This is the mathematical content of a sound authenticated comparison.
The source comparison and its two identifications are separate frontiers. -/
theorem checked_opening_match (data : MatchingSupport.Data E) (i : Fin 262144)
    (folded opened : E)
    (hfold : folded = FirstFold.foldWord data.alpha0
      (TwoFoldExtraction.batchedWord data.W data.gamma) i)
    (hvalue : opened = data.V i) (hcompare : folded = opened) :
    MatchingSupport.match0 data i := by
  exact hfold.symm.trans (hcompare.trans hvalue)

theorem match_transport (before after : MatchingSupport.Data E)
    (preserved : FirstMatchState before after) (i : Fin 262144)
    (matched : MatchingSupport.match0 before i) : MatchingSupport.match0 after i := by
  unfold MatchingSupport.match0 at matched ⊢
  rw [← preserved.word, ← preserved.finalWord, ← preserved.gamma, ← preserved.alpha0]
  exact matched

def Prefix (data : MatchingSupport.Data E) (q : Fin 22 → Fin 262144)
    (next : Nat) : Prop := ∀ j, j.val < next → MatchingSupport.match0 data (q j)

theorem prefix_transport (before after : MatchingSupport.Data E)
    (preserved : FirstMatchState before after) (q : Fin 22 → Fin 262144)
    (next : Nat) (saved : Prefix before q next) : Prefix after q next := by
  intro j hj
  exact match_transport before after preserved (q j) (saved j hj)

/-- The ten saved checks plus twelve independently checked resumed positions
suffice. This does not infer either half from the arbitrary model decision. -/
theorem saved_and_resumed (data : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (saved : Prefix data q 10)
    (resumed : ∀ j, 10 ≤ j.val → MatchingSupport.match0 data (q j)) :
    ∀ j, MatchingSupport.match0 data (q j) := by
  intro j
  by_cases hj : j.val < 10
  · exact saved j hj
  · exact resumed j (by omega)

section GenericCountermodel
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod AspisCircleGroupOrder.P) K]

/-- Keep every field except V, setting V to fold+1 symbolically. -/
def mismatched (data : MatchingSupport.Data K) : MatchingSupport.Data K :=
  { data with V := (fun i =>
      FirstFold.foldWord data.alpha0 (TwoFoldExtraction.batchedWord data.W data.gamma) i + 1) }

theorem not_eq_add_one {L : Type} [Field L] (x : L) : x ≠ x + 1 := by
  intro h
  have hz : (0 : L) = 1 := add_left_cancel ((add_zero x).trans h)
  exact zero_ne_one hz

theorem mismatched_no_match (data : MatchingSupport.Data K) (i : Fin 262144) :
    ¬ MatchingSupport.match0 (mismatched data) i := by
  exact not_eq_add_one
    (FirstFold.foldWord data.alpha0 (TwoFoldExtraction.batchedWord data.W data.gamma) i)

end GenericCountermodel


#print axioms checked_opening_match
#print axioms match_transport
#print axioms prefix_transport
#print axioms saved_and_resumed
#print axioms not_eq_add_one
#print axioms mismatched_no_match
end AspisR1.R15WriterModel
end
