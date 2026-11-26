import AspisPrivacyCertificate63_69gc
import AspisPrivacyCertificate63_69gd
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] semanticCode treeCode preludeCode PModel.offset
/-- Complete original suffix-count triple selected by its actual path tag. -/
def tagCounts69 (t : PathClass21) : Nat × Nat × Nat :=
  if PreludeTag69 t then (0,0,0) else
  if SemanticTag69 t then (PModel.offset 18 (18+1)+7,0,0) else
  (2*PModel.offset 18 (18+1)+46,lateTagCounts69 t)
/-- Actual native counts are a function of the existing path tag only.
ADDED variant is the original variant boundary; no comparison premise. -/
theorem native_counts_from_tag69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) (variant_added : s.variant = 2) :
    afterCounts69 H s k st = tagCounts69 (pathClass21 (eval H (attemptCode21 s k st)).2.outcome) := by
  cases ha : (preludeRun26 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st)).2.outcome with
  | Rejected why =>
    have out_added := attempt_prelude_rejected31 H s k st why ha
    have tag_added := rejected_prelude_tag69 why
    rw [out_added]
    simp only [tagCounts69,tag_added,ite_true]
    exact after_counts_rejected69 H s k st why ha
  | Accepted ready =>
    have notprelude_added := native_accepted_not_prelude_tag69 H s k st ready ha
    cases hs : (semanticRun26 H (attemptInput27 H s k st)
        (attemptData7 (backbone21 s).data k st) ready).2.outcome with
    | stopped why =>
      have tag_added := (native_semantic_tag_iff69 H s k st variant_added).mpr ⟨ready,why,ha,hs⟩
      simp only [tagCounts69,notprelude_added,ite_false,tag_added,ite_true]
      exact native_stopped_counts69 H s k st ready why ha hs
    | success sem =>
      have notsemantic_added := native_success_not_semantic69 H s k st ready sem variant_added ha hs
      simp only [tagCounts69,notprelude_added,notsemantic_added,ite_false]
      exact native_success_counts69 H s k st ready sem variant_added ha hs
/-- Original tag equality suffices for complete suffix-count equality.
ADDED premises name only both variant checks and the actual tag equality. -/
theorem native_counts_same_tag69 {C D C' D' : Type} (H H' : Hash)
    (s : CallInputs21 C D) (s' : CallInputs21 C' D') (k : Nat) (st st' : Store)
    (left_variant_added : s.variant = 2) (right_variant_added : s'.variant = 2)
    (tag_added : pathClass21 (eval H (attemptCode21 s k st)).2.outcome =
      pathClass21 (eval H' (attemptCode21 s' k st')).2.outcome) :
    afterCounts69 H s k st = afterCounts69 H' s' k st' := by
  rw [native_counts_from_tag69 H s k st left_variant_added,
    native_counts_from_tag69 H' s' k st' right_variant_added,tag_added]
#print axioms native_counts_from_tag69
#print axioms native_counts_same_tag69
end PTOP.AspisPrivacyCertificate62
