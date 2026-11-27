import AspisPrivacyCertificate63_69fw
import AspisPrivacyCertificate63_69fq
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P PTOP.ComposeInstance43P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] semanticCode treeCode preludeCode
/-- Exact branch converse for actual semantic-stop tags. ADDED variant is
only the original native variant boundary, not a semantic-success condition. -/
theorem native_semantic_tag_iff69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) (variant_added : s.variant = 2) :
    SemanticTag69 (pathClass21 (eval H (attemptCode21 s k st)).2.outcome) ↔
    ∃ (ready : Ready) (why : Semantic.Stop),
      (preludeRun26 H (attemptInput27 H s k st)
        (attemptData7 (backbone21 s).data k st)).2.outcome = .Accepted ready ∧
      (semanticRun26 H (attemptInput27 H s k st)
        (attemptData7 (backbone21 s).data k st) ready).2.outcome = .stopped why := by
  constructor
  · intro tag_added
    cases ha : (preludeRun26 H (attemptInput27 H s k st)
        (attemptData7 (backbone21 s).data k st)).2.outcome with
    | Rejected why =>
      have out_added := attempt_prelude_rejected31 H s k st why ha
      rw [out_added] at tag_added
      cases why <;> exact False.elim tag_added
    | Accepted ready =>
      cases hs : (semanticRun26 H (attemptInput27 H s k st)
          (attemptData7 (backbone21 s).data k st) ready).2.outcome with
      | stopped why => exact ⟨ready,why,rfl,hs⟩
      | success sem => exact False.elim (native_success_not_semantic69 H s k st ready sem variant_added ha hs tag_added)
  · rintro ⟨ready,why,ha,hs⟩
    rw [native_stopped_tag69 H s k st ready why ha hs]
    cases why with
    | prelude why =>
      have absent_added : (semanticRun26 H (attemptInput27 H s k st)
          (attemptData7 (backbone21 s).data k st) ready).2.outcome ≠ .stopped (.prelude why) := by
        unfold semanticRun26
        exact semanticCode_notprelude43 _ _ _ _ _ _ _ _ _ _ _ _ _
      exact False.elim (absent_added hs)
    | helper why => cases why <;> trivial
    | padding => trivial
    | helperLength => trivial
    | helperSum => trivial

/-- Semantic-stop tags supply the exact entire native suffix-count triple.
No count comparison, Good or stability premise is added. -/
theorem native_semantic_tag_counts69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) (variant_added : s.variant = 2)
    (tag_added : SemanticTag69 (pathClass21 (eval H (attemptCode21 s k st)).2.outcome)) :
    afterCounts69 H s k st = (PModel.offset 18 (18+1)+7,0,0) := by
  obtain ⟨ready,why,ha,hs⟩ := (native_semantic_tag_iff69 H s k st variant_added).mp tag_added
  exact native_stopped_counts69 H s k st ready why ha hs
#print axioms native_semantic_tag_iff69
#print axioms native_semantic_tag_counts69
end PTOP.AspisPrivacyCertificate62
