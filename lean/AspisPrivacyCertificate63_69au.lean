import AspisPrivacyCertificate63_69aq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Literal receipt-tag projection of the EXISTING guard class. -/
def guardedTags69 {C D : Type} (s : CallInputs21 C D) : GuardedClass21 s → List PathClass21 := by
  unfold GuardedClass21
  split
  · exact patternTrace21
  · exact fun _ => []

/-- The class already retains all actual attempt tags. Reuse the compiled
pattern_receipts21 supplier without rerunning its retry induction. -/
theorem guarded_tags69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) :
    (eval H (honestCallGuarded21 s store)).2.attempts.map (fun r => pathClass21 r.result.outcome) =
      guardedTags69 s (guardedPattern21 H s store) := by
  rw [honestCallGuarded_eval21]
  cases precheck_added : publicPrecheck21 s <;>
    simp [guardedPattern21,guardedTags69,GuardedClass21,precheck_added,pattern_receipts21]
  all_goals first
    | exact cast_const_apply69 _ _ _ ()
    | exact (pattern_receipts21 H s 8 0 store).symm.trans (cast_apply69 _ _ _ _).symm

#print axioms guarded_tags69
end PTOP.AspisPrivacyCertificate62
