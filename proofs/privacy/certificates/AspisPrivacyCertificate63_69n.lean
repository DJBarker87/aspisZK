import AspisPrivacyCertificate63_69m

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

def shapeView69 {Pi : Type} : Terminal21 ⊕ Option Nat → Observation31 (Pi × List (Bytes × State))
  | .inl tag => .inl tag
  | .inr _ => .inr none

theorem nonpublishedView_shape69 {Pi : Type} (o : CallOutcome21) :
    nonpublishedView69 (Pi := Pi) o = shapeView69 (callShape69 o) := by
  cases o <;> rfl

theorem callShape_published69 (o : CallOutcome21) (k : Nat) :
    callShape69 o = .inr (some k) ↔ ∃ p, o = .published k p := by
  cases o <;> simp [callShape69]

/-- General exhaustion/precheck/terminal output comparison. The only ADDED
antecedents are class equality and the left native nonpublication fact.
This closes the nonpublishing half of CellOutputGood68 without a cell or
inventory hypothesis; publication and its replay list still require work. -/
theorem nonpublished_output_same_class69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (nonpublished_added : ∀ k p, (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published k p) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 =
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2 := by
  have shape_added := (native_shape_class69 s0 store x u).trans
    ((congrArg (guardedShape69 s0) class_added).trans (native_shape_class69 s0 store x v).symm)
  have right_nonpublished_added : ∀ k p, (eval (nativeHash68 s0 store x v)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome ≠ .published k p := by
    intro k p right_added
    have left_shape_added := shape_added
    rw [right_added] at left_shape_added
    obtain ⟨q,left_added⟩ := (callShape_published69 _ k).mp left_shape_added
    exact nonpublished_added k q left_added
  rw [native_nonpublished_sim69 s0 store publish0 x u nonpublished_added,
    native_nonpublished_sim69 s0 store publish0 x v right_nonpublished_added]
  congr 1
  rw [nonpublishedView_shape69,nonpublishedView_shape69,shape_added]

#print axioms nonpublishedView_shape69
#print axioms callShape_published69
#print axioms nonpublished_output_same_class69
end PTOP.AspisPrivacyCertificate62
