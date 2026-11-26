import AspisPrivacyCertificate63_69aw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Nonpublication is fixed by the existing native class. The ADDED facts
are class equality and the left native branch, not simulator output. -/
theorem nonpublished_same_class69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (nonpublished_added : ∀ k p, (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published k p) :
    ∀ k p, (eval (nativeHash68 s0 store x v)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome ≠ .published k p := by
  have shape_added := (native_shape_class69 s0 store x u).trans
    ((congrArg (guardedShape69 s0) class_added).trans (native_shape_class69 s0 store x v).symm)
  intro k p right_added
  rw [right_added] at shape_added
  obtain ⟨q,left_added⟩ := (callShape_published69 _ k).mp shape_added
  exact nonpublished_added k q left_added

#print axioms nonpublished_same_class69
end PTOP.AspisPrivacyCertificate62
