import AspisPrivacyCertificate63_69t

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeSeparation36sP PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- The native labelled call has the same class-determined outcome shape. -/
theorem native_labelled_shape69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    callShape69 (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome =
      guardedShape69 s0 (classMap62 s0 store x u) := by
  have shape_added := native_shape_class69 s0 store x u
  rw [labelled_guarded_native36s] at shape_added
  exact shape_added

/-- Class equality supplies the other publishing endpoint at the same
attempt index, without comparing publications or assuming Good. -/
theorem published_same_class69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State) (k : Fin 8) (p : Publication)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val p) :
    ∃ q, (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val q := by
  have shape_added := (native_labelled_shape69 s0 store x v).trans
    ((congrArg (guardedShape69 s0) class_added).symm.trans (native_labelled_shape69 s0 store x u).symm)
  rw [published_added] at shape_added
  exact (callShape_published69 _ k.val).mp shape_added

/-- The published nonce is fixed by the actual common-inventory complement.
The right publication branch and both nonselection facts are discharged;
stability, Good and whole-output equality are not assumed. -/
theorem published_nonce_overlap69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (k : Fin 8) (p : Publication)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val p)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    u (.inr (k,.nonce)) = v (.inr (k,.nonce)) := by
  obtain ⟨q,right_published_added⟩ := published_same_class69 s0 store x u v k p class_added published_added
  exact overlap_added _
    (published_nonce_unselected69 s0 store publish0 x u k p published_added)
    (published_nonce_unselected69 s0 store publish0 x v k q right_published_added)

#print axioms native_labelled_shape69
#print axioms published_same_class69
#print axioms published_nonce_overlap69
end PTOP.AspisPrivacyCertificate62
