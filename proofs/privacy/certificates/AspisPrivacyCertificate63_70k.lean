import AspisPrivacyCertificate63_70j

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- ADDED stable_added is explicit: only its Good attachment clause is
needed to convert the extension cell into actual-inventory overlap. -/
theorem common_cell_overlap70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (stable_added : StableGood65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)))
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (cell_added : AspisRR.Round150.StableSelection.Cell
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)
        x (classMap62 s0 store x u)) u v) :
    ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j := by
  intro j left_added right_added
  apply (cell_added.2 j _).symm
  rw [stable_added.2 x u good_added]
  exact left_added

/-- The nonce dependency is discharged on the EXACT canonical Good cell.
ADDED stable_added remains explicit, rather than silently borrowing the
other worker's unfinished native stability theorem. -/
theorem published_nonce_cell70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (stable_added : StableGood65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)))
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (cell_added : AspisRR.Round150.StableSelection.Cell
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)
        x (classMap62 s0 store x u)) u v)
    (k : Fin 8) (p : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val p) :
    u (.inr (k,.nonce)) = v (.inr (k,.nonce)) :=
  published_nonce_overlap69 s0 store publish0 x u v k p class_added published_added
    (common_cell_overlap70 s0 store publish0 stable_added x u v good_added cell_added)

#print axioms common_cell_overlap70
#print axioms published_nonce_cell70
end PTOP.AspisPrivacyCertificate62
