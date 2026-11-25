import AspisRRSalt131Collision

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt131
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundSalt2 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt17

/-- A leaf alias between two derivation coordinates implies a seed collision
or a salt-output collision, provided each leaf uses its stated oracle answer. -/
theorem leaf_alias_collision {n : Nat} (D : R3Data) (t : Fin (8*n) → NZ)
    (H : Bytes → State) (i j : Fin (Fintype.card (DerivIndex n))) (hij : i ≠ j)
    (f g : Nat) (pay pay' : Nat → Bytes) (sal sal' : Nat → State) (u v : Nat)
    (hi : sal u = H (derivAddress D t i))
    (hj : sal' v = H (derivAddress D t j))
    (halias : famAddr f pay sal u = famAddr g pay' sal' v) :
    ¬ Function.Injective t ∨ SaltOutputCollision D t H := by
  by_cases ht : Function.Injective t
  · right
    refine ⟨i, j, fun h => hij ((derivation_inputs_distinct D t ht) h), ?_⟩
    exact hi.symm.trans ((AspisRR.RoundSalt130.leaf_alias_salts f g pay pay' sal sal' u v halias).trans hj)
  · exact Or.inl ht

theorem derivation_count (n : Nat) : Fintype.card (DerivIndex n) = 24*n*262144 := by
  simp [DerivIndex]
  omega

#print axioms leaf_alias_collision
#print axioms derivation_count
end AspisRR.RoundSalt131
end
