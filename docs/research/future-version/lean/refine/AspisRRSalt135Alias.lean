import AspisRRSalt131Alias

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt135
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundSalt2 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt17

/-- In the swapped world the replacement is the answer at the selected
    derivation address. An alias with another derivation-coordinate leaf
    is therefore a collision in that world. -/
theorem replacement_alias_collision {n : Nat} (D : R3Data)
    (t : Fin (8*n) → NZ) (H : Bytes → State) (a b : Bytes)
    (i j : Fin (Fintype.card (DerivIndex n))) (hij : i ≠ j)
    (f g : Nat) (pay pay' : Nat → Bytes) (sal sal' : Nat → State) (u v : Nat)
    (hi : sal u = (H ∘ Equiv.swap a b) (derivAddress D t i))
    (hj : sal' v = (H ∘ Equiv.swap a b) (derivAddress D t j))
    (halias : famAddr f pay sal u = famAddr g pay' sal' v) :
    ¬ Function.Injective t ∨ RoundSalt131.SaltOutputCollision D t (H ∘ Equiv.swap a b) :=
  RoundSalt131.leaf_alias_collision D t (H ∘ Equiv.swap a b) i j hij
    f g pay pay' sal sal' u v hi hj halias

/-- Outside the two collision events in the swapped world, no other
    derivation-coordinate leaf aliases the replacement leaf. -/
theorem replacement_ne_other_leaf {n : Nat} (D : R3Data)
    (t : Fin (8*n) → NZ) (H : Bytes → State) (a b : Bytes)
    (ht : Function.Injective t)
    (hc : ¬ RoundSalt131.SaltOutputCollision D t (H ∘ Equiv.swap a b))
    (i j : Fin (Fintype.card (DerivIndex n))) (hij : i ≠ j)
    (f g : Nat) (pay pay' : Nat → Bytes) (sal sal' : Nat → State) (u v : Nat)
    (hi : sal u = (H ∘ Equiv.swap a b) (derivAddress D t i))
    (hj : sal' v = (H ∘ Equiv.swap a b) (derivAddress D t j)) :
    famAddr f pay sal u ≠ famAddr g pay' sal' v := by
  intro halias
  rcases replacement_alias_collision D t H a b i j hij f g pay pay' sal sal' u v hi hj halias with hs | hs
  · exact hs ht
  · exact hc hs

#print axioms replacement_alias_collision
#print axioms replacement_ne_other_leaf
end AspisRR.RoundSalt135
end
