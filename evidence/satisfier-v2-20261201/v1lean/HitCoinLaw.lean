import AspisPrivacyCertificate63p1

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.Weighted55P PrivacyGame
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] Finset.univ Finset.sum Fintype.card

/-- Reindex only fresh coins and tape, with the table already fixed outside. -/
theorem mass_coin_tape_joint {B J : Type} [Fintype B] [Fintype J] {N : Nat}
    (mu : (J → B) → ℚ) (nu : J → B → ℚ)
    (prod : ∀ c, mu c = ∏ j, nu j (c j))
    (E : ((J → B) × (Fin N → B)) → Prop) :
    mass (productWeight mu (uniform : (Fin N → B) → ℚ)) E =
      ∑ u : (Fin N ⊕ J) → B,
        if E ((fun j => u (.inr j)), fun i => u (.inl i)) then
          pw (Sum.elim (fun _ _ => (1 / (Fintype.card B : ℚ))) nu) u else 0 := by
  rw [mass_product]
  unfold mass uniform pw
  have core := sum_joint_uniform62 mu nu prod (fun c t => E (c,t))
  rw [tapeFintype63 N] at core
  convert core using 1
  apply Finset.sum_congr ?_ (fun u _ => rfl)
  exact congrArg (fun ft : Fintype _ => @Finset.univ _ ft) (Subsingleton.elim _ _)

#print axioms mass_coin_tape_joint
end PTOP.AspisPrivacyCertificate62
