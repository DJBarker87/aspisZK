import AspisPrivacyCertificate63p0
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate51P PTOP.Weighted55P
open PrivacyGame PrivacyGame.Chain AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] Finset.univ Finset.sum Fintype.card

def canonicalCoinFT63 {B J : Type} [Fintype B] [Fintype J] : Fintype (J → B) := inferInstance
def canonicalTableFT63 {A B : Type} [Fintype A] [Fintype B] : Fintype (A → B) := inferInstance
def canonicalSpaceFT63 {A B J : Type} [Fintype A] [Fintype B] [Fintype J] (N : Nat) :
    Fintype (Space A B (J → B) N) := inferInstance
def canonicalJointFT63 {B J : Type} [Fintype B] [Fintype J] (N : Nat) :
    Fintype ((Fin N ⊕ J) → B) := inferInstance

/-- The product-law identity is independent of finite enumeration implementations.
ADDED `product_added` is the same coin product-law premise. -/
theorem mass_joint_any63 {A B J : Type} [Fintype A] [Fintype B] [Nonempty B]
    [Fintype J] {N : Nat} (mu : (J → B) → ℚ) (nu : J → B → ℚ)
    (product_added : ∀ c, mu c = ∏ j, nu j (c j))
    (e : Space A B (J → B) N → Prop)
    (coinFT : Fintype (J → B)) (spaceFT : Fintype (Space A B (J → B) N))
    (tableFT : Fintype (A → B)) (jointFT : Fintype ((Fin N ⊕ J) → B)) :
    letI : Fintype (J → B) := coinFT
    letI : Fintype (Space A B (J → B) N) := spaceFT
    letI : Fintype (A → B) := tableFT
    letI : Fintype ((Fin N ⊕ J) → B) := jointFT
    mass (weightK51 (A := A) (B := B) (N := N) mu) e =
      mean (fun x : A → B => ∑ u : (Fin N ⊕ J) → B,
        if e (x,(fun j => u (.inr j)),fun i => u (.inl i)) then
          pw (Sum.elim (fun _ _ => (1 / (Fintype.card B : ℚ))) nu) u else 0) := by
  have hcoin : coinFT = canonicalCoinFT63 := Subsingleton.elim _ _
  have hspace : spaceFT = canonicalSpaceFT63 N := Subsingleton.elim _ _
  have htable : tableFT = canonicalTableFT63 := Subsingleton.elim _ _
  have hjoint : jointFT = canonicalJointFT63 N := Subsingleton.elim _ _
  subst coinFT
  subst spaceFT
  subst tableFT
  subst jointFT
  exact mass_joint63 mu nu product_added e

#print axioms mass_joint_any63
end PTOP.AspisPrivacyCertificate62
