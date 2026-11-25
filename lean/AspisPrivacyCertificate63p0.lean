import AspisPrivacyCertificate51P
import AspisPrivacyCertificate55aP
import AspisPrivacyCertificate62ad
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

/-- Finite enumerations are unique even when their equality procedures differ. -/
theorem tapeFintype63 {B : Type} [Fintype B] (N : Nat) :
    @Pi.instFintype (Fin N) (fun _ => B) (Classical.decEq (Fin N)) (Fin.fintype N) (fun _ => inferInstance) =
    @Pi.instFintype (Fin N) (fun _ => B) (instDecidableEqFin N) (Fin.fintype N) (fun _ => inferInstance) :=
  Subsingleton.elim _ _

/-- Symbolic joint-law core. ADDED `product_added` is only coin independence. -/
theorem mass_joint63 {A B J : Type} [Fintype A] [Fintype B] [Nonempty B]
    [Fintype J] {N : Nat} (mu : (J → B) → ℚ) (nu : J → B → ℚ)
    (product_added : ∀ c, mu c = ∏ j, nu j (c j))
    (e : Space A B (J → B) N → Prop) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) e =
      mean (fun x : A → B => ∑ u : (Fin N ⊕ J) → B,
        if e (x,(fun j => u (.inr j)),fun i => u (.inl i)) then
          pw (Sum.elim (fun _ _ => (1 / (Fintype.card B : ℚ))) nu) u else 0) := by
  rw [massK51 mu e]
  have table_core := table_joint_product62 (X := A → B) (I := Fin N) (J := J) (B := B)
    mu nu product_added (fun x c t => e (x,c,t))
  unfold uniform mass mean pw
  rw [tapeFintype63 N] at table_core
  convert table_core using 1 <;> congr 1
  apply Finset.sum_congr rfl
  intro x hx
  refine Finset.sum_congr ?_ (fun u _ => rfl)
  exact congrArg (fun ft : Fintype _ => @Finset.univ _ ft) (Subsingleton.elim _ _)

#print axioms tapeFintype63
#print axioms mass_joint63
end PTOP.AspisPrivacyCertificate62
