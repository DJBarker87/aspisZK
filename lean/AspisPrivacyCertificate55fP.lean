import AspisPrivacyCertificate55dP
import ComposeStop45P
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate55f.lean (sha256 27e30bcad31ebe36): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 8, part f (suffix 55): the product form of the key law.

`KeysEntropy51` (pass 7) states only MARGINAL bounds on the coin law `mu`.  The weighted Hit bound
(`hit_bound_guarded55`) needs more: the coin coordinates are independent (a product law), because the
stable-cell argument integrates a selected coordinate against the product of the others.  This file names
that as the ADDED premise `KeysProduct55` (independence of the coin coordinates, each with its own atom
bound) and proves that it implies `KeysEntropy51`, so the pass-7 PreAny charge and the pass-8 Hit charge
are stated about one and the same law.  Nothing about distinctness is assumed here: conditioning on
pairwise-distinct keys is `cond_mass55`. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate55fP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate51P PTOP.Weighted55P
open PrivacyGame
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Keys
variable {B C Cn : Type} [Fintype B] [Nonempty B] [Fintype C] [Fintype Cn]

/-- ADDED PREMISE (named): the coin law is the product of per-coordinate laws `nu cn` (independent coin
coordinates), with atoms at most `1/|B|` on the non-key coordinates and at most `2^-h` on the key
coordinates. -/
structure KeysProduct55 (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop) (mu : C → ℚ) (h : Nat)
    (nu : Cn → B → ℚ) : Prop where
  nonneg : ∀ cn b, 0 ≤ nu cn b
  total : ∀ cn, ∑ b, nu cn b = 1
  prod : ∀ c, mu c = ∏ cn, nu cn (ec c cn)
  coinUniform : ∀ cn, ¬ isKey cn → ∀ b, nu cn b ≤ 1 / Fintype.card B
  keyBound : ∀ cn, isKey cn → ∀ b, nu cn b ≤ 1 / (2 ^ h : ℚ)

theorem keysProduct_total55 (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop) (mu : C → ℚ) (h : Nat)
    (nu : Cn → B → ℚ) (kp : KeysProduct55 ec isKey mu h nu) : ∑ c, mu c = 1 := by
  have e : ∑ c, mu c = ∑ z : Cn → B, ∏ cn, nu cn (z cn) := by
    refine Fintype.sum_equiv ec _ _ (fun c => ?_)
    rw [kp.prod c]
  rw [e, sum_pi_prod (B := fun _ : Cn => B) (fun cn b => nu cn b)]
  simp [kp.total]

theorem keysProduct_marginal55 (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop) (mu : C → ℚ) (h : Nat)
    (nu : Cn → B → ℚ) (kp : KeysProduct55 ec isKey mu h nu) (cn : Cn) (t : B) :
    mass mu (fun c => ec c cn = t) = nu cn t := by
  unfold mass
  have e : ∑ c, (if ec c cn = t then mu c else 0) =
      ∑ z : Cn → B, (∏ cn', nu cn' (z cn')) * (if z cn = t then (1:ℚ) else 0) := by
    refine Fintype.sum_equiv ec _ _ (fun c => ?_)
    rw [kp.prod c]
    simp only [Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero]
  rw [e, pi_marginal (T := Cn) (B := fun _ => B) (fun cn' b => nu cn' b) kp.total cn
    (fun b => if b = t then (1:ℚ) else 0)]
  simp

/-- The product form implies the pass-7 premise `KeysEntropy51`. -/
theorem keysEntropy_of_product55 (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop) (mu : C → ℚ) (h : Nat)
    (nu : Cn → B → ℚ) (kp : KeysProduct55 ec isKey mu h nu) : KeysEntropy51 ec isKey mu h where
  nonneg := fun c => by
    rw [kp.prod c]; exact Finset.prod_nonneg (fun cn _ => kp.nonneg cn _)
  total := keysProduct_total55 ec isKey mu h nu kp
  coinUniform := fun cn hcn t => by
    rw [keysProduct_marginal55 ec isKey mu h nu kp cn t]; exact kp.coinUniform cn hcn t
  keyBound := fun cn hcn t => by
    rw [keysProduct_marginal55 ec isKey mu h nu kp cn t]; exact kp.keyBound cn hcn t

end Keys

end PTOP.AspisPrivacyCertificate55fP

#print axioms PTOP.AspisPrivacyCertificate55fP.keysProduct_total55
#print axioms PTOP.AspisPrivacyCertificate55fP.keysProduct_marginal55
#print axioms PTOP.AspisPrivacyCertificate55fP.keysEntropy_of_product55
