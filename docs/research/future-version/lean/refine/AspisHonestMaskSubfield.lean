import AspisHonestSemanticSumcheck
import AspisHonestPolynomialCodec
import R1ConcretePackBasis

/-! Closure of the selected mask on a subfield. Eta zero is an explicit
additional existential-run choice; it removes the original terminal from
this particular masked polynomial, not from the model definition. Its
whole-run oracle realization remains an obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestMaskSubfield
open R0P R0P.SemSource R0P.Mask AspisR0.Opening
attribute [local instance] Classical.propDecidable Classical.typeDecidableEq
variable {K : Type} [Field K] {F : Subfield K}

theorem eqWeight_mem (S : Subfield K) (p : Fin 10 → K)
    (hp : ∀ i, p i ∈ S) (r : Fin 1024) : eqWeight p r ∈ S := by
  unfold eqWeight
  apply S.prod_mem
  intro b _
  split
  · exact S.sub_mem S.one_mem (hp b)
  · exact hp b

theorem honest0_mem (S : Subfield K) (t : Trace K) (ht : ∀ c r, t c r ∈ S)
    (alpha : Fin 10 → K) (ha : ∀ i, alpha i ∈ S) (c : Fin 29) :
    honestClaims t alpha 0 c ∈ S := by
  change (∑ r : Fin 1024, eqWeight (toR0 alpha) r * t c r) ∈ S
  apply S.sum_mem
  intro r _
  exact S.mul_mem (eqWeight_mem S _ (fun i => ha _) r) (ht c r)

theorem maskLinear_mem (S : Subfield K) (family : Nat)
    (alpha : Fin 10 → K) (ha : ∀ i, alpha i ∈ S) : maskLinear family alpha ∈ S := by
  unfold maskLinear
  apply S.sum_mem
  intro j _
  exact S.mul_mem (natCast_mem S _) (ha j)

theorem towerBasis_mem (S : Subfield K) (B : PackBasis F)
    (hi : B.i ∈ S) (hu : B.u ∈ S) (j : Fin 4) : towerBasis B j ∈ S := by
  unfold towerBasis
  split_ifs
  · exact S.one_mem
  · exact hi
  · exact hu
  · exact S.mul_mem hi hu

theorem maskValue_mem (S : Subfield K) (B : PackBasis F)
    (hi : B.i ∈ S) (hu : B.u ∈ S)
    (c1 : Fin 16 → K) (hc1 : ∀ i, c1 i ∈ S)
    (m : Fin 10 → K) (hm : ∀ i, m i ∈ S) (g : K) (hg : g ∈ S)
    (alpha : Fin 10 → K) (ha : ∀ i, alpha i ∈ S) :
    maskValue B c1 m g alpha ∈ S := by
  have hf (e : Nat) (j : Fin 4) : mulTowerBasis B (maskLinear 0 alpha ^ e) j ∈ S :=
    S.mul_mem (towerBasis_mem S B hi hu j) (S.pow_mem (maskLinear_mem S 0 alpha ha) e)
  unfold maskValue
  apply S.add_mem
  · apply S.add_mem
    · apply S.sum_mem
      intro c _
      exact S.mul_mem (hf _ _) (hc1 c)
    · exact S.mul_mem (S.add_mem S.one_mem
        (S.pow_mem (maskLinear_mem S 16 alpha ha) 26)) hg
  · apply S.sum_mem
    intro c _
    exact S.mul_mem (hf _ _) (hm c)

theorem libra_mem (S : Subfield K) (m : Fin 1024 → K) (hm : ∀ i, m i ∈ S)
    (alpha : Fin 10 → K) (ha : ∀ i, alpha i ∈ S) : libraTail m alpha ∈ S := by
  unfold libraTail
  apply S.add_mem
  all_goals
    apply S.sum_mem
    intro j _
    exact S.mul_mem (hm _) (S.pow_mem (ha _) _)

/-- No property of the public input or pre-challenges is assumed at eta zero. -/
theorem eta_zero_closed (S : Subfield K) (B : PackBasis F)
    (hi : B.i ∈ S) (hu : B.u ∈ S) (pi : Fin 1024 ≃ Fin 1024)
    (pub : Public K) (t : Trace K) (ht : ∀ c r, t c r ∈ S) (pre : Fin 14 → K)
    (alpha : Fin 10 → K) (ha : ∀ i, alpha i ∈ S) :
    virtualPolyZ (maskClaimsR0 B) pi pub B t pre 0 alpha ∈ S := by
  simp only [virtualPolyZ, zero_mul, add_zero, maskClaimsR0, honestExtra, dot_libraWeight]
  apply S.add_mem
  · exact maskValue_mem S B hi hu _ (fun c => honest0_mem S t ht alpha ha _)
      _ (fun c => honest0_mem S t ht alpha ha _) _ (honest0_mem S t ht alpha ha _) alpha ha
  · exact libra_mem S _ (fun j => ht _ _) alpha ha

#print axioms eqWeight_mem
#print axioms honest0_mem
#print axioms maskLinear_mem
#print axioms towerBasis_mem
#print axioms maskValue_mem
#print axioms libra_mem
#print axioms eta_zero_closed
end AspisRefine.HonestMaskSubfield
