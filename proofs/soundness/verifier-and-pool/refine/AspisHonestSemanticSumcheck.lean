import AspisHonestSumcheck
import R0P.MaskProtocol
import R0P.MaskValue

/-! Forward semantic polynomial construction for the existing selected mask.
The degree premise of the generic constructor is discharged. This proves
identities for the actual Boolean sum; it does not identify that sum with the
protocol's mask claim, construct a valid full trace or serialize the polynomials. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSemanticSumcheck
open R0P R0P.SemSource R0P.Mask R0P.Sumcheck
variable {K : Type} [Field K] {F : Subfield K}

theorem degree (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024) (pub : Public K)
    (t : Trace K) (pre : Fin 14 → K) (eta : K) :
    IndDeg 27 10 (virtualPolyZ (maskClaimsR0 B) pi pub B t pre eta) :=
  virtualPolyZ_indDeg (maskClaimsR0 B) (maskClaimsR0_vdeg B) pi pub B t pre eta

def polys (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024) (pub : Public K)
    (t : Trace K) (pre : Fin 14 → K) (eta : K) (alpha : Fin 10 → K) :
    Fin 10 → Polynomial K :=
  HonestSumcheck.polys 27 10 _ (degree B pi pub t pre eta) alpha

/-- No assumed degree, semantic check or acceptance: correct-sum completeness
for arbitrary trace data and arbitrary challenges. -/
theorem honest_semantic_sumcheck (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024)
    (pub : Public K) (t : Trace K) (pre : Fin 14 → K) (eta : K) (alpha : Fin 10 → K) :
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi pub B t pre eta)
      (bsum 10 (virtualPolyZ (maskClaimsR0 B) pi pub B t pre eta))
      (polys B pi pub t pre eta alpha) alpha :=
  HonestSumcheck.honest_accept 27 10 _ (degree B pi pub t pre eta) alpha

theorem semantic_polys_causal (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024)
    (pub : Public K) (t : Trace K) (pre : Fin 14 → K) (eta : K)
    (alpha beta : Fin 10 → K) (i : Fin 10)
    (hprefix : ∀ j : Fin 10, j.val < i.val → alpha j = beta j) :
    polys B pi pub t pre eta alpha i = polys B pi pub t pre eta beta i :=
  HonestSumcheck.polys_causal 27 10 _ (degree B pi pub t pre eta) alpha beta i hprefix

/-- The exact outstanding sum identity is exposed, not assumed: the constructed
sumcheck starts from maskTotal + eta * originalTotal. -/
theorem honest_initial_sum (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024)
    (pub : Public K) (t : Trace K) (pre : Fin 14 → K) (eta : K) :
    bsum 10 (virtualPolyZ (maskClaimsR0 B) pi pub B t pre eta) =
      maskTotal (maskClaimsR0 B) pi t + eta * originalTotal pub B t pre := by
  rw [R0P.Sumcheck.bsum_eq_bsumB]
  exact virtualPolyZ_total (maskClaimsR0 B) pi pub B t pre eta

#print axioms degree
#print axioms honest_semantic_sumcheck
#print axioms semantic_polys_causal
#print axioms honest_initial_sum
end AspisRefine.HonestSemanticSumcheck
