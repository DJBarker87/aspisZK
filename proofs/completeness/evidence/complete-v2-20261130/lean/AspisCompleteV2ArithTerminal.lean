import AspisHonestSemanticSumcheck
import R0P.SemHonest

/-! COMPLETENESS row 12, part 5 (30 November 2026): the zero terminal cube sum, reduced
structurally to per-row constraint vanishing. Status: target not yet established.

The semantic sumcheck's oracle is `virtualPolyZ = mask + eta * virtualPoly`; its Boolean sum is
`maskTotal + eta * originalTotal` (`R0P.Mask.virtualPolyZ_total`). The constructed spend of the
Honest* family proves the semantic checks only at `eta = 0` (`HonestSumcheckChecks.placed_checks`),
where `originalTotal` does not enter. For a general oracle `eta` is arbitrary, so completeness
needs `originalTotal pub B t pre = 0` at the run's challenge prefix `pre`.

`originalTotal_zero` proves it from three per-trace facts, using the existing Boolean-row form of
the terminal (`R0P.SemSource.honestRows`, no premise) and linearity of the Boolean sum; no large
term is evaluated:
* `A_lanes`: every one of the 29 production lanes (4 Poseidon, 24 packed semantic, 1 copy)
  vanishes at every Boolean row, at the run's `lam = pre 0`, `chi = pre 1`;
* `A_H1`: the helper column 26 sums to zero over the 1024 rows;
* `A_H1inactive`: its sum over the copy-inactive rows is zero.
`semantic_accept_any_eta` then gives the semantic sumcheck's acceptance with the mask-only claim
for EVERY `eta` and EVERY `alpha`. Note: column 26 is computed after `lam`, `chi`, so `t` is the
trace completed at the run's challenges; `A_lanes` cannot be asked for all `lam`, `chi`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CompleteV2.Arith
open R0P R0P.SemSource R0P.Mask R0P.Sumcheck
variable {K : Type} [Field K] {F : Subfield K}

/-- The terminal Boolean sum vanishes from per-row lane vanishing and the two helper totals. -/
theorem originalTotal_zero (pub : Public K) (B : PackBasis F) (t : Trace K) (pre : Fin 14 → K)
    (A_lanes : ∀ (b : Fin 10 → Bool) (i : Fin 29), laneOf t pub (pre 0) (pre 1) B i b = 0)
    (A_H1 : bsumB 10 (fun b => t 26 (rowOf b)) = 0)
    (A_H1inactive : bsumB 10 (fun b =>
      (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) * t 26 (rowOf b)) = 0) :
    originalTotal pub B t pre = 0 := by
  unfold originalTotal
  have hl : ∀ b, lanesComp (pre 2) (laneOf t pub (pre 0) (pre 1) B) b = 0 := by
    intro b
    unfold lanesComp
    apply Finset.sum_eq_zero
    intro i _
    rw [A_lanes b i, mul_zero]
  simp only [honestRows pub B t pre, hl, mul_zero, zero_add]
  rw [bsumB_add, bsumB_smul, bsumB_smul, A_H1, A_H1inactive, mul_zero, mul_zero, add_zero]

/-- The initial claim of the semantic sumcheck does not depend on `eta`. -/
theorem initial_claim_eta_free (maskClaims : (Fin 29 → K) → (Fin 29 → K) → (Fin 10 → K) → K)
    (pi : Fin 1024 ≃ Fin 1024) (pub : Public K) (B : PackBasis F) (t : Trace K)
    (pre : Fin 14 → K) (eta : K)
    (A_lanes : ∀ (b : Fin 10 → Bool) (i : Fin 29), laneOf t pub (pre 0) (pre 1) B i b = 0)
    (A_H1 : bsumB 10 (fun b => t 26 (rowOf b)) = 0)
    (A_H1inactive : bsumB 10 (fun b =>
      (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) * t 26 (rowOf b)) = 0) :
    bsum 10 (virtualPolyZ maskClaims pi pub B t pre eta) = maskTotal maskClaims pi t := by
  rw [bsum_eq_bsumB, virtualPolyZ_total, originalTotal_zero pub B t pre A_lanes A_H1 A_H1inactive,
    mul_zero, add_zero]

/-- The honest semantic sumcheck accepts with the mask-only claim for every `eta` and `alpha`. -/
theorem semantic_accept_any_eta (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024) (pub : Public K)
    (t : Trace K) (pre : Fin 14 → K) (eta : K) (alpha : Fin 10 → K)
    (A_lanes : ∀ (b : Fin 10 → Bool) (i : Fin 29), laneOf t pub (pre 0) (pre 1) B i b = 0)
    (A_H1 : bsumB 10 (fun b => t 26 (rowOf b)) = 0)
    (A_H1inactive : bsumB 10 (fun b =>
      (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) * t 26 (rowOf b)) = 0) :
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi pub B t pre eta)
      (maskTotal (maskClaimsR0 B) pi t)
      (HonestSemanticSumcheck.polys B pi pub t pre eta alpha) alpha := by
  rw [← initial_claim_eta_free (maskClaimsR0 B) pi pub B t pre eta A_lanes A_H1 A_H1inactive]
  exact HonestSemanticSumcheck.honest_semantic_sumcheck B pi pub t pre eta alpha

#print axioms originalTotal_zero
#print axioms initial_claim_eta_free
#print axioms semantic_accept_any_eta
end AspisRefine.CompleteV2.Arith
end
