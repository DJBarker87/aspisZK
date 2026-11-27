import AspisHonestScheduleTrace
import AspisHonestMaskIdentity

/-! A pointwise existential-run option: theta and mu are explicitly zero.
No good-challenge exclusion is needed for model nonemptiness. This proves the
original sum and selected mask initial claim for this prefix; it does not
prove ProductionHolds, arbitrary-challenge honest completeness, serialization,
or consistency of a whole-run oracle. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSelectedSemantic
open R0P R0P.SemSource R0P.Mask R0P.Sumcheck
variable {K : Type} [Field K] {F : Subfield K}
attribute [local irreducible] poseidonTransition poseidonPermutation

def pre (lam chi : K) (zc : Fin 10 → K) : Fin 14 → K := fun j =>
  if j.val = 0 then lam else if j.val = 1 then chi
  else if h : 3 ≤ j.val ∧ j.val < 13 then zc ⟨j.val-3, by omega⟩ else 0

theorem lanesComp_zero (lanes : Fin 29 → (Fin 10 → Bool) → K) (b : Fin 10 → Bool) :
    lanesComp 0 lanes b = lanes 0 b := by
  unfold lanesComp
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    zero_pow (Nat.succ_ne_zero _), zero_mul, Finset.sum_const_zero, add_zero]

theorem first_lane_zero (pub : Public K) (A : Trace K) (B : PackBasis F)
    (lam chi : K) (b : Fin 10 → Bool) :
    laneOf (HonestScheduleTrace.trace pub A) pub lam chi B 0 b = 0 := by
  have hz (lane : Fin 16) : poseidonScalarResidual
      (rowOpenings (HonestScheduleTrace.trace pub A) (rowOf b))
      (g2SumHigh (rowSel (rowOf b)) 0 57 (by omega))
      (g2Low (rowSel (rowOf b))) lane = 0 :=
    HonestScheduleTrace.poseidon_holds pub A (rowOf b) _ (List.mem_ofFn.mpr ⟨lane, rfl⟩)
  simp only [laneOf, Fin.val_zero, dite_eq_left (show 0 < 4 by omega)]
  change pack4 B (fun limb : Fin 4 => poseidonScalarResidual
    (rowOpenings (HonestScheduleTrace.trace pub A) (rowOf b))
    (g2SumHigh (rowSel (rowOf b)) 0 57 (by omega))
    (g2Low (rowSel (rowOf b))) ⟨4*0+limb.val, by omega⟩) = 0
  simp only [hz, pack4, mul_zero, add_zero]

theorem boolean_zero (pub : Public K) (A : Trace K) (B : PackBasis F)
    (lam chi : K) (zc : Fin 10 → K) (b : Fin 10 → Bool) :
    virtualPoly pub B (HonestScheduleTrace.trace pub A) (pre lam chi zc) (ofBool b) = 0 := by
  rw [honestRows pub B (HonestScheduleTrace.trace pub A)]
  have ht : pre lam chi zc 2 = 0 := by simp [pre]
  have hm : pre lam chi zc 13 = 0 := by simp [pre]
  rw [ht, hm, lanesComp_zero, first_lane_zero]
  simp only [mul_zero, zero_mul, zero_pow (by omega : 2 ≠ 0), add_zero]

theorem boolean_sum_zero (n : Nat) : bsumB n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [bsumB, ih, add_zero]

theorem original_total_zero (pub : Public K) (A : Trace K) (B : PackBasis F)
    (lam chi : K) (zc : Fin 10 → K) :
    originalTotal pub B (HonestScheduleTrace.trace pub A) (pre lam chi zc) = 0 := by
  unfold originalTotal
  have h : (fun b => virtualPoly pub B (HonestScheduleTrace.trace pub A)
      (pre lam chi zc) (ofBool b)) = (fun _ => 0) :=
    funext (boolean_zero pub A B lam chi zc)
  rw [h]
  exact boolean_sum_zero 10

theorem initial_claim (pub : Public K) (A : Trace K) (B : PackBasis F)
    (pi : Fin 1024 ≃ Fin 1024) (lam chi : K) (zc : Fin 10 → K) (eta : K) :
    bsum 10 (virtualPolyZ (maskClaimsR0 B) pi pub B (HonestScheduleTrace.trace pub A)
      (pre lam chi zc) eta) = HonestMaskIdentity.claim B pi (HonestScheduleTrace.trace pub A) := by
  rw [HonestMaskIdentity.initial_sum, original_total_zero, mul_zero, add_zero]

theorem selected_sumcheck (pub : Public K) (A : Trace K) (B : PackBasis F)
    (pi : Fin 1024 ≃ Fin 1024) (lam chi : K) (zc : Fin 10 → K)
    (eta : K) (alpha : Fin 10 → K) :
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi pub B (HonestScheduleTrace.trace pub A)
      (pre lam chi zc) eta) (HonestMaskIdentity.claim B pi (HonestScheduleTrace.trace pub A))
      (HonestSemanticSumcheck.polys B pi pub (HonestScheduleTrace.trace pub A)
        (pre lam chi zc) eta alpha) alpha := by
  rw [← initial_claim pub A B pi lam chi zc eta]
  exact HonestSemanticSumcheck.honest_semantic_sumcheck B pi pub _ _ eta alpha

#print axioms lanesComp_zero
#print axioms first_lane_zero
#print axioms boolean_zero
#print axioms boolean_sum_zero
#print axioms original_total_zero
#print axioms initial_claim
#print axioms selected_sumcheck
end AspisRefine.HonestSelectedSemantic
