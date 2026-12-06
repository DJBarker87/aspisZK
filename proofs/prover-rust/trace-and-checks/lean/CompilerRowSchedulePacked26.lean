import CompilerRowScheduleLanes26
import I3SchedulePacked
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- A packed accumulation of vanishing lanes onto vanishing old lanes vanishes. -/
theorem preweighted_zero26 (old values : Nat → Polynomial QM31Exact) (x : QM31Exact) (start count : Nat)
    (ho : ∀ j, (old j).eval x = 0) (hv : ∀ j, j < count → (values j).eval x = 0) (j : Nat) :
    (preweightedPolynomial old values start count j).eval x = 0 := by
  have hu : ∀ g s, (unalignedValuePolynomial values start count g s).eval x = 0 := by
    intro g s
    unfold unalignedValuePolynomial
    split_ifs with h
    · exact hv _ (by omega)
    · simp
  unfold preweightedPolynomial preweightedPrefixPolynomial unalignedPackedPolynomial towerPackPolynomial
  split_ifs
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hu, ho, mul_zero, add_zero]
  · exact ho j

/-- If all sixteen initial lanes and all sixteen absorption lanes vanish, the packed schedule summand
vanishes (the `old` accumulator is the zero array, as in `semanticFourPrefixPolynomial`). -/
theorem schedule_packed_zero26 (variant : SemanticVariant) (high low opening : Nat → Polynomial QM31Exact)
    (x : QM31Exact)
    (h1 : ∀ k, k < 16 → ((semanticSchedulePolynomial variant high low opening).1 k).eval x = 0)
    (h2 : ∀ k, k < 16 → ((semanticSchedulePolynomial variant high low opening).2 k).eval x = 0) (j : Nat) :
    (schedulePackedPolynomial variant high low opening (fun _ => 0) j).eval x = 0 := by
  unfold schedulePackedPolynomial
  exact preweighted_zero26 _ _ x 16 16
    (fun j => preweighted_zero26 _ _ x 0 16 (fun _ => by simp) h1 j) h2 j

set_option maxHeartbeats 1000000 in
/-- The packed schedule summand of the oracle's composition vanishes at every Boolean row of the honest
witness, for a successful PRIVATE-TRANSFER compile's schedule bank facts. -/
theorem schedule_summand_zero_PT26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c true) (columns : QColumns)
    (hag : ColumnsAgreePoseidon25 columns c) (point z : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat)
    (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i) (j : Nat) :
    (schedulePackedPolynomial .PrivateTransfer (pointHighPolynomial point) (pointLowPolynomial point) z
      (fun _ => 0) j).eval x = 0 := by
  have L := schedule_lanes_zero_PT26 std c hnz hb columns hag point z x r0 hr0 hp hz
  exact schedule_packed_zero26 _ _ _ _ x (fun k hk => (L k hk).1) (fun k hk => (L k hk).2) j

set_option maxHeartbeats 1000000 in
theorem schedule_summand_zero_W26 (std : I2.StdRangeInclusiveContains) (c : I1.Compilation)
    (hnz : I2.NodeZeroRows25 c) (hb : I2.SchedBank26 c false) (columns : QColumns)
    (hag : ColumnsAgreePoseidon25 columns c) (point z : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat)
    (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i) (j : Nat) :
    (schedulePackedPolynomial .Withdrawal (pointHighPolynomial point) (pointLowPolynomial point) z
      (fun _ => 0) j).eval x = 0 := by
  have L := schedule_lanes_zero_W26 std c hnz hb columns hag point z x r0 hr0 hp hz
  exact schedule_packed_zero26 _ _ _ _ x (fun k hk => (L k hk).1) (fun k hk => (L k hk).2) j

#print axioms schedule_summand_zero_PT26
#print axioms schedule_summand_zero_W26
end I3
