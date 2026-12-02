import CompilerRowOccFinal27
import CompilerRowDigestFinal27
import CompilerRowAmount27
import CompilerRowScalarLanes26
import CompilerRowSchedulePacked26
import CompilerRowPathSummand26
import CompilerRowValueOpenSummand23
import CompilerRowColumnsAgree24
import I3SemanticPackedModel
import I3PartialHypS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

theorem preweighted_old_eval27 (old values : Nat → Polynomial QM31Exact) (x : QM31Exact) (start count j : Nat) :
    (preweightedPolynomial old values start count j).eval x =
      (old j).eval x + (preweightedPolynomial (fun _ => 0) values start count j).eval x := by
  unfold preweightedPolynomial preweightedPrefixPolynomial
  split_ifs <;> simp

/-- The four-prefix of the semantic packed polynomial vanishes when each of its four packed summands (taken over a
zero accumulator) vanishes. -/
theorem four_prefix_zero27 (fee : Polynomial QM31Exact) (variant : SemanticVariant) (high low z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hS : ∀ j, (schedulePackedPolynomial variant high low z (fun _ => 0) j).eval x = 0)
    (hP : ∀ j, (pathPackedPolynomial high low z succ (fun _ => 0) j).eval x = 0)
    (hV : ∀ j, (valuePackedPolynomial fee high low z succ xor (fun _ => 0) j).eval x = 0)
    (hO : ∀ j, (occupancyPackedPolynomial variant high low z (fun _ => 0) j).eval x = 0) (j : Nat) :
    (semanticFourPrefixPolynomial fee variant high low z succ xor j).eval x = 0 := by
  have occ_lin : ∀ old j, (occupancyPackedPolynomial variant high low z old j).eval x =
      (old j).eval x + (occupancyPackedPolynomial variant high low z (fun _ => 0) j).eval x := by
    intro old j; unfold occupancyPackedPolynomial; exact preweighted_old_eval27 _ _ x _ _ j
  have path_lin : ∀ old j, (pathPackedPolynomial high low z succ old j).eval x =
      (old j).eval x + (pathPackedPolynomial high low z succ (fun _ => 0) j).eval x := by
    intro old j; unfold pathPackedPolynomial; exact preweighted_old_eval27 _ _ x _ _ j
  have val_lin : ∀ old j, (valuePackedPolynomial fee high low z succ xor old j).eval x =
      (old j).eval x + (valuePackedPolynomial fee high low z succ xor (fun _ => 0) j).eval x := by
    intro old j
    unfold valuePackedPolynomial
    rw [preweighted_old_eval27 (preweightedPolynomial (preweightedPolynomial old _ 49 33) _ 49 31) _ x 82 2 j,
      preweighted_old_eval27 (preweightedPolynomial old _ 49 33) _ x 49 31 j,
      preweighted_old_eval27 old _ x 49 33 j,
      preweighted_old_eval27 (preweightedPolynomial (preweightedPolynomial (fun _ => 0) _ 49 33) _ 49 31) _ x 82 2 j,
      preweighted_old_eval27 (preweightedPolynomial (fun _ => 0) _ 49 33) _ x 49 31 j,
      preweighted_old_eval27 (fun _ => 0) _ x 49 33 j]
    simp only [Polynomial.eval_zero]
    ring
  unfold semanticFourPrefixPolynomial
  rw [occ_lin, val_lin, path_lin, hS j, hP j, hV j, hO j]
  simp

theorem semantic_packed_zero27 (sp : DigestPublic) (high low z succ xor digest : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hF : ∀ j, (semanticFourPrefixPolynomial (C (baseToQ (absM31 sp.fee_amount))) sp.variant high low z succ xor j).eval x = 0)
    (hD : ∀ j, j < 8 → (digest j).eval x = 0)
    (hSc : ∀ j, (semanticScalarPolynomial sp high low z j).eval x = 0) (j : Nat) :
    (semanticPackedPolynomial sp high low z succ xor digest j).eval x = 0 := by
  unfold semanticPackedPolynomial
  exact preweighted_zero26 _ _ x 92 2 (fun j => preweighted_zero26 _ _ x 84 8 hF hD j) (fun j _ => hSc j) j

/-- All terminal summands of the semantic packed polynomial vanish at every Boolean row, from the compiler-side facts of
one successful compile (schedule, path, value, occupancy, asset, digest cells) and the per-execution column
agreement.  Retained: `hvar` (terminal variant is the compile's variant), `hasset`, `hW` (the public withdrawal amount is the
compile's amount cell), the five-plus-three digest cell families `hdig` (walk rows and carry binding not discharged), the lane
identifications `hz hs hx`, and the column agreements `hag23`, `hagC` (each derived from the same masking frame). -/
theorem terminal_summands_zero27 (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
    (c : I1.Compilation) (tr : Bool) (sp : DigestPublic)
    (hnz : I2.NodeZeroRows25 c) (hsb : I2.SchedBank26 c tr) (hpb : I2.PathBank26 c)
    (hcons : absM31 (I2.bankWord9 c 0 1014) - absM31 (I2.bankWord9 c 1 1014) - absM31 (I2.bankWord9 c 2 1014) = 0 ∧
      absM31 (I2.bankWord9 c 0 1015) - absM31 (I2.bankWord9 c 1 1015) - absM31 sp.fee_amount = 0)
    (hrange : ∀ j, j < 3 → I2.ValueRangeRows22 c j)
    (hocc : OccBank27 c tr) (a : U32) (hasb : I2.AssetBank26 c tr a) (hdig : DigestCells27 c sp)
    (hvar : sp.variant = if tr then .PrivateTransfer else .Withdrawal) (hasset : sp.asset_id = a)
    (hW : tr = false → ∃ a', I2.bankWord9 c 10 1010 = a' ∧ sp.withdrawal_amount = some a')
    (columns : QColumns) (hag23 : ColumnsAgree23 columns c) (hagC : ColumnsAgreeCopy27 columns c)
    (point z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hs : ∀ i, i < 16 → succ i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i)
    (hx : ∀ i, i < 16 → xor i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 2 i)
    (hpartial : PartialBlockZeroS7 point z succ xor x) (j : Nat) :
    (semanticPackedPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z succ xor
      (publicDigestPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z) j).eval x = 0 := by
  have hagP := columns_agree_poseidon_of_copy27 columns c hagC
  have hagPath := columns_agree_path27 columns c hagC
  have hvT : tr = true → sp.variant = .PrivateTransfer := fun h => by subst h; simpa using hvar
  have hvF : tr = false → sp.variant = .Withdrawal := fun h => by subst h; simpa using hvar
  refine semantic_packed_zero27 sp _ _ z succ xor _ x ?_ ?_ ?_ j
  · intro j'
    refine four_prefix_zero27 (C (baseToQ (absM31 sp.fee_amount))) sp.variant _ _ z succ xor x ?_ ?_ ?_ ?_ j'
    · intro j''
      cases tr
      · rw [hvF rfl]
        exact schedule_summand_zero_W26 std c hnz hsb columns hagP point z x r0 hr0 hp hz j''
      · rw [hvT rfl]
        exact schedule_summand_zero_PT26 std c hnz hsb columns hagP point z x r0 hr0 hp hz j''
    · intro j''
      exact path_summand_zero26 c hpb columns hagPath point z succ x r0 hr0 hp hz hs j''
    · intro j''
      unfold valuePackedPolynomial
      exact preweighted_zero26 _ _ x 82 2
        (fun j => preweighted_zero26 _ _ x 49 31
          (fun j => preweighted_zero26 _ _ x 49 33 (fun _ => by simp)
            (fun j hj => value_range_summand_zero23 c columns hag23 point z succ xor x r0 hr0 hp j
              (fun i hi => hz i (by omega)) (fun i hi => hs i (by omega)) (fun i hi => hx i (by omega)) hrange) j)
          (fun j hj => hpartial j hj) j)
        (fun j _ => value_conservation_summand_zero23 platform c columns hag23 sp.fee_amount
          (Polynomial.C (baseToQ (absM31 sp.fee_amount))) point z succ x r0 hr0 hp j
          (fun i hi => hz i (by omega)) (fun i hi => hs i (by omega)) (by simp) hcons) j''
    · intro j''
      exact occupancy_summand_zero_row27 c tr hocc sp.variant hvar columns hagC point z x r0 hr0 hp hz j''
  · intro j' hj'
    exact public_digest_zero27 platform c sp hdig columns hagP point z x r0 hr0 hp hz j' hj'
  · intro j'
    refine scalar_summand_zero26 platform sp c tr a hasb hasset ?_ columns hagP point z x r0 hr0 hp hz ?_ j'
    · intro h
      cases tr
      · rw [hvF rfl] at h; cases h
      · rfl
    · intro hw _ hsel
      cases tr
      · obtain ⟨a', hcell, hamt⟩ := hW rfl
        exact withdrawal_amount_hW27 platform sp c a' hcell hamt columns hagC point z x r0 hr0 hp hz hw ‹_› hsel
      · rw [hvT rfl] at hw; cases hw

#print axioms preweighted_old_eval27
#print axioms four_prefix_zero27
#print axioms semantic_packed_zero27
#print axioms terminal_summands_zero27
end I3
