import CompilerRowOccEntry27
import CompilerRowEmptySteps28
import CompilerRowWalkFrontierCell28
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem transfer_entry28 p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ∃ anchor, compile_forest_from_copies w.input w.recipient.value (some w.recipient) w.change
      { anchor := p.anchor_root, nullifier := p.nullifier, recipient_commitment := some p.recipient_commitment,
        change_commitment := p.change_commitment, asset := p.asset_id } anchor s = ok (.Ok c) ∧
      pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable w.input.pair.pair_leaf
        w.input.pair.selected_second = ok (core.result.Result.Ok ()) := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr,hcfr,h⟩ := I1.bind_returns _ _ _ h
  rcases r with ru | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr
    cases Result.ok_injective hcfr
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr
  cases Result.ok_injective hcfr
  obtain ⟨r1,hr1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr1,hcfr1,h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with val | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr1
    cases Result.ok_injective hcfr1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr1
  cases Result.ok_injective hcfr1
  obtain ⟨r2,hr2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3,hr3,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr3,hcfr3,h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with r3u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr3
    cases Result.ok_injective hcfr3
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr3
  cases Result.ok_injective hcfr3
  obtain ⟨pv,hpv,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r4,hr4,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr4,hcfr4,h⟩ := I1.bind_returns _ _ _ h
  rcases r4 with r4u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr4
    cases Result.ok_injective hcfr4
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr4
  cases Result.ok_injective hcfr4
  cases r4u
  have hspend := validate_common_spend27 _ _ _ _ _ _ _ _ hr4
  obtain ⟨b,hb,h⟩ := I1.bind_returns _ _ _ h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨b1,hb1,h⟩ := I1.bind_returns _ _ _ h
  cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨o,_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨fee_sum,_,h⟩ := I1.bind_returns _ _ _ h
  have hw0 : ¬ (w.recipient.value = 0#u32) := fun hw0 => by
    simp only [hw0, ↓reduceIte] at h; cases Result.ok_injective h
  simp only [hw0, ↓reduceIte] at h
  obtain ⟨i,hi,h⟩ := I1.bind_returns _ _ _ h
  have hw1 : ¬ (w.recipient.value ≥ i) := fun hw1 => by
    simp only [hw1, ↓reduceIte] at h; cases Result.ok_injective h
  simp only [hw1, ↓reduceIte] at h
  have hw2 : ¬ (w.change.value ≥ i) := fun hw2 => by
    simp only [hw2, ↓reduceIte] at h; cases Result.ok_injective h
  simp only [hw2, ↓reduceIte] at h
  cases fee_sum with
  | none =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  | some total =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry] at h
    split at h
    · cases Result.ok_injective h
    · exact ⟨_, h, hspend⟩



theorem withdrawal_entry28 p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ∃ anchor, compile_forest_from_copies w.input p.amount none w.change
      { anchor := p.anchor_root, nullifier := p.nullifier, recipient_commitment := none,
        change_commitment := p.change_commitment, asset := p.asset_id } anchor s = ok (.Ok c) ∧
      pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable w.input.pair.pair_leaf
        w.input.pair.selected_second = ok (core.result.Result.Ok ()) := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr,hcfr,h⟩ := I1.bind_returns _ _ _ h
  rcases r with ru | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr
    cases Result.ok_injective hcfr
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr
  cases Result.ok_injective hcfr
  obtain ⟨r1,hr1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr1,hcfr1,h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with val | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr1
    cases Result.ok_injective hcfr1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr1
  cases Result.ok_injective hcfr1
  obtain ⟨r2,hr2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3,hr3,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr3,hcfr3,h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with r3u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr3
    cases Result.ok_injective hcfr3
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr3
  cases Result.ok_injective hcfr3
  obtain ⟨pv,hpv,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r4,hr4,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr4,hcfr4,h⟩ := I1.bind_returns _ _ _ h
  rcases r4 with r4u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr4
    cases Result.ok_injective hcfr4
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr4
  cases Result.ok_injective hcfr4
  cases r4u
  have hspend := validate_common_spend27 _ _ _ _ _ _ _ _ hr4
  obtain ⟨b,hb,h⟩ := I1.bind_returns _ _ _ h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨b1,hb1,h⟩ := I1.bind_returns _ _ _ h
  cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨o,_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨fee_sum,_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i,hi,h⟩ := I1.bind_returns _ _ _ h
  have hw2 : ¬ (w.change.value ≥ i) := fun hw2 => by
    simp only [hw2, ↓reduceIte] at h; cases Result.ok_injective h
  simp only [hw2, ↓reduceIte] at h
  cases fee_sum with
  | none =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  | some total =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry] at h
    split at h
    · cases Result.ok_injective h
    · exact ⟨_, h, hspend⟩


#print axioms transfer_entry28
#print axioms withdrawal_entry28
end I2
