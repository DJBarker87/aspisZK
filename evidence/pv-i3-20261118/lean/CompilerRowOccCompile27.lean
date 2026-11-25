import CompilerRowOccBank27
import CompilerRowScheduleNode25
import CompilerRowFrameFree24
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

theorem out_rec_facts27 w p output (h : out_rec w p = ok output) :
    (p.transfer = true → ∃ ch, change_dr w p = ok ch ∧ output.occupied = 1#u32 ∧ output.commitment = ch ∧
      inv_r ch[7]! = ok output.inverse) ∧
    (p.transfer = false → output.occupied = 0#u32 ∧ output.inverse = 0#u32 ∧
      ∀ k, k < 8 → output.commitment[k]! = 0#u32) := by
  unfold out_rec at h
  cases hp : p.transfer
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    refine ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl, ?_⟩⟩
    intro k hk
    show ZERO8[k]! = 0#u32
    unfold ZERO8
    exact repeat_read25 0#u32 k (by simpa using hk)
  · simp only [hp, ↓reduceIte] at h
    obtain ⟨ch, hch, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨i1, hi1, h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h
    have ei := index_read _ _ _ hi
    refine ⟨fun _ => ⟨ch, hch, rfl, rfl, ?_⟩, fun h => by simp at h⟩
    show inv_r ch[7]! = ok i1
    rw [← show i = ch[7]! from by rw [ei]; rfl]
    exact hi1

theorem records_occ27 input out rec chg snapshot asset wp
    (h : records input out rec chg snapshot asset = ok wp) :
    wp.1.pair_occupied = input.pair.pair_leaf.second_occupied ∧
      wp.1.pair_inverse = input.pair.pair_leaf.second_occupancy_inverse := by
  unfold records at h
  obtain ⟨other,ho,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨bits,sibs⟩,hloop,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨empty,he,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sk,hsk,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨salt,hsalt,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨pairFirst,hfirst,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨pairSecond,hsecond,h⟩ := I1.bind_returns _ _ _ h
  repeat' first
    | (solve | cases Result.ok_injective h; exact ⟨rfl, rfl⟩)
    | (simp only [lift,bind_ok,Aeneas.Std.uncurry] at h)
    | (obtain ⟨v,hv,h⟩ := I1.bind_returns _ _ _ h)
    | split at h

theorem copy_records_occ27 input out rec chg snapshot asset records'
    (h : CopyRecords.new input out rec chg snapshot asset = ok records') :
    records'.w.pair_occupied = input.pair.pair_leaf.second_occupied ∧
      records'.w.pair_inverse = input.pair.pair_leaf.second_occupancy_inverse := by
  unfold CopyRecords.new at h
  obtain ⟨⟨w, p⟩, hp, h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact records_occ27 _ _ _ _ _ _ _ hp

theorem mapq27 {T E F O : Type} (fo : core.ops.function.FnOnce O E F) (f : O) (r : core.result.Result T E) (v : T)
    (h : core.result.Result.map_err fo r f = ok (core.result.Result.Ok v)) : r = core.result.Result.Ok v := by
  cases r with
  | Ok w =>
    simp only [core.result.Result.map_err_ok] at h
    cases Result.ok_injective h
    rfl
  | Err e =>
    simp only [core.result.Result.map_err_err] at h
    obtain ⟨m, hm, h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h

/-- The pair-leaf validation a successful compile performs on the input leaf. -/
theorem compile_leaf27 input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    pair_tree_profile.PoolV1PairLeafWitnessV1.validate input.pair.pair_leaf = ok (core.result.Result.Ok ()) := by
  unfold compile_forest_from_copies at h
  obtain ⟨records,hr,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨selected,hs,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨leaf,hl,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨bad,hbad,h⟩ := I1.bind_returns _ _ _ h
  cases bad
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨a2,ha2,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r,hrd,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r1,hr1,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf,hcf,h⟩ := I1.bind_returns _ _ _ h
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      cases Result.ok_injective hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
    | Ok v =>
      have rv := mapq27 _ _ r v hr1
      subst rv
      unfold pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest at hrd
      obtain ⟨rv,hrv,hrd⟩ := I1.bind_returns _ _ _ hrd
      obtain ⟨cf2,hcf2,hrd⟩ := I1.bind_returns _ _ _ hrd
      cases rv with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
        cases Result.ok_injective hcf2
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hrd
      | Ok u =>
        cases u
        exact hrv
  · simp at h

end I2
