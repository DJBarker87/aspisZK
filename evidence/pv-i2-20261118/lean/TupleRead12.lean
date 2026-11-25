import TranslateIdentity12
import TuplePadding6
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
theorem bounded_range_some12 (iter : core.ops.range.Range Usize) iter1 k
    (count : Usize) (hc : count.val ≤ 16) (he : iter.end.val = count.val) (hs : iter.start.val ≤ count.val)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some k,iter1)) :
    k = iter.start ∧ iter1.start.val = iter.start.val+1 ∧ iter1.end = iter.end ∧ iter.start.val < count.val := by
  have hmax : iter.start.val < UScalar.max .Usize := by
    simp only [UScalar.max,UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt,hmax,he] at h
  split at h
  · rename_i hl
    cases Result.ok_injective h
    exact ⟨rfl,by simp,rfl,hl⟩
  · simp at h

theorem bounded_range_none12 (iter : core.ops.range.Range Usize) iter1
    (count : Usize) (hc : count.val ≤ 16) (he : iter.end.val = count.val) (hs : iter.start.val ≤ count.val)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none,iter1)) :
    iter.start.val = count.val := by
  have hmax : iter.start.val < UScalar.max .Usize := by
    simp only [UScalar.max,UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt,hmax,he] at h
  split at h <;> simp_all
  all_goals omega


theorem tuple_cells_read12 (platform : I1.PlatformWord64) row start count tuple
    (hc : count.val ≤ 16)
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start count false = ok tuple) :
    ∀ lane : Usize, lane.val < 16 → tuple.limbs[lane.val]! =
      if lane.val < count.val then pathTupleLimb row start false (registryBankKind row.val) lane else .Zero := by
  obtain ⟨out,hloop,htuple⟩ := tuple_cells_bank row start count false tuple h
  subst tuple
  apply I1.loop_return_invariant
    (fun p => aspis_statement.pool_v1.pair_forest_trace.tuple_cells_loop.body row start count false
      (registryBankKind row.val) p.1 p.2)
    (fun p => p.1.end.val = count.val ∧ p.1.start.val ≤ count.val ∧ ∀ lane : Usize, lane.val < 16 →
      p.2[lane.val]! = if lane.val < p.1.start.val then
        pathTupleLimb row start false (registryBankKind row.val) lane else .Zero)
    (fun a => ∀ lane : Usize, lane.val < 16 → a[lane.val]! = if lane.val < count.val then
      pathTupleLimb row start false (registryBankKind row.val) lane else .Zero)
    ?_ ({start := 0#usize,«end» := count},Array.repeat 16#usize .Zero)
    ⟨rfl,by simp,by
      intro lane hl
      dsimp only
      rw [Array.getElem!_Nat_eq,Array.repeat_val]
      simp only [show (16#usize).val = 16 from rfl,show (0#usize).val = 0 from rfl, Nat.not_lt_zero,↓reduceIte,List.getElem!_replicate,hl]⟩ out hloop
  rintro ⟨iter,limbs⟩ ⟨he,hs,hinv⟩ res hh
  dsimp only at he hs hinv
  unfold aspis_statement.pool_v1.pair_forest_trace.tuple_cells_loop.body at hh
  obtain ⟨⟨o,iter1⟩,hn,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    cases Result.ok_injective hh
    have ee := bounded_range_none12 iter iter1 count hc he hs hn
    simpa only [ee] using hinv
  | some i =>
    simp only [lift,bind_ok,Bool.false_eq_true,↓reduceIte,Aeneas.Std.uncurry] at hh
    obtain ⟨out',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    obtain ⟨ei,en,ee,elt⟩ := bounded_range_some12 iter iter1 i count hc he hs hn
    have ib : i.val < 16 := by have vi := congrArg UScalar.val ei; omega
    change iter1.end.val = count.val ∧ iter1.start.val ≤ count.val ∧ _
    refine ⟨by simpa only [ee] using he,by omega,?_⟩
    intro lane hl
    by_cases hil : i = lane
    · subst lane
      have vi := congrArg UScalar.val ei
      rw [if_pos (by omega : i.val < iter1.start.val)]
      simpa only [pathTupleLimb,Bool.false_eq_true,false_and,↓reduceIte] using
        update_read_written limbs out' i _ (by simpa [Array.length] using ib) hu
    · have hne : i.val ≠ lane.val := by intro eq; exact hil (UScalar.eq_of_val_eq eq)
      rw [update_read_frame limbs out' i _ lane.val hne hu,hinv lane hl]
      have vi := congrArg UScalar.val ei
      change i.val = iter.start.val at vi
      have same : (lane.val < iter.start.val) ↔ (lane.val < iter1.start.val) := by omega
      simp only [same]

#print axioms tuple_cells_read12
end I2
