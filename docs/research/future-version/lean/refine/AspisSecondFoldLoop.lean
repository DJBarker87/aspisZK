import AspisSecondFoldStep

set_option maxHeartbeats 800000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing
open aspis_r1_cost_probe.verifier.candidate.one_tx
open scoped BigOperators

/-- Execution invariant for second_fold, after its record/coefficient readers
have been justified. The four accumulated values are sums over actual native
reads; no model channel identity is assumed. -/
theorem final_second_loop (openings : Slice U8) (queries : Array U32 22#usize)
    (c : Coefficients) (g : aspis_r1_cost_probe.verifier.QueryGeometry)
    (term : Nat → Fin 4 → AspisWideTower.WideExact)
    (reads : ∀ i : Usize, i.val < 22 →
      ∃ (record : Slice U8) (v : SecondValues) (a : Array aspis_core.field.M31 5#usize)
        (l : SecondLine) (power : aspis_core.field.QM31),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
        {start := Usize.wrapping_mul i 832#usize,
         «end» := Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 832#usize} = .ok record ∧
      core.array.from_fn 4#usize second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact record = .ok v ∧
      aspis_r1_cost_probe.verifier.QueryGeometry.for_query g i = .ok a ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice SecondLine) c.line i = .ok l ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) c.rho i = .ok power ∧
      (∀ k : Fin 4, CanonE (v.val[k.val]'(by simp))) ∧
      (∀ k : Fin 6, CanonQM31 (l.val[k.val]'(by simp))) ∧ CanonQM31 power ∧
      ∀ k : Fin 4, finalSecondRaw (absM31 (a.val[2]'(by simp))) (absM31 (a.val[3]'(by simp)))
        (fun k => absE (v.val[k.val]'(by simp))) k *
        algebraMap QM31Exact AspisWideTower.WideExact
          (absQM31 (l.val[if k.val < 2 then 0 else 3]'(by split <;> simp))) = term i.val k)
    (it : core.ops.range.Range Usize) (second : SecondDots) (right : EbyKDot)
    (he : it.end = 22#usize) (hi : it.start.val ≤ 22)
    (bd : ∀ k : Fin 4, finalEDotBound (second.val[k.val]'(by simp)))
    (br : finalEDotBound right)
    (counts : ∀ k : Fin 4, (second.val[k.val]'(by simp)).count.val = it.start.val)
    (countr : right.count.val = it.start.val) :
    ∃ second' right', second_fold_loop it openings queries c g second right =
        .ok (.Ok (),second',right') ∧
      (∀ k : Fin 4, finalEDotBound (second'.val[k.val]'(by simp)) ∧
        (second'.val[k.val]'(by simp)).count.val = 22 ∧
        finalAbsEDot (second'.val[k.val]'(by simp)) = finalAbsEDot (second.val[k.val]'(by simp)) +
          ∑ j ∈ Finset.Ico it.start.val 22, term j k) ∧
      finalEDotBound right' ∧ right'.count.val = 22 := by
  generalize hn : 22-it.start.val = n
  induction n generalizing it second right with
  | zero =>
    have hs : it.start.val = 22 := by omega
    have hx := Final.range_next_none it (by simp [he]; omega)
    refine ⟨second,right,?_,?_,br,by omega⟩
    · unfold second_fold_loop
      rw [loop]
      simp [second_fold_loop.body,hx]
    · intro k
      exact ⟨bd k,by rw [counts k,hs],by simp [hs]⟩
  | succ n ih =>
    have hj : it.start.val < 22 := by omega
    obtain ⟨record,v,a,l,power,hr,hv,ha,hl,hp,cv,cl,cp,et⟩ := reads it.start hj
    obtain ⟨it',second1,right1,hh,hs,he',bs,br1,cr1⟩ := final_second_step openings queries c g
      it second right (by simp [he]; omega) (by simp [he]) record v a l power hr hv ha hl hp cv cl cp
      bd br (fun k => by rw [counts k]; omega) (by omega)
    obtain ⟨second',right',hf,bf,br',cr'⟩ := ih it' second1 right1 (he'.trans he) (by omega)
      (fun k => (bs k).1) br1 (fun k => by rw [(bs k).2.1,counts k,hs]) (by omega) (by omega)
    refine ⟨second',right',?_,?_,br',cr'⟩
    · unfold second_fold_loop at hf ⊢
      rw [loop]
      simpa only [hh,bind_ok] using hf
    · intro k
      refine ⟨(bf k).1,(bf k).2.1,?_⟩
      have ev := (bf k).2.2
      rw [(bs k).2.2,et k,hs] at ev
      rw [Finset.sum_eq_sum_Ico_succ_bot hj]
      simpa only [add_assoc] using ev

#print axioms final_second_loop
end AspisRefine
