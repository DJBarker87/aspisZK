import CompilerRowPadActive26j
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

/-- `add_qm31_rows` on canonical operands: row by row field addition, canonical results. -/
theorem add_rows_sum31 (platform : I1.PlatformWord64) (target mask out : Slice aspis_core.field.QM31)
    (h : add_qm31_rows target mask = ok out) :
    ∀ r, r < 1024 → CanonQM31 target.val[r]! → CanonQM31 mask.val[r]! →
      CanonQM31 out.val[r]! ∧ absQM31 out.val[r]! = absQM31 target.val[r]! + absQM31 mask.val[r]! := by
  unfold add_qm31_rows add_qm31_rows_loop at h
  obtain ⟨zr,hzr,vzr⟩ := trace_rows26 platform
  have key := I1.loop_return_invariant
    (fun p => add_qm31_rows_loop.body mask p.1 p.2)
    (fun p => p.2.val ≤ 1024 ∧
      (∀ j, j < p.2.val → CanonQM31 target.val[j]! → CanonQM31 mask.val[j]! →
        CanonQM31 p.1.val[j]! ∧ absQM31 p.1.val[j]! = absQM31 target.val[j]! + absQM31 mask.val[j]!) ∧
      (∀ j, p.2.val ≤ j → p.1.val[j]! = target.val[j]!))
    (fun out => ∀ r, r < 1024 → CanonQM31 target.val[r]! → CanonQM31 mask.val[r]! →
      CanonQM31 out.val[r]! ∧ absQM31 out.val[r]! = absQM31 target.val[r]! + absQM31 mask.val[r]!)
    (by
      rintro ⟨s,row⟩ ⟨hle,hinv1,hinv2⟩ r hr
      dsimp only at hle hinv1 hinv2 hr
      unfold add_qm31_rows_loop.body at hr
      obtain ⟨i,hi,hr⟩ := I1.bind_returns _ _ _ hr
      have hiz := Result.ok_injective (hi.symm.trans hzr)
      subst hiz
      by_cases hrow : row < i
      · simp only [hrow,ite_true] at hr
        have hr1 : row.val < 1024 := by
          have := hrow; simp [UScalar.lt_equiv,vzr] at this; exact this
        obtain ⟨q,hq,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨q1,hq1,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨q2,hq2,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨s',hs',hr⟩ := I1.bind_returns _ _ _ hr
        simp only [lift,bind_ok] at hr
        have e := Result.ok_injective hr
        subst e
        have hw := I2.wrap_add_small platform row 1#usize (by simp; omega)
        have eq := slice_index_read26 s row q hq
        have eq1 := slice_index_read26 mask row q1 hq1
        obtain ⟨hlen,hset⟩ := slice_update_read26 s row q2 s' hs'
        have hq' : q = target.val[row.val]! := by rw [eq]; exact hinv2 row.val le_rfl
        refine ⟨by rw [hw]; simp; omega,?_,?_⟩
        · intro j hj hc hm
          rw [hw] at hj
          have h1 : (1#usize).val = 1 := by simp
          rw [h1] at hj
          by_cases hjr : j < row.val
          · rw [hset]
            have := hinv1 j hjr hc hm
            rw [List.getElem!_eq_getElem?_getD,List.getElem!_eq_getElem?_getD,List.getElem?_set_ne (by omega)]
            rw [List.getElem!_eq_getElem?_getD,List.getElem!_eq_getElem?_getD] at this
            exact this
          · have : j = row.val := by omega
            subst this
            have hc' : CanonQM31 q := by rw [hq']; exact hc
            have hm' : CanonQM31 q1 := by rw [eq1]; exact hm
            obtain ⟨z,hz1,cz,ez⟩ := qm31_add_refines q q1 hc' hm'
            have : q2 = z := Result.ok_injective (hq2.symm.trans hz1)
            subst this
            rw [hset,List.getElem!_eq_getElem?_getD,List.getElem?_set_self hlen]
            simp only [Option.getD_some]
            rw [ez,hq',eq1]
            exact ⟨cz,rfl⟩
        · intro j hj
          rw [hw] at hj
          have h1 : (1#usize).val = 1 := by simp
          rw [h1] at hj
          rw [hset,List.getElem!_eq_getElem?_getD,List.getElem!_eq_getElem?_getD,List.getElem?_set_ne (by omega)]
          have := hinv2 j (by omega)
          rw [List.getElem!_eq_getElem?_getD,List.getElem!_eq_getElem?_getD] at this
          exact this
      · simp only [hrow,ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        intro r hr1 hc hm
        have : 1024 ≤ row.val := by
          have := hrow; simp [UScalar.lt_equiv,vzr] at this; exact this
        exact hinv1 r (by omega) hc hm)
    (target,0#usize) ⟨by simp,by intro j hj; simp at hj,by intro j _; rfl⟩ out h
  exact key

/-- The inactive-row sum of canonical entries: canonical, and the field sum over the rows whose `active` flag is false. -/
theorem inactive_sum_spec31 (platform : I1.PlatformWord64) (table : Slice aspis_core.field.QM31)
    (active : Array Bool 1024#usize) (q : aspis_core.field.QM31)
    (h : inactive_qm31_rows_sum table active = ok q)
    (hc : ∀ r, r < 1024 → CanonQM31 table.val[r]!) :
    CanonQM31 q ∧ absQM31 q = ∑ r ∈ Finset.range 1024, (if active.val[r]! = true then 0 else absQM31 table.val[r]!) := by
  unfold inactive_qm31_rows_sum inactive_qm31_rows_sum_loop at h
  obtain ⟨zr,hzr,vzr⟩ := trace_rows26 platform
  have key := I1.loop_return_invariant
    (fun p => inactive_qm31_rows_sum_loop.body table active p.1 p.2)
    (fun p => p.2.val ≤ 1024 ∧ CanonQM31 p.1 ∧
      absQM31 p.1 = ∑ r ∈ Finset.range p.2.val, (if active.val[r]! = true then 0 else absQM31 table.val[r]!))
    (fun out => CanonQM31 out ∧
      absQM31 out = ∑ r ∈ Finset.range 1024, (if active.val[r]! = true then 0 else absQM31 table.val[r]!))
    (by
      rintro ⟨s,row⟩ ⟨hle,hcs,hsum⟩ r hr
      dsimp only at hle hcs hsum hr
      unfold inactive_qm31_rows_sum_loop.body at hr
      obtain ⟨i,hi,hr⟩ := I1.bind_returns _ _ _ hr
      have hiz := Result.ok_injective (hi.symm.trans hzr)
      subst hiz
      by_cases hrow : row < i
      · simp only [hrow,ite_true] at hr
        have hr1 : row.val < 1024 := by
          have := hrow; simp [UScalar.lt_equiv,vzr] at this; exact this
        obtain ⟨b,hb,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨q,hq,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨s1,hs1,hr⟩ := I1.bind_returns _ _ _ hr
        simp only [lift,bind_ok] at hr
        have e := Result.ok_injective hr
        subst e
        have hw := I2.wrap_add_small platform row 1#usize (by simp; omega)
        have eb := I2.index_read active row b hb
        have eq := slice_index_read26 table row q hq
        have hqc : CanonQM31 q := by rw [eq]; exact hc row.val hr1
        refine ⟨by rw [hw]; simp; omega,?_⟩
        rw [hw]
        have h1 : (1#usize).val = 1 := by simp
        rw [h1]
        unfold inactive_qm31_rows_sum_step at hs1
        cases hbb : b
        · rw [hbb] at hs1
          simp only [Bool.false_eq_true,ite_false] at hs1
          obtain ⟨z,hz1,cz,ez⟩ := qm31_add_refines s q hcs hqc
          have : s1 = z := Result.ok_injective (hs1.symm.trans hz1)
          subst this
          refine ⟨cz,?_⟩
          rw [ez,hsum,Finset.sum_range_succ,← eq]
          have : ¬ active.val[row.val]! = true := by
            have e2 : b = active.val[row.val]! := by rw [eb,Array.getElem!_Nat_eq]
            rw [← e2,hbb]; simp
          simp [this]
        · rw [hbb] at hs1
          simp only [ite_true] at hs1
          have : s1 = s := (Result.ok_injective hs1).symm
          subst this
          refine ⟨hcs,?_⟩
          rw [hsum,Finset.sum_range_succ]
          have : active.val[row.val]! = true := by
            have e2 : b = active.val[row.val]! := by rw [eb,Array.getElem!_Nat_eq]
            rw [← e2,hbb]
          simp [this]
      · simp only [hrow,ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        have : 1024 ≤ row.val := by
          have := hrow; simp [UScalar.lt_equiv,vzr] at this; exact this
        have hh : row.val = 1024 := by omega
        rw [hh] at hsum
        exact ⟨hcs,hsum⟩)
    (aspis_core.field.QM31.ZERO,0#usize)
    ⟨by simp,qm31_zero_canon,by simp [absQM31_zero]⟩ q h
  exact key

#print axioms add_rows_sum31
#print axioms inactive_sum_spec31
end I3
