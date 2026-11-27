import CompilerRowPadActive26b
import CompilerRowCopyHelper22
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem slice_update_read26 {α : Type} (s : Slice α) (i : Usize) (x : α) (s' : Slice α)
    (h : Slice.update s i x = ok s') : i.val < s.val.length ∧ s'.val = s.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · simp at h
  · rename_i y he
    have hi : i.val < s.val.length := by
      by_contra hn
      have : s.val[i.val]? = none := List.getElem?_eq_none (by omega)
      simp_all [Slice.getElem?_Usize_eq]
    refine ⟨hi,?_⟩
    have := Result.ok_injective h
    rw [← this]
    simp [Slice.from_val]

theorem add_rows_zero26 (platform : I1.PlatformWord64) (target mask out : Slice aspis_core.field.QM31)
    (h : add_qm31_rows target mask = ok out) :
    ∀ r, r < 1024 → mask.val[r]! = aspis_core.field.QM31.ZERO → CanonQM31 target.val[r]! →
      absQM31 out.val[r]! = absQM31 target.val[r]! := by
  unfold add_qm31_rows add_qm31_rows_loop at h
  obtain ⟨zr,hzr,vzr⟩ := trace_rows26 platform
  have key := I1.loop_return_invariant
    (fun p => add_qm31_rows_loop.body mask p.1 p.2)
    (fun p => p.2.val ≤ 1024 ∧
      (∀ j, j < p.2.val → mask.val[j]! = aspis_core.field.QM31.ZERO → CanonQM31 target.val[j]! →
        absQM31 p.1.val[j]! = absQM31 target.val[j]!) ∧
      (∀ j, p.2.val ≤ j → p.1.val[j]! = target.val[j]!))
    (fun out => ∀ r, r < 1024 → mask.val[r]! = aspis_core.field.QM31.ZERO → CanonQM31 target.val[r]! →
      absQM31 out.val[r]! = absQM31 target.val[r]!)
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
        · intro j hj hz hc
          rw [hw] at hj
          have h1 : (1#usize).val = 1 := by simp
          rw [h1] at hj
          by_cases hjr : j < row.val
          · rw [hset]
            have := hinv1 j hjr hz hc
            rw [← this]
            rw [List.getElem!_eq_getElem?_getD,List.getElem!_eq_getElem?_getD,List.getElem?_set_ne (by omega)]
          · have : j = row.val := by omega
            subst this
            rw [hset,List.getElem!_eq_getElem?_getD,List.getElem?_set_self hlen]
            simp only [Option.getD_some]
            rw [← hq'] at hc
            have hq1z : q1 = aspis_core.field.QM31.ZERO := by rw [eq1]; exact hz
            subst hq1z
            obtain ⟨z,hz1,cz,ez⟩ := qm31_add_refines q aspis_core.field.QM31.ZERO hc qm31_zero_canon
            have : q2 = z := Result.ok_injective (hq2.symm.trans hz1)
            subst this
            rw [ez,hq']
            simp [absQM31_zero]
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
        intro r hr1 hz hc
        have : 1024 ≤ row.val := by
          have := hrow; simp [UScalar.lt_equiv,vzr] at this; exact this
        exact hinv1 r (by omega) hz hc)
    (target,0#usize) ⟨by simp,by intro j hj; simp at hj,by intro j _; rfl⟩ out h
  exact key

#print axioms slice_update_read26
#print axioms add_rows_zero26
end I3
