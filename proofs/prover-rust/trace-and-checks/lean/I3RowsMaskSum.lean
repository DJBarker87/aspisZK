import I3RowMaskValue
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

open Classical in
/-- The value returned by the native per-row mask call, or zero when it does not return. -/
def rowVal (columns : QColumns) (r : Usize) : aspis_core.field.QM31 :=
  if h : ∃ q, host_semantic.row_mask_value columns r=ok q then Classical.choose h
  else aspis_core.field.QM31.ZERO

theorem rowVal_eq (columns : QColumns) (r : Usize) (q : aspis_core.field.QM31)
    (h : host_semantic.row_mask_value columns r=ok q) : rowVal columns r=q := by
  have hx : ∃ q, host_semantic.row_mask_value columns r=ok q := ⟨q,h⟩
  unfold rowVal
  rw [dif_pos hx]
  exact Result.ok_injective ((Classical.choose_spec hx).symm.trans h)

theorem row_mask_value_canon (platform : I1.PlatformWord64) (columns : QColumns)
    (hcols : ColumnShape columns) (row : Usize) (hrow : row.val < 1024)
    (out : aspis_core.field.QM31) (h : host_semantic.row_mask_value columns row=ok out) :
    CanonQM31 out :=
  (row_mask_value_polynomial platform columns hcols row hrow out h
    (fun i => C (absQM31 (columns[i]!).val[row.val]!)) (fun i => C (absQM31 (columns[16+i]!).val[row.val]!))
    (fun i => C (rowBit row.val i)) (C (absQM31 (columns[27]!).val[row.val]!)) 0
    (fun i _ => Polynomial.eval_C) (fun i _ => Polynomial.eval_C) (fun i _ => Polynomial.eval_C)
    Polynomial.eval_C).1

theorem rows_mask_sum_total (platform : I1.PlatformWord64) (columns : QColumns)
    (hcols : ColumnShape columns) (total : aspis_core.field.QM31)
    (h : host_semantic.rows_mask_sum columns=ok total) :
    CanonQM31 total ∧
    absQM31 total=∑ r ∈ Finset.range 1024, absQM31 (rowVal columns (I2.usizen9 r)) ∧
    ∀ r, r < 1024 → ∃ q, host_semantic.row_mask_value columns (I2.usizen9 r)=ok q := by
  unfold host_semantic.rows_mask_sum host_semantic.rows_mask_sum_loop at h
  apply I1.loop_return_invariant
    (fun s => host_semantic.rows_mask_sum_loop.body columns s.1 s.2)
    (fun s => s.2.val ≤ 1024 ∧ CanonQM31 s.1 ∧
      absQM31 s.1=∑ r ∈ Finset.range s.2.val, absQM31 (rowVal columns (I2.usizen9 r)) ∧
      ∀ r, r < s.2.val → ∃ q, host_semantic.row_mask_value columns (I2.usizen9 r)=ok q)
    (fun t => CanonQM31 t ∧
      absQM31 t=∑ r ∈ Finset.range 1024, absQM31 (rowVal columns (I2.usizen9 r)) ∧
      ∀ r, r < 1024 → ∃ q, host_semantic.row_mask_value columns (I2.usizen9 r)=ok q)
    ?_ (aspis_core.field.QM31.ZERO,0#usize)
    ⟨by change 0 ≤ 1024; omega,qm31_zero_canon,by
        rw [absQM31_zero]; change (0:QM31Exact)=∑ r ∈ Finset.range 0, _; simp,
      by intro r hr; change r < 0 at hr; omega⟩
    total h
  rintro ⟨acc,row⟩ ⟨hr,cacc,eacc,hok⟩ flow hh
  dsimp only at hr cacc eacc hok
  unfold host_semantic.rows_mask_sum_loop.body at hh
  by_cases hlt : row < 1024#usize
  · have hrv : row.val < 1024 := hlt
    simp only [hlt,ite_true,lift,bind_ok] at hh
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨acc1,hadd,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have cq := row_mask_value_canon platform columns hcols row hrv q hq
    obtain ⟨z,hz,cz,ez⟩ := qm31_add_refines acc q cacc cq
    have hz' : acc1=z := Result.ok_injective (hadd.symm.trans hz)
    subst hz'
    have hnext : (Usize.wrapping_add row 1#usize).val=row.val+1 := by
      simpa only [show (1#usize).val=1 from rfl] using
        I2.wrap_add_small platform row 1#usize (by simp; omega)
    have hrow : I2.usizen9 row.val=row := UScalar.eq_of_val_eq (I2.usizen9_val _ (by omega))
    have hqv : rowVal columns (I2.usizen9 row.val)=q := by
      rw [hrow]; exact rowVal_eq columns row q hq
    refine ⟨by change (Usize.wrapping_add row 1#usize).val ≤ 1024; rw [hnext]; omega,cz,?_,?_⟩
    · change absQM31 acc1=∑ r ∈ Finset.range (Usize.wrapping_add row 1#usize).val, _
      rw [hnext,Finset.sum_range_succ,←eacc,hqv,ez]
    · intro r hrr
      change r < (Usize.wrapping_add row 1#usize).val at hrr
      rw [hnext] at hrr
      by_cases hre : r=row.val
      · subst hre
        exact ⟨q,by rw [hrow]; exact hq⟩
      · exact hok r (by omega)
  · have hnot : ¬ row.val < 1024 := hlt
    simp only [hlt,ite_false] at hh
    cases Result.ok_injective hh
    have he : row.val=1024 := by omega
    refine ⟨cacc,by simpa only [he] using eacc,fun r hrr => hok r (by omega)⟩

#print axioms row_mask_value_canon
#print axioms rows_mask_sum_total
end I3
