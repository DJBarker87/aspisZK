import I3RowMaskGather
import I3SelectedMaskReadback
import I3DefaultReadCoherence
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- The native per-row mask value is the selected-mask polynomial read through any coordinate
families that evaluate to the row's column entries and Boolean coordinates. -/
theorem row_mask_value_polynomial (platform : I1.PlatformWord64) (columns : QColumns)
    (hcols : ColumnShape columns) (row : Usize) (hrow : row.val < 1024)
    (out : aspis_core.field.QM31) (h : host_semantic.row_mask_value columns row=ok out)
    (pc pm pp : Nat → Polynomial QM31Exact) (pg : Polynomial QM31Exact) (x : QM31Exact)
    (ec : ∀ i : Nat, i < 16 → (pc i).eval x=absQM31 (columns[i]!).val[row.val]!)
    (em : ∀ i : Nat, i < 10 → (pm i).eval x=absQM31 (columns[16+i]!).val[row.val]!)
    (ep : ∀ i : Nat, i < 10 → (pp i).eval x=rowBit row.val i)
    (eg : pg.eval x=absQM31 (columns[27]!).val[row.val]!) :
    CanonQM31 out ∧ absQM31 out=(selectedMaskPolynomial pc pm pg pp).eval x := by
  unfold host_semantic.row_mask_value at h
  obtain ⟨point1,hp,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨c11,h1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨mask1,h2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v,hv,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q,hq,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cpoint,epoint⟩ := row_mask_point_loop platform row point1 hp
  obtain ⟨cc1,ec1⟩ := row_c1_loop platform columns hcols row hrow c11 h1
  obtain ⟨cm,em1⟩ := row_mask_only_loop platform columns hcols row hrow mask1 h2
  have shape : v.length=1024 ∧ ∀ y ∈ v.val, CanonQM31 y :=
    I1.array_index_preserves _ columns hcols 27#usize v hv
  obtain ⟨hb,eqv⟩ := I2.vec_index_read v row q hq
  have cq : CanonQM31 q := by
    rw [eqv]; exact list_get_preserves CanonQM31 v.val shape.2 row.val hb
  have ev : v=columns[27]! := I2.index_read columns 27#usize v hv
  obtain ⟨co,eo⟩ := selected_mask_polynomial platform c11 mask1 q point1 cc1 cm cq cpoint pc pm pp pg x
    (fun i hi => (ec i hi).trans (congrArg absQM31 ((qm31_get_coherent c11 i).symm.trans (ec1 i hi)).symm))
    (fun i hi => (em i hi).trans (congrArg absQM31 ((qm31_get_coherent mask1 i).symm.trans (em1 i hi)).symm))
    (fun i hi => ((ep i hi).trans (epoint i hi).symm).trans (congrArg absQM31 (qm31_get_coherent point1 i)))
    (by rw [eqv,ev]; exact eg) out h
  exact ⟨co,eo⟩

#print axioms row_mask_value_polynomial
end I3
