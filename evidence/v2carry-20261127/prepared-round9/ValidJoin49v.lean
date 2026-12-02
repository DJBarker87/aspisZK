import ValidJoin49u
import CompilerRowPartialAgree23S7
noncomputable section
namespace I3
open Classical Aeneas Aeneas.Std ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] encodeColumns42

theorem encoded_add_cell49 (T M : Columns QM31Exact 10) (i r : Nat)
    (hi : i < 29) (hr : r < 1024) :
    colCell23 (encodeColumns42 (T+M)) i r =
      colCell23 (encodeColumns42 T) i r + M ⟨i,hi⟩ (rowBits42 ⟨r,hr⟩) := by
  have h (V : Columns QM31Exact 10) := encodeColumns42_cells V ⟨i,hi⟩ (rowBits42 ⟨r,hr⟩)
  simp only [rowIndex_bits42] at h
  rw [h, h]
  rfl

/-- Both agreement predicates survive every model b-mask. Local agreement
antecedents are explicitly ADDED; the compile-bound facts supply them. -/
theorem masked_trace_agreements49 {E Ch : Type} [Field E]
    (pivot : Fin 10 → Bool) (pub : Public QM31Exact E Ch 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (T : Columns QM31Exact 10) (compiled : I1.Compilation)
    (added_agree_value49 : ColumnsAgree23 (encodeColumns42 T) compiled)
    (added_agree_copy49 : ColumnsAgreeCopy27 (encodeColumns42 T) compiled)
    (b : PTOP.LinkModelPivot.BIndependent pivot pub base (PTOP.TraceModelP.elig pivot pub)) :
    let M := PTOP.ConcreteSources2Pivot.bSource2 pivot pub base (PTOP.TraceModelP.elig pivot pub)
      (PTOP.TraceModelP.depR pivot pub) b
    ColumnsAgree23 (encodeColumns42 (T+M)) compiled ∧
      ColumnsAgreeCopy27 (encodeColumns42 (T+M)) compiled := by
  let M := PTOP.ConcreteSources2Pivot.bSource2 pivot pub base (PTOP.TraceModelP.elig pivot pub)
      (PTOP.TraceModelP.depR pivot pub) b
  have cell (i r : Nat) (bounds : i < 16 ∧ r < 1023)
      (unused : ¬ PTOP.TraceLinkP.eligible r i) :
      colCell23 (encodeColumns42 (T+M)) i r = colCell23 (encodeColumns42 T) i r := by
    rw [encoded_add_cell49 _ _ i r (by omega) (by omega)]
    have hz := mask_trace_unused49 pivot pub base shape b ⟨i,bounds.1⟩ ⟨r,by omega⟩
      bounds.2 unused
    have lane : (uLane (⟨i,by omega⟩ : Fin 17) : Fin 29) = ⟨i,by omega⟩ := by
      simp only [uLane, dif_pos bounds.1]
    rw [lane] at hz
    rw [show M ⟨i,by omega⟩ (rowBits42 ⟨r,by omega⟩) = 0 from hz, add_zero]
  constructor
  · intro i r hu
    have bounds : i < 16 ∧ r < 1023 := by unfold UsedValueCell23 at hu; omega
    have unused : ¬ PTOP.TraceLinkP.eligible r i := by
      unfold UsedValueCell23 at hu
      unfold PTOP.TraceLinkP.eligible
      split_ifs <;> omega
    rw [cell i r bounds unused]
    exact added_agree_value49 i r hu
  · intro i r hu
    have bounds : i < 16 ∧ r < 1023 := by unfold I2.CopyUsed27 at hu; omega
    rw [cell i r bounds (copy_used_not_eligible49 i r hu)]
    exact added_agree_copy49 i r hu


/-- The partial cells are not mask-eligible in the model (`TraceLinkP.eligible` excludes them), so the
model b-mask leaves them alone: partial-cell agreement survives every b-mask. -/
theorem masked_trace_partial49 {E Ch : Type} [Field E]
    (pivot : Fin 10 → Bool) (pub : Public QM31Exact E Ch 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (T : Columns QM31Exact 10) (compiled : I1.Compilation)
    (added_agree_partial49 : ColumnsAgreePartial23 (encodeColumns42 T) compiled)
    (b : PTOP.LinkModelPivot.BIndependent pivot pub base (PTOP.TraceModelP.elig pivot pub)) :
    let M := PTOP.ConcreteSources2Pivot.bSource2 pivot pub base (PTOP.TraceModelP.elig pivot pub)
      (PTOP.TraceModelP.depR pivot pub) b
    ColumnsAgreePartial23 (encodeColumns42 (T+M)) compiled := by
  intro M k hk
  have bounds : (I2.PartialWriterValueS7Core.cellOf k).2 < 16 ∧ (I2.PartialWriterValueS7Core.cellOf k).1 < 1023 := by
    unfold I2.PartialWriterValueS7Core.cellOf; split_ifs <;> omega
  have unused : ¬ PTOP.TraceLinkP.eligible (I2.PartialWriterValueS7Core.cellOf k).1
      (I2.PartialWriterValueS7Core.cellOf k).2 := by
    intro h
    obtain ⟨_, _, h3, _⟩ := h
    apply h3
    unfold I2.PartialWriterValueS7Core.cellOf
    split_ifs <;> omega
  rw [encoded_add_cell49 _ _ _ _ (by omega) (by omega)]
  have hz := mask_trace_unused49 pivot pub base shape b ⟨(I2.PartialWriterValueS7Core.cellOf k).2, bounds.1⟩
    ⟨(I2.PartialWriterValueS7Core.cellOf k).1, by omega⟩ bounds.2 unused
  have lane : (uLane (⟨(I2.PartialWriterValueS7Core.cellOf k).2, by omega⟩ : Fin 17) : Fin 29) =
      ⟨(I2.PartialWriterValueS7Core.cellOf k).2, by omega⟩ := by
    simp only [uLane, dif_pos bounds.1]
  rw [lane] at hz
  rw [show M ⟨(I2.PartialWriterValueS7Core.cellOf k).2, by omega⟩
    (rowBits42 ⟨(I2.PartialWriterValueS7Core.cellOf k).1, by omega⟩) = 0 from hz, add_zero]
  exact added_agree_partial49 k hk

#print axioms encoded_add_cell49
#print axioms masked_trace_agreements49
end I3
