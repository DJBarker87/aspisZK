import ValidJoin49ad
noncomputable section
open scoped BigOperators
namespace I3
open Classical Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
attribute [local irreducible] encodeColumns42 R0P.copyLinks




attribute [local irreducible] PTOP.EarlyRows.mle PTOP.MaskValidity2.view
attribute [local irreducible] evaluatedCopyRow44 copyPolyRow
attribute [local irreducible] PTOP.ConcreteSources2Pivot.bSource2

/-- Both helper sums of any b-padding mask vanish. The off-active sum is
its total sum because its active cells vanish. -/
theorem mask_lane_sums49 {E Ch : Type} [Field E]
    (pivot : Fin 10 → Bool) (pub : Public QM31Exact E Ch 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceReadsP.TerminalShape pivot pub)
    (hpivot : pivot ∉ pub.inactive)
    (b : PTOP.LinkModelPivot.BIndependent pivot pub base (PTOP.TraceModelP.elig pivot pub)) :
    LaneSums31 (encodeColumns42 (PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) b)) := by
  let M := PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) b
  have hbal := (PTOP.TraceReadsP.source_fields pivot pub base shape.toSelectedShape hpivot).1 b 16
  have hsupport := PTOP.ConcreteSources2Pivot.paddingSupport pivot pub base
    (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) b
  have htotal : (∑ r, M 26 r) = 0 := by
    rw [PTOP.MaskValidity2Pivot.sum_supported pivot pub.inactive hpivot (M 26) hsupport]
    exact hbal
  have h26v : (26 : Fin 29).val = 26 := by decide +kernel
  have hcell (r : Fin 1024) : colCell23 (encodeColumns42 M) 26 r.val = M 26 (rowBits42 r) := by
    simpa only [h26v,rowIndex_bits42] using encodeColumns42_cells M 26 (rowBits42 r)
  have hsum : (∑ r ∈ Finset.range 1024, colCell23 (encodeColumns42 M) 26 r) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => colCell23 (encodeColumns42 M) 26 r) 1024]
    simp_rw [hcell]
    rw [row_sum_field42, htotal]
  refine ⟨hsum,?_⟩
  calc
    _ = ∑ r ∈ Finset.range 1024, colCell23 (encodeColumns42 M) 26 r := by
      apply Finset.sum_congr rfl
      intro r hr
      have hlt := Finset.mem_range.mp hr
      by_cases ha : (activeRowMasks[r / 16]!).val.testBit (r % 16) = true
      · rw [if_pos ha,hcell ⟨r,hlt⟩]
        have hactive : R0P.CopyActiveRow (⟨r,hlt⟩ : Fin 1024) := by
          rw [active_masks_model47 ⟨r / 16,by omega⟩] at ha
          exact ha
        exact (mask_helper_active49 pivot pub base shape b ⟨r,hlt⟩ hactive).symm
      · exact if_neg ha
    _ = 0 := hsum

/-- Lane sums are additive under the column encoder. The ADDED local sums
are supplied by model_helper_sums49 and mask_lane_sums49. -/
theorem encoded_lane_sums_add49 (T M : Columns QM31Exact 10)
    (added_T_sums49 : LaneSums31 (encodeColumns42 T))
    (added_M_sums49 : LaneSums31 (encodeColumns42 M)) :
    LaneSums31 (encodeColumns42 (T+M)) := by
  have h26v : (26 : Fin 29).val = 26 := by decide +kernel
  have hcell (r : Nat) (hr : r < 1024) : colCell23 (encodeColumns42 (T+M)) 26 r =
      colCell23 (encodeColumns42 T) 26 r + colCell23 (encodeColumns42 M) 26 r := by
    rw [encoded_add_cell49 T M 26 r (by omega) hr]
    change colCell23 (encodeColumns42 T) 26 r + M 26 (rowBits42 ⟨r,hr⟩) = _
    have hm := encodeColumns42_cells M 26 (rowBits42 ⟨r,hr⟩)
    simpa only [h26v,rowIndex_bits42] using congrArg (fun v => colCell23 (encodeColumns42 T) 26 r + v) hm.symm
  constructor
  · calc
      _ = ∑ r ∈ Finset.range 1024, (colCell23 (encodeColumns42 T) 26 r + colCell23 (encodeColumns42 M) 26 r) :=
        Finset.sum_congr rfl (fun r hr => hcell r (Finset.mem_range.mp hr))
      _ = 0 := by rw [Finset.sum_add_distrib,added_T_sums49.1,added_M_sums49.1,add_zero]
  · calc
      _ = ∑ r ∈ Finset.range 1024,
          ((if (activeRowMasks[r / 16]!).val.testBit (r % 16) = true then 0 else colCell23 (encodeColumns42 T) 26 r) +
           (if (activeRowMasks[r / 16]!).val.testBit (r % 16) = true then 0 else colCell23 (encodeColumns42 M) 26 r)) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hcell r (Finset.mem_range.mp hr)]
        split_ifs <;> simp only [zero_add]
      _ = 0 := by rw [Finset.sum_add_distrib,added_T_sums49.2,added_M_sums49.2,add_zero]

#print axioms mask_lane_sums49
#print axioms encoded_lane_sums_add49
end I3
