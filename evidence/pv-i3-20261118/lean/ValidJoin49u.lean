import ValidJoin49t
import ValidJoin46target
noncomputable section
namespace I3
open Classical Aeneas Aeneas.Std ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] encodeColumns42

/-- Mask trace support at a physical relation-used cell. No added premise. -/
theorem mask_trace_unused49 {E Ch : Type} [Field E]
    (pivot : Fin 10 → Bool) (pub : Public QM31Exact E Ch 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (b : PTOP.LinkModelPivot.BIndependent pivot pub base (PTOP.TraceModelP.elig pivot pub))
    (l : Fin 16) (r : Fin 1024) (hr : r.val < 1023)
    (unused : ¬ PTOP.TraceLinkP.eligible r.val l.val) :
    PTOP.ConcreteSources2Pivot.bSource2 pivot pub base (PTOP.TraceModelP.elig pivot pub)
      (PTOP.TraceModelP.depR pivot pub) b (uLane ⟨l.val, by omega⟩) (rowBits42 r) = 0 := by
  rw [PTOP.ConcreteSources2Pivot.trace_eq]
  have hn : rowBits42 r ≠ PTOP.TraceModelP.depR pivot pub l := by
    rw [PTOP.TraceModelP.depR_eq_last pivot pub shape l]
    intro he
    have hh := congrArg rowIndex39 he
    rw [rowIndex_bits42, last_row_index44] at hh
    omega
  have he : rowBits42 r ∉ PTOP.TraceModelP.elig pivot pub l := by
    intro hm
    obtain ⟨j,hj,hjr⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hm)
    have hji : j = r := PTOP.TraceReadsP.physical_injective
      (hjr.trans (rowBits42_physical47 r))
    subst j
    exact unused (Finset.mem_filter.mp hj).2
  simp only [PTOP.LinkModel.balanceAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_neg hn,
    PTOP.LinkModel.eligibleColumn, dif_neg he, Subfield.coe_zero]

/-- Every cell required by the existing emitted copy/semantic bank agreement
is outside the trace-mask support. No all-cell field-to-Nat restriction. -/
theorem copy_used_not_eligible49 (i r : Nat) (used : I2.CopyUsed27 r i) :
    ¬ PTOP.TraceLinkP.eligible r i := by
  unfold I2.CopyUsed27 at used
  unfold PTOP.TraceLinkP.eligible
  split_ifs <;> omega

#print axioms mask_trace_unused49
#print axioms copy_used_not_eligible49
end I3
