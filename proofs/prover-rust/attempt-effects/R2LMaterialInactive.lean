import R2LMaterialSourceDLoop
import CompilerRowPadActive26

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- Reuse the generic emitted row-count supplier; no fixture execution. -/
theorem trace_rows (platform : I1.PlatformWord64) :
    aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = ok 1024#usize := by
  obtain ⟨rows, hr, hv⟩ := I3.trace_rows26 platform
  have he : rows = 1024#usize := UScalar.eq_of_val_eq (by simpa using hv)
  simpa only [he] using hr

/-- The emitted skip/add decision, with all outcomes of field addition kept. -/
theorem inactive_step (sum value : aspis_core.field.QM31) (active : Bool)
    (row dependent : Usize) :
    inactive_qm31_sum_except_step sum active row dependent value =
      if active then ok sum else
      if row != dependent then aspis_core.field.QM31.add sum value else ok sum := by
  unfold inactive_qm31_sum_except_step
  rfl

/-- Finite left-to-right inactive-row sum. Value reads occur even on active or
excluded rows, exactly as in the source; short slices therefore still fail. -/
def inactiveSum (values : Slice aspis_core.field.QM31)
    (active : Aeneas.Std.Array Bool 1024#usize) (dependent : Usize) :
    Nat → aspis_core.field.QM31 → Usize → Result aspis_core.field.QM31
  | 0, sum, _ => ok sum
  | n+1, sum, row => do
    let isActive ← Aeneas.Std.Array.index_usize active row
    let value ← Slice.index_usize values row
    let next ← if isActive then ok sum else
      if row != dependent then aspis_core.field.QM31.add sum value else ok sum
    inactiveSum values active dependent n next (Usize.wrapping_add row 1#usize)

/-- Complete source body including both index failures and field addition. -/
theorem inactive_body (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.QM31) (active : Aeneas.Std.Array Bool 1024#usize)
    (dependent row : Usize) (sum : aspis_core.field.QM31) :
    inactive_qm31_sum_except_loop.body values active dependent sum row =
      if row < 1024#usize then (do
        let isActive ← Aeneas.Std.Array.index_usize active row
        let value ← Slice.index_usize values row
        let next ← if isActive then ok sum else
          if row != dependent then aspis_core.field.QM31.add sum value else ok sum
        ok (ControlFlow.cont (next, Usize.wrapping_add row 1#usize)))
      else ok (ControlFlow.done sum) := by
  unfold inactive_qm31_sum_except_loop.body
  rw [trace_rows platform]
  simp only [bind_tc_eq, bind_ok, inactive_step, lift]

#print axioms trace_rows
#print axioms inactive_step
#print axioms inactive_body
end PTOP.R2L.Material
end
