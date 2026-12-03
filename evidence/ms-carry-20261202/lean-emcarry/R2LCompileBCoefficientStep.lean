import R2LCompileCoefficientBinding
import I3EmptyRootEquality

namespace PTOP.R2L.CompileB
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def sourceS2Word {T : Type} [Inhabited T] (rows : Array T 1024#usize) (j : Nat) : T :=
  rows[PVSim.SourceGuard.rowPerm j]!

/-- Every machine index is supported by the selected S2 permutation: its
output uses only five base-four digits, so the array read cannot fail. -/
theorem coefficient_step_s2_spec {T : Type} [Inhabited T]
    (copy : core.marker.Copy T) (platform : I1.PlatformWord64)
    (rows : Array T 1024#usize) (i : Usize) :
    transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut
      copy (rows, .S2) i = ok (sourceS2Word rows i.val, (rows, .S2)) := by
  obtain ⟨r,hr,hv⟩ := PVSim.SourceGuard.source_row platform i
  have hb : r.val < 1024 := by
    rw [hv]
    exact PVSim.SourceGuard.rowPerm_bound _
  unfold transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hr, bind_ok, I2.idx_ok29 rows r hb, bind_ok]
  simp only [sourceS2Word, hv]

theorem coefficient_once_s2_spec {T : Type} [Inhabited T]
    (copy : core.marker.Copy T) (platform : I1.PlatformWord64)
    (rows : Array T 1024#usize) (i : Usize) :
    transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT.call_once
      copy (rows, .S2) i = ok (sourceS2Word rows i.val) := by
  unfold transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT.call_once
  rw [coefficient_step_s2_spec copy platform rows i]
  simp only [bind_tc_eq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]

theorem coefficient_mut_instance {T : Type} (copy : core.marker.Copy T) :
    (transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT copy).call_mut =
      transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut copy := rfl

theorem coefficient_once_instance {T : Type} (copy : core.marker.Copy T) :
    (transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT copy).call_once =
      transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT.call_once copy := rfl

#print axioms coefficient_step_s2_spec
#print axioms coefficient_once_s2_spec
#print axioms coefficient_mut_instance
#print axioms coefficient_once_instance
end PTOP.R2L.CompileB
