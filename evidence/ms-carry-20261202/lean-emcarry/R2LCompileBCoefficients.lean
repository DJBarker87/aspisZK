import R2LCompileBCoefficientStep

namespace PTOP.R2L.CompileB
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Symbolic coefficient array in source order; no entries are evaluated. -/
def s2Coefficients {T : Type} [Inhabited T] (rows : Array T 1024#usize) : Array T 1024#usize :=
  Array.make 1024#usize (List.ofFn (fun j : Fin 1024 => sourceS2Word rows j.val)) (by simp only [List.length_ofFn]; rfl)

theorem s2_coefficients_read {T : Type} [Inhabited T] (rows : Array T 1024#usize)
    (j : Fin 1024) :
    (s2Coefficients rows)[j.val]! = sourceS2Word rows j.val := by
  simp only [s2Coefficients, Array.getElem!_Nat_eq, Array.make_val]
  exact List.getElem!_ofFn _ j.val j.isLt

/-- Full selected S2 constructor equation, for arbitrary element type/contents.
The proved from_fn invariant supplies every bounded callback and unchanged state;
there is no array-constructor law assumption and no 1024-entry reduction. -/
theorem coefficients_s2_spec {T : Type} [Inhabited T]
    (copy : core.marker.Copy T) (platform : I1.PlatformWord64)
    (rows : Array T 1024#usize) :
    transport.Variant.coefficients copy .S2 rows = ok (s2Coefficients rows) := by
  unfold transport.Variant.coefficients
  have spec := core.array.from_fn.spec_stateless_getElem! 1024#usize
    (transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT copy)
    (rows, transport.Variant.S2) (fun j v => v = sourceS2Word rows j) (by
      intro i hi
      change WP.spec
        (transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut
          copy (rows, .S2) i) _
      rw [coefficient_step_s2_spec copy platform rows i]
      simp only [WP.spec_ok]
      exact ⟨rfl,rfl⟩)
  obtain ⟨out,hout,hreads⟩ := I2.spec_return7 _ _ spec
  rw [hout]
  apply congrArg Result.ok
  apply I3.array_eq_of_reads
  intro j
  rw [s2_coefficients_read]
  exact hreads j.val j.isLt

#print axioms s2_coefficients_read
#print axioms coefficients_s2_spec
end PTOP.R2L.CompileB
