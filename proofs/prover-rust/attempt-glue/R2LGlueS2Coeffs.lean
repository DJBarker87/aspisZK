import R2LGlueS2RowCore

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

theorem variant_coefficients_s2_val (platform : I1.PlatformWord64)
    (rows : Array aspis_core.field.wide_exact.WideExact 1024#usize) :
    ∃ out, transport.Variant.coefficients aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy .S2 rows = ok out ∧
      ∀ j (hj : j < 1024), out.val[j]! = rows.val[(ProtocolRecords.s2Row ⟨j, hj⟩).val]! := by
  have h1024v : (1024#usize).val = 1024 := rfl
  have hrows_len : rows.val.length = 1024 := by simpa [h1024v] using rows.property
  unfold transport.Variant.coefficients
  have hspec := core.array.from_fn.spec_getElem! 1024#usize
    (transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy)
    (inv := fun _ st => st = (rows, transport.Variant.S2))
    (post := fun j v => ∀ hj : j < 1024, v = rows.val[(ProtocolRecords.s2Row ⟨j, hj⟩).val]!)
    (rows, transport.Variant.S2) rfl (by
      intro i st hi hst
      subst hst
      have hi' : i.val < 1024 := by omega
      obtain ⟨r, hr_eq, hr_val⟩ := variant_row_s2_eq platform i hi'
      have hidx : Array.index_usize rows r = ok rows.val[(ProtocolRecords.s2Row ⟨i.val, hi'⟩).val]! := by
        obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Array.index_usize_spec rows r
          (by change r.val < rows.val.length; rw [hr_val, hrows_len]; exact (ProtocolRecords.s2Row ⟨i.val, hi'⟩).isLt))
        rw [hx, hxv]; congr 1
        rw [← getElem!_pos rows.val _ (by rw [hr_val, hrows_len]; exact (ProtocolRecords.s2Row ⟨i.val, hi'⟩).isLt), hr_val]
      simp only [transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT,
        transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut]
      simp [hr_eq, hidx, bind_ok, WP.spec_ok])
  obtain ⟨out, hout_eq, hout_get⟩ := I2.spec_to_ok29 hspec
  exact ⟨out, hout_eq, fun j hj => by simpa [Array.getElem!_Nat_eq] using hout_get j (by omega) hj⟩


end PTOP.R2L.Glue
