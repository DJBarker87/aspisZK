import R2LMaterialFillQM31

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem mask_qm31_loop {H : Type} (dg : aspis_core.digest.Digest32 H) (n : Nat)
    (count index : Usize) (self : SeedExpander H) (values : alloc.vec.Vec aspis_core.field.QM31)
    (hn : index.val + n = count.val) :
    sample_qm31_into_loop dg self values count index =
      fillValues (maskSampleQM31 dg) n self values := by
  unfold sample_qm31_into_loop
  simpa only [fillLoop, mask_qm31_body] using
    fill_loop (maskSampleQM31 dg) n count index self values hn

/-- Complete vector append entry, retaining an arbitrary existing prefix,
every allocation outcome and the expander state at the first Rust error. -/
theorem mask_qm31_into {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : SeedExpander H) (values : alloc.vec.Vec aspis_core.field.QM31) (count : Usize) :
    sample_qm31_into dg self values count = fillValues (maskSampleQM31 dg) count.val self values := by
  exact mask_qm31_loop dg count.val count 0#usize self values (by simp)

#print axioms mask_qm31_loop
#print axioms mask_qm31_into
end PTOP.R2L.Material
end
