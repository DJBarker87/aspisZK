import R2LMaterialFillM31

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem mask_m31_loop {H : Type} (dg : aspis_core.digest.Digest32 H) (n : Nat)
    (count index : Usize) (self : SeedExpander H) (values : alloc.vec.Vec aspis_core.field.M31)
    (hn : index.val + n = count.val) :
    sample_m31_into_loop dg self values count index =
      fillValues (rejectMaskM31 dg 16) n self values := by
  unfold sample_m31_into_loop
  simpa only [fillLoop, mask_m31_body] using
    fill_loop (rejectMaskM31 dg 16) n count index self values hn

/-- Complete vector append entry, retaining an arbitrary existing prefix,
every allocation outcome and the expander state at the first Rust error. -/
theorem mask_m31_into {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : SeedExpander H) (values : alloc.vec.Vec aspis_core.field.M31) (count : Usize) :
    sample_m31_into dg self values count = fillValues (rejectMaskM31 dg 16) count.val self values := by
  exact mask_m31_loop dg count.val count 0#usize self values (by simp)

#print axioms mask_m31_loop
#print axioms mask_m31_into
end PTOP.R2L.Material
end
