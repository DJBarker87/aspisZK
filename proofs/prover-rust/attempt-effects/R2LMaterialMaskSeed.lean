import R2LMaterialSampleColumns

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Exact seed derivation, including the zero-entropy comparison before context
encoding and the four-part digest. The comparison remains a computation. -/
theorem mask_seed {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (binding entropy : Aeneas.Std.Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) :
    derive_state_only_mask_seed_from_entropy_ref dg hash binding context entropy = (do
      let isZero ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 entropy
        (Aeneas.Std.Array.repeat 32#usize 0#u8)
      if isZero then ok (core.result.Result.Err StateOnlyMaskBuildError.ZeroPrivateEntropy) else do
        let encoded ← aspis_core.state_only_hiding.StateOnlyHidingContext.encode context
        let seed ← dg.digest hash (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize
          [MASK_SEED_DOMAIN, Aeneas.Std.Array.to_slice binding, Aeneas.Std.Array.to_slice encoded,
           Aeneas.Std.Array.to_slice entropy]))
        ok (core.result.Result.Ok seed)) := by
  unfold derive_state_only_mask_seed_from_entropy_ref
  simp only [lift, bind_ok]

#print axioms mask_seed
end PTOP.R2L.Material
end
