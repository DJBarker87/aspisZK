import R2LMaterialNonce

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 300000

/-- The field-mask expander has its own domain. Each refresh is one digest of
domain, seed and little-endian counter, preserving every digest outcome. -/
theorem mask_expander_block {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (seed : Aeneas.Std.Array U8 32#usize) (counter : U64) :
    state_only_mask_expander_block dg hash seed counter =
      dg.digest hash (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize
        [MASK_EXPAND_DOMAIN, Aeneas.Std.Array.to_slice seed,
         Aeneas.Std.Array.to_slice (core.num.U64.to_le_bytes counter)])) := by
  unfold state_only_mask_expander_block
  simp only [lift, bind_ok]

#print axioms mask_expander_block
end PTOP.R2L.Material
end
