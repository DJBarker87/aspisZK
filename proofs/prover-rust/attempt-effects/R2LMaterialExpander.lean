import R2LInterfaces

/- Exact selected emitted leaves. No distribution or OS interpretation is assumed. -/
noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
set_option autoImplicit false
set_option maxHeartbeats 300000

/-- The opaque zeroizing wrapper is retained with every outcome. No law about
its contents or returningness is silently assumed. -/
theorem expander_new {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (seed : Aeneas.Std.Array U8 32#usize) :
    aspis_prover.state_only_entropy.Profile21SourceExpander.new dg hash seed = (do
      let z ← zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
      ok { hash := hash, seed := z, counter := 0#u64,
           block := Aeneas.Std.Array.repeat 32#usize 0#u8, word := 8#usize }) := by
  unfold aspis_prover.state_only_entropy.Profile21SourceExpander.new
  rfl

/-- One occurrence-preserving digest invocation, with the domain, seed, and
little-endian counter in that order. The equality retains fail/diverge outcomes. -/
theorem expander_block {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (seed : Aeneas.Std.Array U8 32#usize) (counter : U64) :
    aspis_prover.state_only_entropy.profile21_source_expander_block dg hash seed counter =
      dg.digest hash (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize
        [aspis_prover.state_only_entropy.PROFILE21_SOURCE_EXPAND_DOMAIN,
         Aeneas.Std.Array.to_slice seed,
         Aeneas.Std.Array.to_slice (core.num.U64.to_le_bytes counter)])) := by
  unfold aspis_prover.state_only_entropy.profile21_source_expander_block
  simp only [lift, bind_ok]

#print axioms expander_new
#print axioms expander_block
end PTOP.R2L.Material
end
