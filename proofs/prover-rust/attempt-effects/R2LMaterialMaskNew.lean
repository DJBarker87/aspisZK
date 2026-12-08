import R2LMaterialSampleCells

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false

/-- The actual field-mask constructor is pure in the emission. It starts with
word=8, so the first next_word refreshes before decoding any cached byte. -/
theorem mask_expander_new {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (seed : Aeneas.Std.Array U8 32#usize) :
    SeedExpander.new dg hash seed =
      ok ({hash := hash, seed := seed, counter := 0#u64, block := Aeneas.Std.Array.repeat 32#usize 0#u8, word := 8#usize} : SeedExpander H) := by
  unfold SeedExpander.new
  rfl

#print axioms mask_expander_new
end PTOP.R2L.Material
end
