import AspisDigDivisionRank
import AspisDigGammaArithmetic
import AspisDigSamplerBounds
import AspisDigFieldNeeds
import AspisDigRound2

/-! Focused round-3 join. Pointwise values are the refinement interface.
No ordered-trace adequacy is asserted or required. -/
set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open SamplerDivision

/-- Value equality for the pinned emitted division pass after numeric abstraction.
The input is eight arbitrary u32 words in little-endian positional order. -/
theorem qm31_div_pass_value (a : Words) :
    (do let (out, rem) ← aspis_r1_cost_probe.sampler.qm31_div_pass a
        Result.ok (prefixValue out 8, rem.val)) =
      .ok (prefixValue a 8 / P, prefixValue a 8 % P) := by
  obtain ⟨out, rem, he, hq, hr, _⟩ := qm31_div_pass_refines a
  rw [he]
  simp only [bind_tc_eq, bind_ok, hq, hr]

/-- The named runtime value contract transfers the entire circle_validated
Result, including aborts and clean rejections. Its ideal model equality is owed. -/
theorem circle_validated_deployed_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : SemanticTranscript.T)
    (record : aspis_r1_cost_probe.r1_wire.ValidatedRecord) :
    aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated
      SolanaDigest.Insts.Aspis_coreDigestDigest32 self record =
    aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated (dig H) self record := by
  rw [solana_instance_eq H runtime]

#print axioms qm31_div_pass_value
#print axioms circle_validated_deployed_eq
end AspisRefine
