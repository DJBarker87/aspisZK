import AspisDigRuntime
import AspisDigAdequacy
import AspisDigSamplingSource
import AspisDigQueriesSource
import AspisDigSamplerDecode
import AspisDigSemantic

/-! Focused dependency join and universal deployed-instance transport.
This is not a theorem for the complete verifier or sampler rank arithmetic. -/
set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Applies to every existing or future DigCode refinement, not only the four
byte methods. It does not turn value equality into ordered-trace adequacy. -/
theorem run_deployed_eq {α : Type} (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H) (p : DigCode α) :
    p.run SolanaDigest.Insts.Aspis_coreDigestDigest32 = p.run (dig H) := by
  rw [solana_instance_eq H runtime]

theorem scalar_k_deployed_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : Transcript.T) (row : U8) (payload : Slice U8) :
    aspis_r1_cost_probe.transcript.Transcript.scalar_k
        SolanaDigest.Insts.Aspis_coreDigestDigest32 self row payload =
      aspis_r1_cost_probe.transcript.Transcript.scalar_k (dig H) self row payload := by
  rw [solana_instance_eq H runtime]

theorem scalar_deployed_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : Transcript.T) (row : U8) (payload : Slice U8) (nonzero : Bool) :
    aspis_r1_cost_probe.transcript.Transcript.scalar
        SolanaDigest.Insts.Aspis_coreDigestDigest32 self row payload nonzero =
      aspis_r1_cost_probe.transcript.Transcript.scalar (dig H) self row payload nonzero := by
  rw [solana_instance_eq H runtime]

theorem queries_deployed_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : Transcript.T) (row : U8) (payload : Slice U8) :
    aspis_r1_cost_probe.transcript.Transcript.queries
        SolanaDigest.Insts.Aspis_coreDigestDigest32 self row payload =
      aspis_r1_cost_probe.transcript.Transcript.queries (dig H) self row payload := by
  rw [solana_instance_eq H runtime]

theorem semantic_block_deployed_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : SemanticTranscript.T) (row : U8) (framed : Slice U8) :
    aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated
        SolanaDigest.Insts.Aspis_coreDigestDigest32 self row framed =
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated
        (dig H) self row framed := by
  rw [solana_instance_eq H runtime]

#print axioms run_deployed_eq
#print axioms scalar_k_deployed_eq
#print axioms scalar_deployed_eq
#print axioms queries_deployed_eq
#print axioms semantic_block_deployed_eq
end AspisRefine
