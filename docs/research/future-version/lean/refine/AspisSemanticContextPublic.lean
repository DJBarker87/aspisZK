import AspisDigInputWitness
import AspisJoinInterface
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
/-- Context's actual input reader identifies the public statement at take33. -/
theorem context_decoded_public
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    SemanticPublicWire.parsePublic mpub.pubBytes=some i.decoded := by
  have hd := (input_fields _ _ _ _ ctx.2.2.2.2).1.1
  rw [take33_transcript40,transcript_statement] at hd
  exact hd
#print axioms context_decoded_public
end AspisRefine.Messages
end
