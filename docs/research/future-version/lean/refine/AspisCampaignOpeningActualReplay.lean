import AspisCampaignOpeningScalarReplay

/-! Discharge the framing interface for the three literal native opening
payloads: y1, encoded inactive, round0. The row-30 second-alpha builder and
later query/rho continuation remain outside this local result. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

def actualOpeningPayload (v : verifier.View) (j : Fin 3) : Slice U8 :=
  if j.val = 0 then v.y1
  else if j.val = 1 then Array.to_slice (codecEncoderBytes v.inactive)
  else v.round0

theorem actual_opening_payload_frame (v : verifier.View) (j : Fin 3) :
    FinalRows.framed (actualOpeningPayload v j) =
      Messages.viewSupplier v (27+j.val) := by
  fin_cases j <;> simp only [actualOpeningPayload,Messages.viewSupplier,
    Messages.native_frame,Nat.reduceAdd,ite_true,ite_false,Nat.reduceEqDiff]

/-- Concrete source payloads, no payload-framing hypothesis. The starting
state is the computed causal state; caller reachability is still separate. -/
theorem actual_opening_scalars_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      ∀ (H : Oracle) (j : Fin 3),
        let state := fun (K : Oracle) => (⟨bytesOf (Messages.causalState K mpub (codecModelBytes proof)
          (Parser.abstractPackedParsed proof source) (27+j.val)),()⟩ : Transcript.T)
        let J := replayOracle (SourceObservations.modelRun D input H).1
        transcript.Transcript.scalar (dig J) (state J) (SemanticTranscript.byteRow (27+j.val))
            (actualOpeningPayload source.1 j) (decide (j.val=0)) =
          transcript.Transcript.scalar (dig H) (state H) (SemanticTranscript.byteRow (27+j.val))
            (actualOpeningPayload source.1 j) (decide (j.val=0)) := by
  obtain ⟨mpub,hpub,hr⟩ := opening_scalar_model_replay ContractNe D pub proof input scratch source image cut
  refine ⟨mpub,hpub,?_⟩
  intro H j
  have hj := j.isLt
  have hv := SemanticTranscript.byteRow_val (27+j.val) (by omega)
  have h := hr H (SemanticTranscript.byteRow (27+j.val)) (by omega) (by omega)
    (actualOpeningPayload source.1 j) (decide (j.val=0))
    (by rw [hv]; exact actual_opening_payload_frame source.1 j)
  simpa only [hv] using h

set_option pp.fullNames true
set_option pp.universes true
#check @actual_opening_payload_frame
#print axioms actual_opening_payload_frame
#check @actual_opening_scalars_model_replay
#print axioms actual_opening_scalars_model_replay
end AspisCampaign.SemanticCode
end
