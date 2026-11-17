import AspisCampaignNativeRowCoverage

/-! Same-model-run replay of the indexed native semantic record operations.
The public value is fixed before quantifying over the oracle. No source log is
substituted for the model log. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Indexed native state before each semantic/circle row is reconstructed
from the same complete model log. This is an equality of raw 32-byte states. -/
theorem native_record_state_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      ∀ (H : Oracle) (n : Nat), 1 ≤ n → n ≤ 26 →
        let J := replayOracle (SourceObservations.modelRun D input H).1
        SemanticTranscript.recordState J source.2 n
          (J (RawTranscriptFrameBytes.publicInit mpub.pubBytes
            (Messages.rootState (codecModelBytes proof)))) =
        SemanticTranscript.recordState H source.2 n
          (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
            (Messages.rootState (codecModelBytes proof)))) := by
  obtain ⟨mpub,parsed,hpub,hparse,stored,statement,same⟩ := image
  refine ⟨mpub,hpub,?_⟩
  intro H n lo hi
  have image' : Stage2.InputImage pub proof input :=
    ⟨mpub,parsed,hpub,hparse,stored,statement,same⟩
  obtain ⟨mpub',parsed',hpub',hparse',hc⟩ := model_causal_state_replay D pub proof input image' H n (by omega)
  have ep := Option.some.inj (Result.ok_injective (hpub'.symm.trans hpub))
  have er := Option.some.inj (hparse'.symm.trans hparse)
  subst mpub'
  subst parsed'
  have hp := Messages.packed_parsed ContractNe proof source
    (Parser.allocated_cut_buffered proof scratch source cut)
  have hp' : AspisOneTx.parseSummed (codecModelBytes proof) =
      some (Messages.prefixParsed (codecModelBytes proof) source.2) := hp
  have he := Option.some.inj (hparse.symm.trans hp')
  subst parsed
  dsimp only
  rw [Messages.record_state_causal _ mpub _ source.2 hp' n lo hi,
    Messages.record_state_causal H mpub _ source.2 hp' n lo hi]
  exact hc

/-- Entire native block log and Result replay at the indexed source state,
including raw squeezes and advances, with a fixed public carrier for all H. -/
theorem native_semantic_row_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      ∀ (H : Oracle) (n : Nat), 1 ≤ n → n ≤ 26 →
        let code := fun (K : Oracle) => SemanticTranscript.sample_block_validated
          ⟨bytesOf (SemanticTranscript.recordState K source.2 n
            (K (RawTranscriptFrameBytes.publicInit mpub.pubBytes
              (Messages.rootState (codecModelBytes proof))))),(),SemanticTranscript.byteRow n⟩
          (SemanticTranscript.byteRow n)
          (SemanticTranscript.recordAt source.2 (SemanticTranscript.byteRow n))
        eval (replayOracle (SourceObservations.modelRun D input H).1)
            (code (replayOracle (SourceObservations.modelRun D input H).1)).program =
          eval H (code H).program := by
  obtain ⟨mpub,hpub,hs⟩ := native_record_state_replay ContractNe D pub proof input scratch source image cut
  refine ⟨mpub,hpub,?_⟩
  intro H n lo hi
  dsimp only
  rw [hs H n lo hi]
  apply PinnedProgramAgreement.eval_of_trace_agreement
  intro pair hp
  obtain ⟨mpub',hpub',covered⟩ := native_semantic_row_covered ContractNe D pub proof input scratch source image cut H n lo hi
  have ep := Option.some.inj (Result.ok_injective (hpub'.symm.trans hpub))
  subst mpub'
  rw [model_recorded_answer D input H pair.1 ⟨pair.2,covered pair hp⟩]

set_option pp.fullNames true
set_option pp.universes true
#check @native_record_state_replay
#print axioms native_record_state_replay
#check @native_semantic_row_replay
#print axioms native_semantic_row_replay
end AspisCampaign.SemanticCode
end
