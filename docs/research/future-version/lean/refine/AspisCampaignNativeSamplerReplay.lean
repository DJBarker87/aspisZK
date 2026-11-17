import AspisCampaignNativeRowReplay

/-! Replay of the complete native semantic and circle sampler helpers, at the
indexed native record states; no sampler-success premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- A native transcript built from the parser's indexed record recurrence. -/
def nativeRecordTranscript (H : Oracle) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (p : r1_wire.Prefix) (n : Nat) : SemanticTranscript.T :=
  ⟨bytesOf (SemanticTranscript.recordState H p n
    (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
      (Messages.rootState (codecModelBytes proof))))),(),SemanticTranscript.byteRow n⟩

/-- Both complete sampler Results and continuation transcripts are functions
of the same model run, including clean rejection, abort and divergence of the
pure operations. The fixed parser record is used for both oracle executions. -/
theorem native_samplers_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      ∀ (H : Oracle) (n : Nat), 1 ≤ n → n ≤ 26 →
        let J := replayOracle (SourceObservations.modelRun D input H).1
        let record : r1_wire.ValidatedRecord :=
          ⟨SemanticTranscript.byteRow n,
            SemanticTranscript.recordAt source.2 (SemanticTranscript.byteRow n)⟩
        r1_wire.SemanticTranscript.semantic_validated (dig J)
            (nativeRecordTranscript J mpub proof source.2 n) record =
          r1_wire.SemanticTranscript.semantic_validated (dig H)
            (nativeRecordTranscript H mpub proof source.2 n) record ∧
        r1_wire.SemanticTranscript.circle_validated (dig J)
            (nativeRecordTranscript J mpub proof source.2 n) record =
          r1_wire.SemanticTranscript.circle_validated (dig H)
            (nativeRecordTranscript H mpub proof source.2 n) record := by
  obtain ⟨mpub,hpub,hr⟩ := native_semantic_row_replay ContractNe D pub proof input scratch source image cut
  obtain ⟨mpub',hpub',hs⟩ := native_record_state_replay ContractNe D pub proof input scratch source image cut
  have ep := Option.some.inj (Result.ok_injective (hpub'.symm.trans hpub))
  subst mpub'
  refine ⟨mpub,hpub,?_⟩
  intro H n lo hi
  have hb := congrArg Prod.snd (hr H n lo hi)
  simp only [DigCode.eval_value,SemanticTranscript.sample_block_source] at hb
  have ht : nativeRecordTranscript (replayOracle (SourceObservations.modelRun D input H).1)
      mpub proof source.2 n = nativeRecordTranscript H mpub proof source.2 n := by
    unfold nativeRecordTranscript
    rw [hs H n lo hi]
  dsimp only
  change r1_wire.SemanticTranscript.sample_block_validated _ (nativeRecordTranscript _ mpub proof source.2 n) _ _ =
    r1_wire.SemanticTranscript.sample_block_validated _ (nativeRecordTranscript H mpub proof source.2 n) _ _ at hb
  rw [ht] at hb ⊢
  constructor
  · simp only [r1_wire.SemanticTranscript.semantic_validated,
      r1_wire.ValidatedRecord.impl.row,r1_wire.ValidatedRecord.impl.framed,bind_tc_eq,bind_ok,hb]
  · simp only [r1_wire.SemanticTranscript.circle_validated,
      r1_wire.ValidatedRecord.impl.row,r1_wire.ValidatedRecord.impl.framed,bind_tc_eq,bind_ok,hb]

set_option pp.fullNames true
set_option pp.universes true
#check @native_samplers_model_replay
#print axioms native_samplers_model_replay
end AspisCampaign.SemanticCode
end
