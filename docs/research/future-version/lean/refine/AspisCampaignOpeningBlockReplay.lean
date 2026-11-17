import AspisCampaignOpeningRowCoverage

/-! Raw source opening-block coverage using the actual P1 view suppliers.
This local interface quantifies over a supplied native payload and checks its
framing. It does not assert Prepared reachability or whole-verifier replay. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

theorem opening_block_log (H : Oracle) (s : State) (row : U8) (payload : Slice U8) :
    (eval H (Transcript.block ⟨bytesOf s,()⟩ row payload).program).1 =
      let q := RawTranscriptFrameBytes.absorb s row.val (FinalRows.framed payload)
      let a := H q
      [(q,a),(squeeze (bytes a),H (squeeze (bytes a))),
        (AspisV8R19.DuplexFrames.advance (bytes a),H (AspisV8R19.DuplexFrames.advance (bytes a)))] := by
  have h1 : byteOf 1#u8 = (1 : AspisV8R19.DuplexFrames.Byte) := rfl
  have h2 : byteOf 2#u8 = (2 : AspisV8R19.DuplexFrames.Byte) := rfl
  rw [Transcript.block_view]
  simp only [Transcript.absorb_frame,Transcript.tagged_frame,Transcript.bytesOf_bytes,h1,h2]
  rfl

/-- Native payload framing is the caller's explicit local byte condition.
The state is computed from the input's actual model carrier; it is not a
source-to-model state-equation hypothesis. -/
theorem opening_block_covered
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle)
    (row : U8) (lo : 27 ≤ row.val) (hi : row.val ≤ 30) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      ∀ payload : Slice U8,
        FinalRows.framed payload = Messages.viewSupplier source.1 row.val →
        ∀ pair ∈ (eval H (Transcript.block
          ⟨bytesOf (Messages.causalState H mpub (codecModelBytes proof)
            (Parser.abstractPackedParsed proof source) row.val),()⟩ row payload).program).1,
          pair ∈ (SourceObservations.modelRun D input H).1 := by
  obtain ⟨mpub,parsed,hpub,hparse,hlog⟩ := model_opening_row_log D pub proof input image H row.val lo hi
  have buffered := Parser.allocated_cut_buffered proof scratch source cut
  have hp := Messages.packed_parsed ContractNe proof source buffered
  have he := Option.some.inj (hparse.symm.trans hp)
  subst parsed
  refine ⟨mpub,hpub,?_⟩
  intro payload framed pair hpair
  rw [opening_block_log,framed,Messages.packed_viewSupplier_bytes ContractNe D
    (AspisRows40.Protocol.protocol D).extract mpub proof source H buffered row.val lo (by omega)] at hpair
  apply model_chain_log_covered D input H row.val (by omega) pair
  rw [hlog]
  exact List.mem_append_left _ hpair

/-- Complete source block replay at the actual causal opening state. -/
theorem opening_block_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      ∀ (H : Oracle) (row : U8), 27 ≤ row.val → row.val ≤ 30 →
        ∀ payload : Slice U8,
          FinalRows.framed payload = Messages.viewSupplier source.1 row.val →
          let code := fun (K : Oracle) => Transcript.block
            ⟨bytesOf (Messages.causalState K mpub (codecModelBytes proof)
              (Parser.abstractPackedParsed proof source) row.val),()⟩ row payload
          eval (replayOracle (SourceObservations.modelRun D input H).1)
              (code (replayOracle (SourceObservations.modelRun D input H).1)).program =
            eval H (code H).program := by
  obtain ⟨mpub,parsed,hpub,hparse,stored,statement,same⟩ := image
  have image' : Stage2.InputImage pub proof input := ⟨mpub,parsed,hpub,hparse,stored,statement,same⟩
  have hp := Messages.packed_parsed ContractNe proof source (Parser.allocated_cut_buffered proof scratch source cut)
  have er := Option.some.inj (hparse.symm.trans hp)
  subst parsed
  refine ⟨mpub,hpub,?_⟩
  intro H row lo hi payload framed
  obtain ⟨mpub',parsed',hpub',hparse',hc⟩ := model_causal_state_replay D pub proof input image' H row.val (by omega)
  have ep := Option.some.inj (Result.ok_injective (hpub'.symm.trans hpub))
  have er := Option.some.inj (hparse'.symm.trans hp)
  subst mpub'
  subst parsed'
  dsimp only
  rw [hc]
  apply PinnedProgramAgreement.eval_of_trace_agreement
  intro pair hpair
  obtain ⟨mpub',hpub',covered⟩ := opening_block_covered ContractNe D pub proof input scratch source image' cut H row lo hi
  have ep := Option.some.inj (Result.ok_injective (hpub'.symm.trans hpub))
  subst mpub'
  rw [model_recorded_answer D input H pair.1 ⟨pair.2,covered payload framed pair hpair⟩]

set_option pp.fullNames true
set_option pp.universes true
#check @opening_block_log
#print axioms opening_block_log
#check @opening_block_covered
#print axioms opening_block_covered
#check @opening_block_model_replay
#print axioms opening_block_model_replay
end AspisCampaign.SemanticCode
end
