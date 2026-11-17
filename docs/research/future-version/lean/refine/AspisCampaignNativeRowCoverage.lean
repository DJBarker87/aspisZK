import AspisCampaignSemanticRowCoverage

/-! The actual native record buffer at its indexed state reads only addresses
in the same model run. Caller reachability is separate from this local bridge. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Generic raw source block equation, including the row-order rejection. -/
theorem native_block_log (H : Oracle) (s : State) (next row : U8) (frame : Slice U8) :
    (eval H (SemanticTranscript.sample_block_validated
      ⟨bytesOf s,(),next⟩ row frame).program).1 =
    if row = next then
      let q := RawTranscriptFrameBytes.absorb s row.val (codecModelBytes frame)
      let a := H q
      [(q,a), (squeeze (bytes a),H (squeeze (bytes a))),
        (AspisV8R19.DuplexFrames.advance (bytes a),
          H (AspisV8R19.DuplexFrames.advance (bytes a)))]
    else [] := by
  have hq := SemanticTranscript.parts_frame s ⟨bytesOf s,(),next⟩ rfl row frame
  have h1 : byteOf 1#u8 = (1 : AspisV8R19.DuplexFrames.Byte) := rfl
  have h2 : byteOf 2#u8 = (2 : AspisV8R19.DuplexFrames.Byte) := rfl
  by_cases h : row = next
  · subst row
    simp only [SemanticTranscript.sample_block_validated, bne_self_eq_false, Bool.false_eq_true,
      ite_false,ite_true,DigCode.program,eval,hq,Transcript.tagged_frame,
      Transcript.bytesOf_bytes,h1,h2]
    rfl
  · simp [SemanticTranscript.sample_block_validated,h,DigCode.program,eval]

/-- The local source row is given the actual parser record, not an assumed
model message. Its input state is the indexed native recurrence. Covers all
raw reads, including rows 25/26, before either circle sampler can reject. -/
theorem native_semantic_row_covered
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle)
    (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 26) :
    ∃ mpub,
      Semantic.absPublic pub = .ok (some mpub) ∧
      ∀ pair ∈ (eval H (SemanticTranscript.sample_block_validated
        ⟨bytesOf (SemanticTranscript.recordState H source.2 n
          (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
            (Messages.rootState (codecModelBytes proof))))),(),SemanticTranscript.byteRow n⟩
        (SemanticTranscript.byteRow n)
        (SemanticTranscript.recordAt source.2 (SemanticTranscript.byteRow n))).program).1,
        pair ∈ (SourceObservations.modelRun D input H).1 := by
  obtain ⟨mpub,parsed,hpub,hparse,hlog⟩ := model_semantic_row_log D pub proof input image H n lo hi
  refine ⟨mpub,hpub,?_⟩
  have buffered := Parser.allocated_cut_buffered proof scratch source cut
  have hp := Messages.packed_parsed ContractNe proof source buffered
  have hp' : AspisOneTx.parseSummed (codecModelBytes proof) =
      some (Messages.prefixParsed (codecModelBytes proof) source.2) := hp
  have he : parsed = Messages.prefixParsed (codecModelBytes proof) source.2 :=
    Option.some.inj (hparse.symm.trans hp')
  subst parsed
  rw [native_block_log,if_pos rfl,SemanticTranscript.byteRow_val n (by omega),
    Messages.record_state_causal H mpub _ source.2 hp' n lo hi,
    SemanticTranscript.recordAt_bytes,SemanticTranscript.byteRow_val n (by omega)]
  intro pair hpair
  apply model_chain_log_covered D input H n (by omega) pair
  rw [hlog]
  apply List.mem_append_left
  simpa only [OraclePortCompactDraft.rowBytes,if_pos (by omega : n < 27),
    Messages.storedView,Messages.prefixParsed] using hpair

set_option pp.fullNames true
set_option pp.universes true
#check @native_block_log
#print axioms native_block_log
#check @native_semantic_row_covered
#print axioms native_semantic_row_covered
end AspisCampaign.SemanticCode
end
