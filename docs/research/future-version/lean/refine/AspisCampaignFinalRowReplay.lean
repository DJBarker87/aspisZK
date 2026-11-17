import AspisCampaignAcceptedGlobalCollision
import AspisFinalSuffixRows

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- InputImage preserves the actual message fed to a row, including the
internally computed row 33. This is an erasure identity, not acceptance. -/
theorem image_chain_message
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (mpub : Semantic.ModelPublic) (parsed : Parsed)
    (stored : input.stored = codecModelBytes proof) (statement : input.statement = mpub)
    (same : ∀ j, j ≠ 33 → LiteralTranscript.erase (input.proof j) =
      LiteralTranscript.erase (Messages.baseMsgs (codecModelBytes proof) parsed j))
    (H : Oracle) (n : Nat) :
    LiteralTranscript.erase ((AspisR33.pr D).msg input.stored input.proof n
      (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H input.statement input.proof n)) =
    LiteralTranscript.erase ((AspisR33.protocolR33 D (AspisRows40.Protocol.protocol D).extract).msg
      (codecModelBytes proof) (Messages.msgsOf D (AspisRows40.Protocol.protocol D).extract
        mpub (codecModelBytes proof) parsed H) n
      (FinalRows.causalPrefix D (AspisRows40.Protocol.protocol D).extract mpub
        (codecModelBytes proof) parsed H n)) := by
  by_cases hn : n = 33
  · subst n
    rw [AspisR33.message_33,AspisR33.message_33]
    simp only [AspisR33.derived33,AspisR33.read33]
    rw [input_image_transcript D pub proof input mpub parsed stored statement same H 33,stored]
  · rw [AspisR33.message_off33 D _ _ _ n _ hn,
      AspisR33.message_off33 D _ _ _ n _ hn,Messages.msgsOf_off33 _ _ _ _ _ _ n hn]
    exact same n hn

/-- Full native scalar replay at a literal final-row payload. The framing
premise is a local interface, discharged from native claims and certificate
serialization in the accepted caller. -/
theorem final_scalar_model_replay
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input) (image : Stage2.InputImage pub proof input)
    (H : Oracle) (mpub : Semantic.ModelPublic) (parsed : Parsed)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (n : Nat) (lo : 33 ≤ n) (hi : n < 40) (row : U8) (hr : row.val = n)
    (payload : Slice U8) (m : SelectedTranscriptParams.Message)
    (hm : (AspisR33.protocolR33 D (AspisRows40.Protocol.protocol D).extract).msg
      (codecModelBytes proof) (Messages.msgsOf D (AspisRows40.Protocol.protocol D).extract
        mpub (codecModelBytes proof) parsed H) n
      (FinalRows.causalPrefix D (AspisRows40.Protocol.protocol D).extract mpub
        (codecModelBytes proof) parsed H n) = .payload m)
    (frame : m.val = FinalRows.framed payload) :
    let J := replayOracle (SourceObservations.modelRun D input H).1
    let s := FinalRows.causalState D (AspisRows40.Protocol.protocol D).extract mpub
      (codecModelBytes proof) parsed H n
    transcript.Transcript.scalar_k (dig J) ⟨bytesOf s,()⟩ row payload =
      transcript.Transcript.scalar_k (dig H) ⟨bytesOf s,()⟩ row payload := by
  dsimp only
  obtain ⟨mpub',parsed',hp',hparse,stored,statement,same⟩ := image
  have em := Option.some.inj (Result.ok_injective (hp'.symm.trans hpub))
  have ep := Option.some.inj (hparse.symm.trans hp)
  have statementFinal := statement.trans em
  rw [ep] at same
  have hs := input_image_transcript D pub proof input mpub parsed stored statementFinal same H n
  have hmsg := image_chain_message D pub proof input mpub parsed stored statementFinal same H n
  rw [hm] at hmsg
  have keys : DigCode.trace H (Transcript.scalar_k
      ⟨bytesOf (FinalRows.causalState D (AspisRows40.Protocol.protocol D).extract mpub
        (codecModelBytes proof) parsed H n),()⟩ row payload) =
      (eval H (AspisR33.chainR33 (AspisR33.pr D) input.stored H input.statement input.proof n).toProgram).1.map Prod.fst := by
    rw [(Transcript.scalar_k_byte_behavior H _ row (by omega) payload).2]
    change _ = (eval H (LiteralByteSampler.samp n
      (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H input.statement input.proof n)
      ((AspisR33.pr D).msg input.stored input.proof n _)).toProgram).1.map Prod.fst
    rw [← Operations.row_eq]
    cases n with
    | zero => omega
    | succ j =>
      simp only [Operations.row]
      rw [hmsg]
      simp only [LiteralTranscript.erase,hs,if_neg (by omega : j+1 ≠ 26),
        if_neg (by omega : j+1 ≠ 31),Operations.plain,eval,List.map_cons,List.map_nil]
      simp only [FinalRows.causalState,FinalRows.framed,frame,hr]
      rfl
  have he := replay_of_row_keys D input H _ n hi keys
  have hv := congrArg Prod.snd he
  simpa only [DigCode.eval_value,Transcript.scalar_k_source] using hv

set_option pp.fullNames true
#check @image_chain_message
#print axioms image_chain_message
#check @final_scalar_model_replay
#print axioms final_scalar_model_replay
end AspisCampaign.SemanticCode
end
