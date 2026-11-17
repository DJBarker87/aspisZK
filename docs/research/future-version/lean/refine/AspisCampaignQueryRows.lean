import AspisCampaignQueryOpeningState

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft

/-- Operations.pairs issues all eight pairs even on scan exhaustion. -/
theorem pairs_keys (H : Oracle) (out : List State → List State → LiteralTranscript.Challenge)
    (n : Nat) (s : State) (bs xs : List State) :
    (eval H (Operations.pairs out n s bs xs)).1.map Prod.fst = Transcript.queryInputs H n s := by
  induction n generalizing s bs xs with
  | zero => rfl
  | succ n ih =>
    simp only [Operations.pairs,eval,List.map_cons,Transcript.queryInputs]
    rw [ih]
    rfl

/-- Normalize the actual model query and rho rows without a verdict premise. -/
theorem model_query_rho_keys
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (image : Stage2.InputImage pub proof input) (H : Oracle) :
    ∃ mpub parsed, Semantic.absPublic pub = .ok (some mpub) ∧
      AspisOneTx.parseSummed (codecModelBytes proof) = some parsed ∧
      ∀ n, n = 31 ∨ n = 32 →
      (eval H (AspisR33.chainR33 (AspisR33.pr D) input.stored H
        input.statement input.proof n).toProgram).1.map Prod.fst =
        let s := if n = 31 then Messages.causalState H mpub (codecModelBytes proof) parsed 31
          else (Messages.queryTail H mpub (codecModelBytes proof) parsed).2
        let q := RawTranscriptFrameBytes.absorb s n (rowBytes (Messages.storedView (codecModelBytes proof) parsed) n)
        let a := H q
        q :: Transcript.queryInputs H (if n = 31 then 8 else 1) a := by
  obtain ⟨mpub,parsed,hpub,hparse,stored,statement,same⟩ := image
  refine ⟨mpub,parsed,hpub,hparse,?_⟩
  intro n hn
  have hm := same n (by omega)
  have hb := Messages.parsed_row_bounds _ _ hparse
  have he := Messages.early_bytes D (AspisRows40.Protocol.protocol D).extract
    mpub (codecModelBytes proof) parsed H hb n (by omega) (by omega)
  rw [Messages.msgsOf_off33 D (AspisRows40.Protocol.protocol D).extract
    mpub (codecModelBytes proof) parsed H n (by omega)] at he
  rw [he] at hm
  have hs := input_image_transcript D pub proof input mpub parsed stored statement same H n
  have hc : UnifiedSampler.stateOf SelectedTranscriptParams.params
      (Messages.transcript D (AspisRows40.Protocol.protocol D).extract mpub (codecModelBytes proof) parsed H n) =
      if n = 31 then Messages.causalState H mpub (codecModelBytes proof) parsed 31
      else (Messages.queryTail H mpub (codecModelBytes proof) parsed).2 := by
    rcases hn with rfl | rfl
    · simpa only [ite_true] using Messages.transcript_causal_state D
        (AspisRows40.Protocol.protocol D).extract mpub _ _ H hb 31 (by omega)
    · simpa only [show (32 : Nat) ≠ 31 by omega,ite_false] using Messages.query_state D
        (AspisRows40.Protocol.protocol D).extract mpub _ _ H hb
  change (eval H ((AspisR33.pr D).samp n
    (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H input.statement input.proof n)
    ((AspisR33.pr D).msg input.stored input.proof n
      (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H input.statement input.proof n))).toProgram).1.map Prod.fst = _
  rw [AspisR33.message_off33 D _ _ _ n _ (by omega)]
  change (eval H (LiteralByteSampler.samp n _ (input.proof n)).toProgram).1.map Prod.fst = _
  rw [← Operations.row_eq]
  rcases hn with rfl | rfl
  · simp only [Operations.row,hm,hs,hc,if_neg (by omega : 30+1 ≠ 26),ite_true,ite_false,eval,List.map_cons]
    rw [pairs_keys]
  · simp only [Operations.row,hm,hs,hc,ite_true,ite_false,Operations.plain,eval,List.map_cons,List.map_nil,
      Transcript.queryInputs]
    rfl

#print axioms pairs_keys
#print axioms model_query_rho_keys
end AspisCampaign.SemanticCode
end
