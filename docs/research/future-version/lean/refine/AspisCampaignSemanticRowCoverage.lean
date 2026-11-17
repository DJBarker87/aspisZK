import AspisCampaignModelRowLog

/-! Raw semantic row coverage at the indexed native record state. The source
row has three reads; row 26's model log additionally contains the opening
reseed. No decoded-challenge equality is used as a proxy for raw bytes. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Pointwise raw log normalization, including the model's row-26 reseed. -/
theorem model_semantic_row_log
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (image : Stage2.InputImage pub proof input) (H : Oracle)
    (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 26) :
    ∃ mpub parsed,
      Semantic.absPublic pub = .ok (some mpub) ∧
      AspisOneTx.parseSummed (codecModelBytes proof) = some parsed ∧
      (eval H (AspisR33.chainR33 (AspisR33.pr D) input.stored H
        input.statement input.proof n).toProgram).1 =
        let q := RawTranscriptFrameBytes.absorb
          (Messages.causalState H mpub (codecModelBytes proof) parsed n) n
          (OraclePortCompactDraft.rowBytes
            (Messages.storedView (codecModelBytes proof) parsed) n)
        let a := H q
        [(q,a), (squeeze (bytes a), H (squeeze (bytes a))),
          (AspisV8R19.DuplexFrames.advance (bytes a),
            H (AspisV8R19.DuplexFrames.advance (bytes a)))] ++
        if n = 26 then
          [(RawTranscriptFrameBytes.reseed mpub.tag (step H a).2,
            H (RawTranscriptFrameBytes.reseed mpub.tag (step H a).2))]
        else [] := by
  obtain ⟨mpub,parsed,hpub,hparse,stored,statement,same⟩ := image
  refine ⟨mpub,parsed,hpub,hparse,?_⟩
  have hm := same n (by omega)
  have hb := Messages.parsed_row_bounds _ _ hparse
  have he := Messages.early_bytes D (AspisRows40.Protocol.protocol D).extract
    mpub (codecModelBytes proof) parsed H hb n (by omega) (by omega)
  rw [Messages.msgsOf_off33 D (AspisRows40.Protocol.protocol D).extract
    mpub (codecModelBytes proof) parsed H n (by omega)] at he
  rw [he] at hm
  have hs := input_image_transcript D pub proof input mpub parsed stored statement same H n
  have hc := Messages.transcript_causal_state D (AspisRows40.Protocol.protocol D).extract
    mpub (codecModelBytes proof) parsed H hb n (by omega)
  change (eval H ((AspisR33.pr D).samp n
    (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H input.statement input.proof n)
    ((AspisR33.pr D).msg input.stored input.proof n
      (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H input.statement input.proof n))).toProgram).1 = _
  rw [AspisR33.message_off33 D _ _ _ n _ (by omega)]
  change (eval H (LiteralByteSampler.samp n
    (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H input.statement input.proof n)
    (input.proof n)).toProgram).1 = _
  rw [← Operations.row_eq]
  cases n with
  | zero => omega
  | succ k =>
    simp only [Operations.row,hm,hs,hc]
    rw [statement]
    by_cases h26 : k+1 = 26
    · simp only [h26,ite_true,eval,step]
      rfl
    · simp only [h26,ite_false,if_neg (by omega : k+1 ≠ 31),Operations.plain,eval]
      rfl

set_option pp.fullNames true
set_option pp.universes true
#check @model_semantic_row_log
#print axioms model_semantic_row_log
end AspisCampaign.SemanticCode
end
