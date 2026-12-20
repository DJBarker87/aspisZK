import E2EHarvestRichAuthentication
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortFrozenOrder
attribute [local instance] Classical.propDecidable

open OraclePortStoredDecisionDraftC4 AspisFuture.StageD
theorem auth_coverage (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (d : Input) (c : EntryContext) (H : Oracle) (log : Log Bytes State)
    (consistent : ∀ query ∈ log, query.2 = H query.1)
    (covered : ∀ a ∈ (eval H (paddedModelF callerFilter2 D d c)).1.map Prod.fst,
      a ∈ log.map Prod.fst)
    (pub : Join.Public) (proof : Slice U8)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (guard : OraclePortAdmission.Guard (AspisOneTx.take33
      (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)))
    (img : InputImage pub proof (callerImage d c)) :
    readsAgree H (OracleProgramReplay.oracleOf log) (AspisOneTx.verifyMergedAll parsed q) := by
  obtain ⟨mp,pa,hm,hp,stored,statement,same⟩ := img
  have em := Option.some.inj (Result.ok_injective (hm.symm.trans ctx.1))
  have ep := Option.some.inj (hp.symm.trans ctx.2.1)
  rw [em] at statement
  rw [ep] at same
  have canonical : LiteralTranscript.erasePrefix (recordedPrefix D (callerImage d c) H) =
      Messages.transcript D X mpub (codecModelBytes proof) parsed H 40 := by
    unfold recordedPrefix
    rw [stored,statement]
    apply transcript_off33
    intro j hj
    rw [Messages.msgsOf_off33 D X _ _ _ H j hj]
    exact same j hj
  have reached : AspisOneTx.parseReachedS (codecModelBytes proof)
      (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40) = some parsed := by
    simp [AspisOneTx.parseReachedS,ctx.2.1]
    have hf := (input_fields _ _ _ _ ctx.2.2.2.2).1
    have hp := ctx.2.1
    have header := (AspisOneTx.acceptsSummed_iff _).mp (AspisOneTx.parseSummed_header _ _ hp).1
    have wire := (AspisOneTx.parseSummed_header _ _ hp).2
    have valid : Messages.PublicFact_valid mpub := by
      refine ⟨i.decoded,?_⟩
      simpa only [AspisOneTx.take33,Messages.transcript_statement] using hf.1
    exact (Messages.aligned D X mpub (codecModelBytes proof) parsed H wire
      (by omega) (Messages.parsed_row_bounds _ _ hp) valid
      (by simp only [Messages.PublicFact_tag,FinalRows.absPublic_tag pub mpub ctx.1,
        header.2.2.1,Option.getD_some]))
  rw [paddedModelF_log,AspisR33.HitMass.verifier,AspisR33.Decision.verifier_eval] at covered
  intro a ha
  apply OracleProgramReplay.oracleOf_eq H log consistent
  apply covered
  dsimp only
  rw [List.map_append]
  apply List.mem_append_right
  unfold recordedPrefix at canonical
  rw [canonical,stored]
  simp only [AspisR33.dV_aspisR33,guard,Messages.transcript_length,and_self,ite_true,
    reached,ctx.2.2.2.1,eval_bind,List.map_append]
  exact List.mem_append_left _ ha

#print axioms auth_coverage

end AspisE2E.PortH.G1.Labelled
