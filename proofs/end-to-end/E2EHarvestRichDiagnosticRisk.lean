import E2EHarvestRichLateTag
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

open verifier.candidate.one_tx
def diagnosticRisk : Prop :=
  ∃ err : verifier.Error, (err = .Relation ∨ err = .Parse ∨ err = .Merkle) ∧
    ∃ msg, error_log err = .ok msg ∧ solana_msg.sol_log msg ≠ .ok ()

theorem returned_if_logged (H : Oracle) (c : EntryContext)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (ci : callerInputs c = .ok (.Ok (s,pub,proof)))
    (logged : ¬ diagnosticRisk)
    (status : verify_unobserved (dig H) pub proof () = .ok (.Err verifier.Error.Relation) ∨
      treeStatus (verify_unobserved (dig H) pub proof ())) :
    ∃ out, observed (dig H) c = .ok out := by
  by_contra stop
  have done (err : verifier.Error) (mem : err = .Relation ∨ err = .Parse ∨ err = .Merkle) :
      ∃ code, AspisX1.error err = .ok code := by
    obtain ⟨msg,tag,eq⟩ := verifier_error_diagnostic err
    have ret : solana_msg.sol_log msg = .ok () := by
      by_contra bad
      exact logged ⟨err,mem,msg,tag,bad⟩
    rw [eq,ret,bind_ok]
    exact ⟨_,rfl⟩
  rcases (admitted_outer_stop c H s pub proof ci).mp stop with absent|⟨err,run,bad⟩
  · rcases status with h|h|h|h <;> exact absent ⟨_,h⟩
  · apply bad
    apply done
    rcases status with h|h|h|h <;> rw [h,Result.ok.injEq] at run <;> cases run <;> simp

theorem diagnostic_risk_of_gap (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State)
    (consistent : ∀ query ∈ log, query.2 = H query.1)
    (covered : ∀ a ∈ (eval H (paddedModelF callerFilter2 D d c)).1.map Prod.fst,
      a ∈ log.map Prod.fst)
    (negative : rustVerdict H c = false) (late : earlyFeedback c = none)
    (gap : encodeFeedback (translatedFeedback H c) ≠ sourceLabel c log false)
    (final : finalReached H c log) : diagnosticRisk := by
  let X := (AspisRows40.Protocol.protocol D).extract
  let K := OracleProgramReplay.oracleOf log
  obtain ⟨s,pub,proof,v,w,sem,p,g,geo,ci,path,_,_,ph,pk,hg,fork⟩ := final
  obtain ⟨mpub,parsed,q,i,ctx,guard,rel⟩ := reader_context D X H c s pub proof p g ci late ph
  have img := input_from_path d c s pub proof v w ci path
  have reads := auth_coverage D X d c H log consistent covered pub proof mpub parsed p g q i ctx guard img
  have same := authentication_replay contract D X pub proof H K mpub parsed p g q i ctx reads
  have total := auth_total contract D X pub proof H mpub parsed p g q i ctx
  have tags := late_tag D X pub proof H K mpub parsed p g q i ctx
    (late_admitted H c s pub proof ci late) pk rel geo hg fork same
  by_contra logged
  have ret := fun L => returned_if_logged L c s pub proof ci logged
  have returned : (∃ out, observed (dig H) c = .ok out) ∧ (∃ out, observed (dig K) c = .ok out) := by
    rcases tags with ⟨h,k⟩|⟨h,k⟩
    · exact ⟨ret H (.inl h),ret K (.inr (k.symm ▸ total))⟩
    · exact ⟨ret H (.inr (h.symm ▸ total)),ret K (.inl k)⟩
  obtain ⟨⟨_,h⟩,⟨_,k⟩⟩ := returned
  apply gap
  have left := translatedFeedback_returned D d contract H c _ h
  have right := translatedFeedback_returned D d contract K c _ k
  rw [negative] at left
  unfold sourceLabel
  simp only [Bool.false_eq_true,ite_false,(replayFeedbackProgram_exact K c).1,left,right,K]
  cases rustVerdict (OracleProgramReplay.oracleOf log) c <;> rfl

#print axioms diagnostic_risk_of_gap

end AspisE2E.PortH.G1.Labelled
