import E2EHarvestRichRepeatedParent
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

open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisFuture.StageD verifier.candidate.one_tx

def authReached (D : LiteralByteProtocol.Decoder) (H : Oracle) (c : EntryContext)
    (log : Log Bytes State) : Prop :=
  let K := OracleProgramReplay.oracleOf log
  let X := (AspisRows40.Protocol.protocol D).extract
  ∃ s pub proof mpub parsed p g q i,
    callerInputs c = .ok (.Ok (s,pub,proof)) ∧
    Join.Context D X pub proof H mpub parsed p g q i ∧
    Join.Context D X pub proof K mpub parsed p g q i ∧
    OraclePortAdmission.Guard (AspisOneTx.take33
      (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)) ∧
    (¬ parentAgreement parsed q ∨
      joinMerkle (dig H) pub proof () .NONE p ≠ joinMerkle (dig K) pub proof () .NONE p)

theorem auth_of_final (D : LiteralByteProtocol.Decoder) (d : Input)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State)
    (late : earlyFeedback c = none) (tr : matchedTranscript D d H c log)
    (final : finalReached H c log) : authReached D H c log := by
  let X := (AspisRows40.Protocol.protocol D).extract
  let K := OracleProgramReplay.oracleOf log
  obtain ⟨s,pub,proof,v,w,sem,p,g,geo,ci,path,_,_,ph,pk,hg,fork⟩ := final
  obtain ⟨mpub,parsed,q,i,ctx,guard,rel⟩ := reader_context D X H c s pub proof p g ci late ph
  obtain ⟨_,mpub',hpub',same⟩ := tr s pub proof v w ci path
  have e := Option.some.inj (Result.ok_injective (hpub'.symm.trans ctx.1))
  subst mpub'
  have hp := (packed_parse_path_iff proof (abstractPackedParsed proof (v,w))).mp ⟨(v,w),path,rfl⟩
  have e' := Option.some.inj (hp.symm.trans ctx.2.1)
  have eq := same X
  rw [e'] at eq
  have other : Join.Context D X pub proof K mpub parsed p g q i := by
    refine ⟨ctx.1,ctx.2.1,pk,?_,?_⟩
    · rw [eq]; exact ctx.2.2.2.1
    · rw [eq]; exact ctx.2.2.2.2
  refine ⟨s,pub,proof,mpub,parsed,p,g,q,i,ci,ctx,other,guard,?_⟩
  by_cases h : parentAgreement parsed q
  · exact Or.inr (consistent_merkle D X pub proof H K mpub parsed p g q i ctx other eq rel geo hg fork h)
  · exact Or.inl h

#print axioms auth_of_final

end AspisE2E.PortH.G1.Labelled
