import E2EHarvestRichAuthCoverage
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

def feedbackConflict (D : LiteralByteProtocol.Decoder) (H : Oracle)
    (c : EntryContext) (log : Log Bytes State) : Prop :=
  let K := OracleProgramReplay.oracleOf log
  let X := (AspisRows40.Protocol.protocol D).extract
  ∃ s pub proof mpub parsed p g q i,
    callerInputs c = .ok (.Ok (s,pub,proof)) ∧
    Join.Context D X pub proof H mpub parsed p g q i ∧
    Join.Context D X pub proof K mpub parsed p g q i ∧
    joinMerkle (dig H) pub proof () .NONE p = joinMerkle (dig K) pub proof () .NONE p ∧
    ∃ a b : Fin 22, a ≠ b ∧ (q a).val / 4 = (q b).val / 4 ∧
      slice (opening parsed a.val) 672 128 ≠ slice (opening parsed b.val) 672 128

theorem feedback_conflict (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (D : LiteralByteProtocol.Decoder) (d : Input) (c : EntryContext) (H : Oracle) (log : Log Bytes State)
    (consistent : ∀ query ∈ log, query.2 = H query.1)
    (covered : ∀ a ∈ (eval H (paddedModelF callerFilter2 D d c)).1.map Prod.fst,
      a ∈ log.map Prod.fst)
    (final : finalReached H c log) (auth : authReached D H c log) :
    feedbackConflict D H c log := by
  obtain ⟨s,pub,proof,mpub,parsed,p,g,q,i,ci,ctx,other,guard,gap⟩ := auth
  obtain ⟨s',pub',proof',v,w,_,_,_,_,ci',path,_⟩ := final
  cases core.result.Result.Ok.inj (Result.ok_injective (ci'.symm.trans ci))
  have img := input_from_path d c s pub proof v w ci path
  have reads := auth_coverage D _ d c H log consistent covered pub proof mpub parsed p g q i ctx guard img
  have same := authentication_replay contract _ _ pub proof H _ mpub parsed p g q i ctx reads
  have bad := gap.resolve_right (fun ne => ne same)
  unfold parentAgreement at bad
  push Not at bad
  obtain ⟨a,b,eq,ne⟩ := bad
  exact ⟨s,pub,proof,mpub,parsed,p,g,q,i,ci,ctx,other,same,a,b,fun h => ne (by rw [h]),eq,ne⟩

#print axioms feedback_conflict

end AspisE2E.PortH.G1.Labelled
