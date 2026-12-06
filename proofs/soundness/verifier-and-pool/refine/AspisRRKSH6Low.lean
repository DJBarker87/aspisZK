import AspisRRKSP4Follow
import AspisRRKSW4Components
import AspisRRKSH5Collision
import RWireRawLiteralDecoderRestore
import RWireRawFullPublicSelection

/-! Generic low-row completion at the protocol collision IV. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSH6
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14 AspisRR.RoundKSW4
open CanonicalCutEnrichedTranscript
open AspisRR.RoundKSP4
attribute [local irreducible] transcriptR33 AspisRR.RoundKS79.wordsFromRun
  HitMass.original AspisRR.RoundKS14.decision

theorem decodes_low_r1_iv0 :
    DecodesRowsDecAt (decR1 AspisRR.RoundKS23.node) SelectedTranscriptParams.params.iv 1 31 := by
  intro D P H Q
  dsimp only
  intro ha budget bad coll n a lo hi hf
  have hi33 : n < 33 := by omega
  let i := input (canon P) H
  let run := eval H (HitMass.original D (decision separatedNode) (canon P))
  let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
  let short := RWireLiteralLegacyDecoderCompletion.rawTrace D (fun _ _ => true) H
    i.statement i.proof (eval H (canon P)).1
  have first := hf
  dsimp only [OraclePortStoredExperimentC4.enrich] at first
  rw [FinalDecoding.chain_enriched] at first
  have first' := first
  rw [chain_first33 D (AspisRows40.Protocol.protocol D).extract _ H _ _ n hi33] at first'
  change firstCell (LiteralByteSampler.samp n ((LiteralByteProtocol.protocol D
    (AspisRows40.Protocol.protocol D).extract).transcript H i.statement i.proof n) (i.proof n)) = some a at first'
  rw [LiteralByteProtocol.transcript_eq] at first'
  have firstOld : firstCell ((LiteralByteProtocol.protocol D).chain H i.statement i.proof n) = some a := by
    change firstCell (LiteralByteSampler.samp n ((LiteralByteProtocol.protocol D).transcript H
      i.statement i.proof n) (i.proof n)) = some a
    rw [LiteralByteProtocol.transcript_eq]
    exact first'
  obtain ⟨tail,split⟩ := original_split_r1 D (canon P) H
  change run.1 = short ++ tail at split
  have read : Read short a := by
    have rawRead := AspisRR.RoundKS71R33.firstCell_mem40 H
      ((LiteralByteProtocol.protocol D).chain H i.statement i.proof n) a firstOld
    have vr := FS2.verifier_reads (LiteralByteProtocol.protocol D) (fun _ _ => true) H
      i.statement i.proof n hi33 a rawRead
    unfold short RWireLiteralLegacyDecoderCompletion.rawTrace Read
    rw [List.map_append]
    exact List.mem_append_right _ vr
  have tab : tableBefore emptyTable run.1 a = tableBefore emptyTable short a := by
    rw [split]
    exact TraceAppend.tableBefore_append _ _ _ _ read
  have suffix : traceFrom run.1 a = traceFrom short a ++ tail := by
    rw [split]
    exact TraceAppend.traceFrom_append _ _ _ read
  have qshort : firstReads emptyTable short ≤ Q :=
    (TraceAppend.firstReads_le_append emptyTable short tail).trans (by rw [← split]; exact budget)
  have cshort : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable short := by
    intro hit
    apply coll
    change hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable run.1
    rw [split]
    exact TraceAppend.hitsBad_of_prefix _ _ _ _ hit
  obtain ⟨format,_,tag,_,_⟩ := AspisRR.RoundKSP3.accepted_clean_shapes D P H _ Q ha budget bad coll
  have preEq : transcriptR33 (pr D) i.stored H i.statement i.proof n =
      (LiteralByteProtocol.protocol D).transcript H i.statement i.proof n := by
    rw [transcript_first33 D (AspisRows40.Protocol.protocol D).extract _ H _ _ n (by omega),
      LiteralByteProtocol.transcript_eq, LiteralByteProtocol.transcript_eq]
  have restored := nodeC_restore_through31 D P H SelectedTranscriptParams.params.iv Q
    ha budget bad coll n (by omega)
  dsimp only at restored
  have frame := AspisRR.RoundKSP4.frame_eq_first D (canon P) H n hi33 a first
  change RawCutWordsFromView.frameFromView D (view run) n = a at frame
  rw [frame, tab] at restored
  obtain ⟨own,pend,g,hd,follow⟩ := RWireRawLiteralDecoderCompletion.decodes_erased_and_follows D
    (fun _ _ => true) H i.statement i.proof format.1 (eval H (canon P)).1
    (FS.eval_consistent H _) Q qshort cshort n hi33 a firstOld
  let restore := RawLiteralDecoderDensity.restore
    (AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a (tableBefore emptyTable short a))
  have pub := RWireRawFullPublicSelection.at_first_cell D (fun _ _ => true) H i.statement i.proof
    format.1 tag (eval H (canon P)).1 (FS.eval_consistent H _) Q qshort cshort n hi33 a firstOld
  refine ⟨own,pend,(fun x xs => restore (g x xs)),?_,?_⟩
  · change decR1 AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a) = _
    rw [tab]
    unfold decR1
    rw [RawAdaptiveLiteralDecoder.decode_of_public _ _ _ _ i.statement pub]
    unfold RawLiteralDecoderDensity.decode
    rw [hd]
    rfl
  · change bfollow (fun x xs => restore (g x xs)) (traceFrom run.1 a) own pend (tableBefore emptyTable run.1 a) = _
    rw [tab,suffix, BackgroundOutputMap.bfollow_map]
    have extended := FollowAppend.bfollow_append_of_some g (traceFrom short a) tail own pend
      (tableBefore emptyTable short a) _ follow
    dsimp only [OraclePortStoredExperimentC4.enrich]
    rw [transcript_enrich, FinalDecoding.message_enriched, FinalDecoding.chain_enriched,
      effectiveMessage_eq, effectiveProof_off33 D _ H _ _ n (by omega), preEq,
      chain_first33 D (AspisRows40.Protocol.protocol D).extract _ H _ _ n hi33]
    have challenge : (eval H ((LiteralByteProtocol.protocol D
        (AspisRows40.Protocol.protocol D).extract).chain H i.statement i.proof n).toProgram).2 =
        (LiteralByteProtocol.protocol D).chal H i.statement i.proof n := by
      change (eval H (LiteralByteSampler.samp n ((LiteralByteProtocol.protocol D
        (AspisRows40.Protocol.protocol D).extract).transcript H i.statement i.proof n)
          (i.proof n)).toProgram).2 =
        (eval H (LiteralByteSampler.samp n ((LiteralByteProtocol.protocol D).transcript H
          i.statement i.proof n) (i.proof n)).toProgram).2
      rw [LiteralByteProtocol.transcript_eq, LiteralByteProtocol.transcript_eq]
    rw [challenge]
    rw [extended]
    exact congrArg some restored

theorem decodes_rows_low_iv0 :
    DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 1 31 := by
  intro D P H Q
  dsimp only
  intro ha budget bad coll n a lo hi first
  obtain ⟨own,pend,g,hd,hf⟩ := decodes_low_r1_iv0 D P H Q ha budget bad coll n a lo hi first
  refine ⟨own,pend,g,?_,hf⟩
  rw [NodeDec, NodeDecOf_of_success _ _ _ (by rw [hd]; exact Option.some_ne_none _)]
  exact hd

#print axioms decodes_low_r1_iv0
#print axioms decodes_rows_low_iv0
end AspisRR.RoundKSH6
end
