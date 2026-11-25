import AspisRRKSP4Words
import AspisRRKSP4Decoder
import RWireRawLiteralDecoderRestore
import RWireRawFullPublicSelection

/-! Query-adjacent background completion at the protocol collision IV. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSP4
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14 AspisRR.RoundKSW4
open CanonicalCutEnrichedTranscript
attribute [local irreducible] transcriptR33 AspisRR.RoundKS79.wordsFromRun
  HitMass.original AspisRR.RoundKS14.decision

theorem original_split_r1 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    ∃ tail, (eval H (HitMass.original D (decision separatedNode) P)).1 =
      RWireLiteralLegacyDecoderCompletion.rawTrace D (fun _ _ => true) H
        (input P H).statement (input P H).proof (eval H P).1 ++ tail := by
  have split40 : ∃ tail, (eval H (HitMass.original D (decision separatedNode) P)).1 =
      FinalRun.proverPrefix D P H ++ tail := by
    rw [HitMass.original_eval]
    unfold FinalRun.proverPrefix FinalBridgeStatement.rawTrace40 Starts.verifier
    dsimp only
    rw [eval_bind]
    change ∃ terminal, (eval H P).1 ++
      (eval H (AspisR33.Decision.verifier D (input P H).stored
        ((decision separatedNode) (input P H).stored) (input P H).statement (input P H).proof)).1 = _
    rw [AspisR33.Decision.verifier, eval_bind]
    simp only [eval, List.append_nil]
    exact ⟨_, (List.append_assoc ..).symm⟩
  obtain ⟨tail40,ht40⟩ := split40
  obtain ⟨tail7,ht7⟩ := WordRun.split D P H
  have short : (WordRun.Run33 D P H).1 =
      RWireLiteralLegacyDecoderCompletion.rawTrace D (fun _ _ => true) H
        (input P H).statement (input P H).proof (eval H P).1 := by
    rw [WordRun.Run33, RawCutProverCompiler.experiment_eval,
      OraclePortStoredProjectionC4.project_eval]
    rfl
  refine ⟨tail7 ++ tail40, ?_⟩
  rw [ht40]
  change (WordRun.Run40 D P H).1 ++ tail40 = _
  rw [ht7, short, List.append_assoc]

theorem decodes_query_protocol_iv :
    DecodesRowsDecAt (decR1 AspisRR.RoundKS23.node) SelectedTranscriptParams.params.iv 31 33 := by
  intro D P H Q
  dsimp only
  intro ha budget bad coll n a lo hi hf
  let i := input (canon P) H
  let run := eval H (HitMass.original D (decision separatedNode) (canon P))
  let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
  let short := RWireLiteralLegacyDecoderCompletion.rawTrace D (fun _ _ => true) H
    i.statement i.proof (eval H (canon P)).1
  have first := hf
  dsimp only [OraclePortStoredExperimentC4.enrich] at first
  rw [FinalDecoding.chain_enriched] at first
  have first' := first
  rw [chain_first33 D (AspisRows40.Protocol.protocol D).extract _ H _ _ n hi] at first'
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
      i.statement i.proof n hi a rawRead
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
  have words := query_choose_eq D P H _ Q ha budget bad coll n lo hi a first
  change AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a)
    (LiteralTranscript.erasePrefix (transcriptR33 (pr D) i.stored H i.statement i.proof n))
    (LiteralTranscript.erase (i.proof n)) = w at words
  rw [tab, preEq] at words
  obtain ⟨own,pend,g,hd,follow⟩ := RWireRawLiteralDecoderRestore.decodes_and_follows D
    (fun _ _ => true) H i.statement i.proof format.1 (eval H (canon P)).1
    (FS.eval_consistent H _) Q qshort cshort n hi a firstOld
    (AspisRR.RoundKS95.choose AspisRR.RoundKS23.node) w (by dsimp only; rw [words]; exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩)
  have pub := RWireRawFullPublicSelection.at_first_cell D (fun _ _ => true) H i.statement i.proof
    format.1 tag (eval H (canon P)).1 (FS.eval_consistent H _) Q qshort cshort n hi a firstOld
  refine ⟨own,pend,g,?_,?_⟩
  · change decR1 AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a) = _
    rw [tab]
    unfold decR1
    rw [RawAdaptiveLiteralDecoder.decode_of_public _ _ _ _ i.statement pub]
    exact hd
  · change bfollow g (traceFrom run.1 a) own pend (tableBefore emptyTable run.1 a) = _
    rw [tab,suffix]
    have extended := FollowAppend.bfollow_append_of_some g (traceFrom short a) tail own pend
      (tableBefore emptyTable short a) _ follow
    dsimp only [OraclePortStoredExperimentC4.enrich]
    rw [transcript_enrich, FinalDecoding.message_enriched, FinalDecoding.chain_enriched,
      effectiveMessage_eq, effectiveProof_off33 D _ H _ _ n (by omega), preEq,
      chain_first33 D (AspisRows40.Protocol.protocol D).extract _ H _ _ n hi]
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
    exact extended

theorem decodes_query_NodeDec_protocol_iv :
    DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 31 33 := by
  intro D P H Q
  dsimp only
  intro ha budget bad coll n a lo hi first
  obtain ⟨own,pend,g,hd,hf⟩ := decodes_query_protocol_iv D P H Q ha budget bad coll n a lo hi first
  refine ⟨own,pend,g,?_,hf⟩
  rw [NodeDec, NodeDecOf_of_success _ _ _ (by rw [hd]; exact Option.some_ne_none _)]
  exact hd

#print axioms original_split_r1
#print axioms decodes_query_protocol_iv
#print axioms decodes_query_NodeDec_protocol_iv
end AspisRR.RoundKSP4
end
