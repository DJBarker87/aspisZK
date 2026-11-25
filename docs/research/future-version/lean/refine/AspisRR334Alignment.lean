import AspisRR333Receipts
import AspisRRKS22Details

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round334
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open OraclePortStoredDecisionDraftC4

/-- The two checks needed for canonical producer and all-root receipts.
This is a property of the verifier decision on every run. -/
def ReceiptAligned (d : Decision) : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State),
    (eval H (HitMass.original D d P)).2.2 = true →
    ∃ p q data, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      LiteralMatchingData.read (typedRows p q (take33 (reached40 D P H))) = some data

/-- The parser-only projection is also named independently. -/
def ParserAligned (d : Decision) : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State),
    (eval H (HitMass.original D d P)).2.2 = true →
    ∃ p, parseReachedS (input P H).stored (reached40 D P H) = some p

theorem decision_receiptAligned (node : RoundKS14.Node) :
    ReceiptAligned (RoundKS14.decision node) := by
  intro D P H accepted
  obtain ⟨p,q,i,parsed,query,_,_,checked⟩ := RoundKS22.accepted_details node D P H accepted
  refine ⟨p,q,i.data,parsed,query,?_⟩
  rw [← Checks.typedRows_take]
  exact (verifySR33_accepted _ i checked).1

theorem decision_parserAligned (node : RoundKS14.Node) :
    ParserAligned (RoundKS14.decision node) := by
  intro D P H accepted
  obtain ⟨p,q,data,parsed,_,_⟩ := decision_receiptAligned node D P H accepted
  exact ⟨p,parsed⟩

theorem item29_parserAligned : ParserAligned (RoundKS14.decision RoundKS14.separatedNode) :=
  decision_parserAligned _

theorem childrenNode_parserAligned (node : Round320.NodeAddress) :
    ParserAligned (RoundKS14.decision (Round322.childrenNode node)) :=
  decision_parserAligned _

/-- Root targets follow from parsing and transcript matching, without any
reference to the original terminal decision's acceptance. -/
theorem parsed_matching_targets (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (data : MatchingSupport.Data AspisWideTower.WideExact)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (matching : LiteralMatchingData.read (typedRows p q (take33 (reached40 D P H))) = some data) :
    ∀ k : Fin 3, BinRawByteCollisionTargets.pred (OraclePortReachedRootsC6.selectors k)
      (frames40 D P H k) = some (committedRoot p k.val) := by
  rw [reached_take33] at matching
  have aligned := (parsedS _ _ p parsed).2.2.1
  rw [reached_take33] at aligned
  obtain ⟨_,_,_,⟨root0,c0,row0,bytes0⟩,rows⟩ := aligned
  obtain ⟨c0',at0⟩ := OraclePortReachedRootsC6.erased_index D P H 0 (by omega)
  have msg0 : LiteralTranscript.erase ((input P H).proof 0) = .initial root0 :=
    congrArg Prod.fst (Option.some.inj (at0.symm.trans row0))
  have root0same := OraclePortRootBytesC6.initial p root0 bytes0.symm
  have h0 : BinRawByteCollisionTargets.pred 2 (frames40 D P H 0) = some (committedRoot p 0) := by
    change BinRawByteCollisionTargets.pred 2 (RawCutWordsFromView.frameFromView D (view (run40 D P H)) 0) = _
    rw [frame_eq40 D P H 0 (by omega),root0same]
    exact OraclePortFrameShapesC6.initial_target D H _ _ root0 msg0
  obtain ⟨b2,c2,row2,bytes2⟩ := rows 2 (by omega) (by omega)
  obtain ⟨c2',at2⟩ := OraclePortReachedRootsC6.erased_index D P H 2 (by omega)
  have msg2 : LiteralTranscript.erase ((input P H).proof 2) = .payload b2 :=
    congrArg Prod.fst (Option.some.inj (at2.symm.trans row2))
  obtain ⟨root1,encoded2⟩ := OraclePortParsedRootsC6.c2_record p q
    (OraclePortReachedRunC6.reached D P H) data matching b2 c2 row2
  have record2 : p.semantic[2]?.getD [] = b2.val := by
    simpa only [rowBytes,show (2:Nat) < 27 by decide,ite_true] using bytes2.symm
  have root1same := OraclePortRootBytesC6.second p root1 (record2.trans encoded2)
  have h1 : BinRawByteCollisionTargets.pred 2 (frames40 D P H 1) = some (committedRoot p 1) := by
    change BinRawByteCollisionTargets.pred 2 (RawCutWordsFromView.frameFromView D (view (run40 D P H)) 2) = _
    rw [frame_eq40 D P H 2 (by omega),root1same]
    rw [OraclePortFrameShapesC6.ordinary D H _ _ 2 (by omega) (by omega) (by omega) b2 msg2,
      OraclePortFrameShapesC6.absorb_bytes,encoded2,BinRawByteCollisionTargets.pred_tail]
    change BinRawByteCollisionTargets.trailing
      (_ ++ [0,SelectedTranscriptParams.label 2] ++ RecordFrameCodec.frame 1 (bytes root1)) = some root1
    simpa only [RecordFrameCodec.frame,List.append_assoc] using
      BinRawByteCollisionTargets.trailing_frame
        (bytes (UnifiedSampler.stateOf SelectedTranscriptParams.params
          (LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H
            (input P H).statement (input P H).proof 2))) ++ [0,SelectedTranscriptParams.label 2] ++
          RecordFrameCodec.header 1 (bytes root1).length) root1
  obtain ⟨b30,c30,row30,bytes30⟩ := rows 30 (by omega) (by omega)
  obtain ⟨c30',at30⟩ := OraclePortReachedRootsC6.erased_index D P H 30 (by omega)
  have msg30 : LiteralTranscript.erase ((input P H).proof 30) = .payload b30 :=
    congrArg Prod.fst (Option.some.inj (at30.symm.trans row30))
  obtain ⟨payload,encoded30⟩ := OraclePortParsedRootsC6.folded_record p q
    (OraclePortReachedRunC6.reached D P H) data matching b30 c30 row30
  have root2same := OraclePortRootBytesC6.folded p payload (bytes30.symm.trans encoded30)
  have h2 : BinRawByteCollisionTargets.pred 3 (frames40 D P H 2) = some (committedRoot p 2) := by
    change BinRawByteCollisionTargets.pred 3 (RawCutWordsFromView.frameFromView D (view (run40 D P H)) 30) = _
    rw [frame_eq40 D P H 30 (by omega),root2same]
    rw [OraclePortFrameShapesC6.ordinary D H _ _ 30 (by omega) (by omega) (by omega) b30 msg30,
      OraclePortFrameShapesC6.absorb_bytes,encoded30,BinRawByteCollisionTargets.pred_middle]
    let state := UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H
        (input P H).statement (input P H).proof 30))
    let tail := SelectedFieldSequenceCodec.encodeWide payload.2
    let pre := bytes state ++ [0,SelectedTranscriptParams.label 30] ++
      PublicInitFrame.lengthBytes (bytes payload.1 ++ tail).length
    have prelen : pre.length = 38 := by
      simp only [pre,List.length_append,bytes_length,List.length_cons,List.length_nil,PublicInitFrame.lengthBytes_length]
    have encode : OpeningRecordCodec.encode payload =
        LengthFrameCodec.frame (bytes payload.1 ++ SelectedFieldSequenceCodec.encodeWide payload.2) := by
      cases payload
      rfl
    simpa only [encode,LengthFrameCodec.frame,pre,tail,state,AspisR33.Run.input,List.append_assoc] using
      BinRawByteCollisionTargets.fixed_frame 38 pre payload.1 tail prelen
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
#print axioms decision_receiptAligned
#print axioms decision_parserAligned
#print axioms item29_parserAligned
#print axioms childrenNode_parserAligned
#print axioms parsed_matching_targets
end AspisRR.Round334
end
