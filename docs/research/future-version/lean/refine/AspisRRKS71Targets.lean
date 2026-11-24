import AspisRRKS71FramesR33
import AspisRRKS22Details

/-! Commitment-frame predictions for a parameterised decision. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKS71
open AspisRR.RoundKS14 AspisR33 AspisR33.Run AspisR33.Checked
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx
open AspisAcceptance (AspisChecks)

section roots
attribute [local irreducible] LiteralByteProtocol.protocol LiteralByteSampler.samp

abbrev frames40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (k : Fin 3) : Bytes :=
  RawCutWordsFromView.frameFromView D (view (AspisRR.RoundKS71R33.run40 node D P H)) (OraclePortReachedRootsC6.frameRow k)

theorem node_targets40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (AspisRR.RoundKS71R33.run40 node D P H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (query : queries (take33 (reached40 D P H)) = some q) :
    ∀ k : Fin 3, BinRawByteCollisionTargets.pred (OraclePortReachedRootsC6.selectors k)
      (frames40 node D P H k) = some (committedRoot p k.val) := by
  obtain ⟨p',q',i,hp,hq,_,input',checked⟩ := AspisRR.RoundKS22.accepted_details node D P H ha
  have psame : p' = p := Option.some.inj (hp.symm.trans parsed)
  have qsame : q' = q := Option.some.inj (hq.symm.trans query)
  subst p'; subst q'
  have matching : LiteralMatchingData.read (OraclePortStoredDecisionDraftC4.typedRows p q
      (OraclePortReachedRunC6.reached D P H)) = some i.data := by
    rw [← reached_take33, ← typedRows_take]
    unfold verifySR33 at checked
    split at checked
    · simp at checked
    · rename_i data hd
      simp only [decide_eq_true_eq] at checked
      rw [hd, checked.1]
  have aligned := (parsedS _ _ p parsed).2.2.1
  rw [reached_take33] at aligned
  obtain ⟨_,_,_,⟨root0,c0,row0,bytes0⟩,rows⟩ := aligned
  obtain ⟨c0',at0⟩ := OraclePortReachedRootsC6.erased_index D P H 0 (by decide)
  have msg0 : LiteralTranscript.erase ((input P H).proof 0) = .initial root0 :=
    congrArg Prod.fst (Option.some.inj (at0.symm.trans row0))
  have root0same := OraclePortRootBytesC6.initial p root0 bytes0.symm
  have h0 : BinRawByteCollisionTargets.pred 2 (frames40 node D P H 0) = some (committedRoot p 0) := by
    change BinRawByteCollisionTargets.pred 2 (RawCutWordsFromView.frameFromView D (view (AspisRR.RoundKS71R33.run40 node D P H)) 0) = _
    rw [AspisRR.RoundKS71R33.frame_eq40 node D P H 0 (by decide),root0same]
    exact OraclePortFrameShapesC6.initial_target D H _ _ root0 msg0
  obtain ⟨b2,c2,row2,bytes2⟩ := rows 2 (by decide) (by decide)
  obtain ⟨c2',at2⟩ := OraclePortReachedRootsC6.erased_index D P H 2 (by decide)
  have msg2 : LiteralTranscript.erase ((input P H).proof 2) = .payload b2 :=
    congrArg Prod.fst (Option.some.inj (at2.symm.trans row2))
  obtain ⟨root1,encoded2⟩ := OraclePortParsedRootsC6.c2_record p q
    (OraclePortReachedRunC6.reached D P H) i.data matching b2 c2 row2
  have record2 : p.semantic[2]?.getD [] = b2.val := by
    simpa only [rowBytes,show (2:Nat) < 27 by decide,ite_true] using bytes2.symm
  have root1same := OraclePortRootBytesC6.second p root1 (record2.trans encoded2)
  have h1 : BinRawByteCollisionTargets.pred 2 (frames40 node D P H 1) = some (committedRoot p 1) := by
    change BinRawByteCollisionTargets.pred 2 (RawCutWordsFromView.frameFromView D (view (AspisRR.RoundKS71R33.run40 node D P H)) 2) = _
    rw [AspisRR.RoundKS71R33.frame_eq40 node D P H 2 (by decide),root1same]
    rw [OraclePortFrameShapesC6.ordinary D H _ _ 2 (by decide) (by decide) (by decide) b2 msg2,
      OraclePortFrameShapesC6.absorb_bytes,encoded2,BinRawByteCollisionTargets.pred_tail]
    change BinRawByteCollisionTargets.trailing
      (_ ++ [0,SelectedTranscriptParams.label 2] ++ RecordFrameCodec.frame 1 (bytes root1)) = some root1
    simpa only [RecordFrameCodec.frame,List.append_assoc] using
      BinRawByteCollisionTargets.trailing_frame
        (bytes (UnifiedSampler.stateOf SelectedTranscriptParams.params
          (LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H
            (input P H).statement (input P H).proof 2))) ++ [0,SelectedTranscriptParams.label 2] ++
          RecordFrameCodec.header 1 (bytes root1).length) root1
  obtain ⟨b30,c30,row30,bytes30⟩ := rows 30 (by decide) (by decide)
  obtain ⟨c30',at30⟩ := OraclePortReachedRootsC6.erased_index D P H 30 (by decide)
  have msg30 : LiteralTranscript.erase ((input P H).proof 30) = .payload b30 :=
    congrArg Prod.fst (Option.some.inj (at30.symm.trans row30))
  obtain ⟨payload,encoded30⟩ := OraclePortParsedRootsC6.folded_record p q
    (OraclePortReachedRunC6.reached D P H) i.data matching b30 c30 row30
  have root2same := OraclePortRootBytesC6.folded p payload (bytes30.symm.trans encoded30)
  have h2 : BinRawByteCollisionTargets.pred 3 (frames40 node D P H 2) = some (committedRoot p 2) := by
    change BinRawByteCollisionTargets.pred 3 (RawCutWordsFromView.frameFromView D (view (AspisRR.RoundKS71R33.run40 node D P H)) 30) = _
    rw [AspisRR.RoundKS71R33.frame_eq40 node D P H 30 (by decide),root2same]
    rw [OraclePortFrameShapesC6.ordinary D H _ _ 30 (by decide) (by decide) (by decide) b30 msg30,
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
end roots
#print axioms node_targets40
end AspisRR.RoundKS71
end
