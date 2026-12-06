import AspisRRKSP4QueryOrder

/-! The actual query frame precedes row 32 at first occurrence. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSP4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open AspisRR.RoundKS115 (frame rowPrefix)
attribute [local irreducible] HitMass.original AspisRR.RoundKS14.decision

theorem row31_before32 (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D P H 31) (frame D P H 32) := by
  have valid := AspisRR.RoundKS115.accepted_messages D P H ha 31 (by omega)
  cases msg : LiteralTranscript.erase ((input P H).proof 31) with
  | initial root => rw [msg] at valid; exact False.elim valid
  | payload m =>
    have sampler : chainR33 (pr D) (input P H).stored H (input P H).statement
        (input P H).proof 31 =
        ProgramSamplerMap.map Addr.toBytes (UnifiedSampler.samp SelectedTranscriptParams.params
          (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) 31
          (LiteralTranscript.erasePrefix (rowPrefix D P H 31)) (.payload m)) := by
      rw [chain_first33 D (AspisRows40.Protocol.protocol D).extract _ H _ _ 31 (by omega)]
      change ProgramSamplerMap.map Addr.toBytes (LiteralTranscript.samp 31 _ _) = _
      unfold LiteralTranscript.samp
      change ProgramSamplerMap.map Addr.toBytes (UnifiedSampler.samp _ _ 31
        (LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D
          (AspisRows40.Protocol.protocol D).extract).transcript H (input P H).statement
            (input P H).proof 31)) (LiteralTranscript.erase ((input P H).proof 31))) = _
      rw [msg, LiteralByteProtocol.transcript_eq]
      simp only [rowPrefix, LiteralByteProtocol.transcript_eq]
    have first : frame D P H 31 = (UnifiedSampler.absorb SelectedTranscriptParams.params 31
        (LiteralTranscript.erasePrefix (rowPrefix D P H 31)) m).toBytes := by
      unfold frame
      rw [AspisRR.RoundKS71R33.frame_eq40 separatedNode D P H 31 (by omega)]
      unfold RawCutWordsFromView.frame
      change (firstCell (ProgramSamplerMap.map Addr.toBytes (LiteralTranscript.samp 31
        (rowPrefix D P H 31) ((input P H).proof 31)))).getD [] = _
      unfold LiteralTranscript.samp
      rw [msg, UnifiedSampler.row_query]
      rfl
    have next := AspisRR.RoundKS115.actual_entry_target D P H ha 32 (by omega) (by omega)
    have state : UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix (rowPrefix D P H 32)) =
        (eval H (chainR33 (pr D) (input P H).stored H (input P H).statement
          (input P H).proof 31).toProgram).2.2 := by
      change UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix ((rowPrefix D P H 31).ext ((input P H).proof 31)
          (eval H (chainR33 (pr D) (input P H).stored H (input P H).statement
            (input P H).proof 31).toProgram).2)) = _
      rw [LiteralTranscript.erasePrefix_ext, UnifiedSampler.stateOf_ext]
    rw [state, sampler] at next
    have reads := AspisRR.RoundKS114.accepted_path_and_transcript_reads D P H ha
    rw [first]
    apply query_before_next SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) H _ iv Q
      (FS.eval_consistent H _) budget clean _ m (frame D P H 32) _ (reads.1 32 (by omega)) next
    intro x hx
    apply reads.2.1 31 (by omega) x
    rw [sampler]
    exact hx

#print axioms row31_before32
end AspisRR.RoundKSP4
end
