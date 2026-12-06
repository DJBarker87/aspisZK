import AspisRRKS115Order
import AspisRRKS112QueryLayout

/-! The sampler exits identified in the actual accepted chain logs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKS117
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14


open AspisRR.RoundKS115

theorem prefix_before (iv : State) (H : Bytes → State)
    (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr)
    (a b : Bytes) (ha : Read tr a) (hb : Read tr b)
    (target : AspisRR.RoundKS60.nodeCTarget 4 b = some (H a)) : Before tr a b :=
  AllAddressCollisionTrace.parsed_target_after iv AspisRR.RoundKS60.nodeCTarget
    H tr Q consistent budget clean 4 a b ha hb target

/-- Query continuation selects a recorded advance, including on sampler error. -/
theorem query_endpoint_before {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (H : Bytes → State) (iv : State) (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr)
    (a b : Bytes) (ra : Read tr a) (rb : Read tr b)
    (reads : ∀ j, j < 8 → Read tr
      (advanceA p (QuerySampler.state p (fun x => H x.toBytes) (H a) j)).toBytes)
    (target : AspisRR.RoundKS60.nodeCTarget 4 b = some
      (QueryFirstRead.result p (fun x => H x.toBytes)
        (QuerySampler.state p (fun x => H x.toBytes) (H a))).2) :
    Before tr a b := by
  let s := QuerySampler.state p (fun x => H x.toBytes) (H a)
  have advanceOrder : ∀ j, j < 8 → Before tr a (advanceA p (s j)).toBytes := by
    intro j hj
    induction j with
    | zero =>
      exact prefix_before iv H tr Q consistent budget clean _ _ ra (reads 0 (by omega))
          (AspisRR.RoundKS112.advance_target p (H a))
    | succ j ih =>
      exact before_trans tr (ih (by omega))
        (prefix_before iv H tr Q consistent budget clean _ _ (reads j (by omega))
          (reads (j+1) hj) (AspisRR.RoundKS112.query_advance_target p _ (H a) j))
  have hm : (QueryFirstRead.result p (fun x => H x.toBytes) s).2 ∈ QueryStateList.advances s 8 :=
    QueryContinuation.eight_pair_continuation (QueryStateList.blocks p (fun x => H x.toBytes) s 8)
      (QueryStateList.advances s 8) (s 0) (by simp [QueryStateList.blocks])
      (by simp [QueryStateList.advances])
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp hm
  have hj8 := List.mem_range.mp hj
  apply before_trans tr (advanceOrder j hj8)
  apply prefix_before iv H tr Q consistent budget clean _ _ (reads j hj8) rb
  rw [← eq] at target
  exact target

private theorem mapped_eval {Cv : Type} {L : Nat} (H : Bytes → State)
    (s : Sampler (Addr L) State (TranscriptView.Challenge Cv)) :
    eval H (ProgramSamplerMap.map Addr.toBytes s).toProgram =
      mapView Addr.toBytes (eval (fun a => H a.toBytes) s.toProgram) := by
  unfold ProgramSamplerMap.map
  rw [ProgramSamplerMap.toProgram_fromProgram]
  exact eval_rename _ _ _

theorem query_before_rho (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D P H 31) (frame D P H 32) := by
  have valid := accepted_messages D P H ha 31 (by omega)
  cases msg : LiteralTranscript.erase ((input P H).proof 31) with
  | initial root => rw [msg] at valid; cases valid
  | payload m =>
    let p := SelectedTranscriptParams.params
    let a := UnifiedSampler.absorb p 31 (LiteralTranscript.erasePrefix (rowPrefix D P H 31)) m
    have sampler : LiteralByteSampler.samp 31 (rowPrefix D P H 31) ((input P H).proof 31) =
        ProgramSamplerMap.map Addr.toBytes (QuerySamplerBridge.sampler p a (UnifiedSampler.liftQuery (Cv := AspisWideTower.WideExact))) := by
      change ProgramSamplerMap.map Addr.toBytes (UnifiedSampler.samp _ _ _ _ _) = _
      rw [msg, UnifiedSampler.row_query]
    have entry : frame D P H 31 = a.toBytes := by
      unfold AspisRR.RoundKS115.frame
      rw [AspisRR.RoundKS71R33.frame_eq40 separatedNode D P H 31 (by omega)]
      change (firstCell (LiteralByteSampler.samp 31 (rowPrefix D P H 31) ((input P H).proof 31))).getD [] = _
      rw [sampler]
      rfl
    have reads := AspisRR.RoundKS114.accepted_path_and_transcript_reads D P H ha
    have pairs (j : Nat) (hj : j < 8) : Read
        (eval H (HitMass.original D (decision separatedNode) P)).1
        (advanceA p (QuerySampler.state p (fun x => H x.toBytes) (H a.toBytes) j)).toBytes := by
      apply AspisRR.RoundKS71R33.chain_reads40 separatedNode D P H 31 (by omega)
      change _ ∈ (eval H (LiteralByteSampler.samp 31 (rowPrefix D P H 31) ((input P H).proof 31)).toProgram).1.map Prod.fst
      rw [sampler, mapped_eval]
      have mem := (QuerySamplerBridge.reads_pairs p (fun x => H x.toBytes) a
        (UnifiedSampler.liftQuery (Cv := AspisWideTower.WideExact)) j hj).2
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp mem
      exact List.mem_map.mpr ⟨(q.1.toBytes,q.2), List.mem_map.mpr ⟨q,hq,rfl⟩,
        congrArg Addr.toBytes eq⟩
    have output : UnifiedSampler.stateOf p
        (LiteralTranscript.erasePrefix (rowPrefix D P H 32)) =
        (QueryFirstRead.result p (fun x => H x.toBytes)
          (QuerySampler.state p (fun x => H x.toBytes) (H a.toBytes))).2 := by
      change UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix
        ((rowPrefix D P H 31).ext ((input P H).proof 31)
          (eval H (LiteralByteSampler.samp 31 _ _).toProgram).2)) = _
      rw [LiteralTranscript.erasePrefix_ext, UnifiedSampler.stateOf_ext]
      change (eval H (LiteralByteSampler.samp 31 (rowPrefix D P H 31) ((input P H).proof 31)).toProgram).2.2 = _
      rw [sampler, mapped_eval]
      dsimp only [mapView]
      rw [QuerySamplerBridge.output]
      rfl
    rw [entry]
    apply query_endpoint_before p H iv _ Q (FS.eval_consistent H _) budget clean _ _
      (entry ▸ reads.1 31 (by omega)) (reads.1 32 (by omega)) pairs
    exact (actual_entry_target D P H ha 32 (by omega) (by omega)).trans (congrArg some output)

#print axioms prefix_before
#print axioms query_endpoint_before
#print axioms query_before_rho
end AspisRR.RoundKS117
end
