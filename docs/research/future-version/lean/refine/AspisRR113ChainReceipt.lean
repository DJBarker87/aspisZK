import AspisRR111Inclusion

/-! Full actual Q22 receipts and symbolic scanner transport. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round113
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired Round77 Round98 Round102 Round110 Round111
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local irreducible] buildState

/-- Only the eight symbolic blocks are transported; no concrete scanner is reduced. -/
theorem scanner_raw (H : Bytes → State) (a : Bytes) (S : Finset (Fin 262144))
    (inside : ScannerInside H (H a) S) :
    RawScannerInside S (fun i => H (Fixed.challengeInput (chainState H a i.val))) := by
  have states : ∀ n, QuerySampler.state SelectedTranscriptParams.params
      (fun b => H b.toBytes) (H a) n = chainState H a n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [QuerySampler.state,chainState,ih,advanceA,Addr.toBytes_ofBytes]
  obtain ⟨xs,scan,covered⟩ := inside
  refine ⟨xs,?_,covered⟩
  unfold scanner QueryFirstRead.result at scan
  rw [scanOut_first] at scan
  · have blocks : QueryStateList.blocks SelectedTranscriptParams.params (fun b => H b.toBytes)
        (QuerySampler.state SelectedTranscriptParams.params (fun b => H b.toBytes) (H a)) 8 =
        List.ofFn (fun i : Fin 8 => H (Fixed.challengeInput (chainState H a i.val))) := by
      simp only [QueryStateList.blocks,List.ofFn_eq_map,states,squeezeA,Addr.toBytes_ofBytes]
      rfl
    rwa [blocks] at scan
  · simp only [QueryStateList.advances,List.length_map,List.length_range,le_refl]

/-- Acceptance logs all eight squeezes and all seven inter-block advances,
including those after the bounded scanner has already succeeded. -/
theorem accepted_logged_chain (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (accepted : (AspisR33.Run.run40 D P H).2.2 = true) :
    ∃ (x : Public) (a : Bytes), Round84.Frame x .opening a ∧
      ChainReceipt a (fun i => chainState H a i.val)
        (fun i => H (Fixed.challengeInput (chainState H a i.val)))
        ((AspisR33.Run.run40 D P H).1,()) ∧
      ∀ i : Fin 8, actualQueryInput D H (AspisR33.Run.input P H) i.val =
        Fixed.challengeInput (chainState H a i.val) := by
  obtain ⟨c,word,b,initial,payload,recorded⟩ := accepted_prefix D P H accepted
  let x := (AspisR33.Run.input P H).statement
  let pay := fun r => (b r).val
  let a := buildAddress H x c pay 64
  have start : H a = buildState H x c pay 64 := buildAddress_state H x c pay 64
  have states : ∀ n, n ≤ 7 → queryState D H x (AspisR33.Run.input P H).proof (b 31) n =
      chainState H a n := by
    intro n
    induction n with
    | zero => intro _; rw [query_state_build D H _ _ c word b initial payload 0 (by omega)]; exact start.symm
    | succ n ih =>
      intro hn
      change H ((advanceA _ (queryState D H x (AspisR33.Run.input P H).proof (b 31) n)).toBytes) = _
      rw [advanceA,Addr.toBytes_ofBytes,ih (by omega)]
      rfl
  obtain ⟨_,_,p,q,ii,hp,hq,_,_,_⟩ := AspisR33.accepted_detailsSR33 _ _ _ H
    (AspisR33.Run.accepted40 D P H accepted)
  have aligned := (AspisOneTx.parsedS _ _ p hp).2.2.1
  rw [AspisR33.Run.reached_take33] at aligned
  obtain ⟨_,_,_,_,rows⟩ := aligned
  obtain ⟨msg,challenge,row,wire⟩ := rows 31 (by omega) (by omega)
  obtain ⟨c',atRow⟩ := OraclePortReachedRootsC6.erased_index D P H 31 (by omega)
  have eqMsg := congrArg Prod.fst (Option.some.inj (atRow.symm.trans row))
  rw [payload 31 (by omega) (by omega)] at eqMsg
  have payEq : (b 31).val = framed (slice p.wire 8007 2048) := by
    rw [TranscriptView.Message.payload.inj eqMsg,wire]
    rfl
  have wireLen := AspisOneTx.parsedSummed_length _ _ (AspisOneTx.parsedS _ _ p hp).1
  have rawLen : (slice p.wire 8007 2048).length = 2048 := by
    simp only [slice,List.length_take,List.length_drop]
    omega
  have absorb : a = RawTranscriptFrameBytes.absorb (buildState H x c pay 63) 31 (b 31).val := by
    rw [show a = buildAddress H x c pay 64 from rfl,buildAddress]
    rfl
  have frame : Round84.Frame x .opening a := by
    rw [absorb,payEq]
    simpa only [framed,rawLen,show le32 2048 = RawTranscriptFrameBytes.lengthBytes 2048 from rfl] using
      Round87.opening_framed x (buildState H x c pay 63) 31 2048 _ rfl rawLen
  refine ⟨x,a,frame,⟨?_,?_,?_⟩,?_⟩
  · simpa only [chainState,start] using recorded _ (buildAddress_mem H x c pay 64)
  · intro i
    have read := actual_row_inclusion D P H 31 (by omega) _
      (query_advance_read D H x (AspisR33.Run.input P H).proof (b 31)
        (payload 31 (by omega) (by omega)) i.val (by omega))
    dsimp only at read
    rw [states _ (by omega)] at read
    exact read
  · intro i
    have read := actual_row_inclusion D P H 31 (by omega) _
      (query_squeeze_read D H x (AspisR33.Run.input P H).proof (b 31)
        (payload 31 (by omega) (by omega)) i.val i.isLt)
    dsimp only at read
    rwa [states _ (by omega)] at read
  · intro i
    have same : queryPayload (AspisR33.Run.input P H).proof = b 31 := by
      simp only [queryPayload,payload 31 (by omega) (by omega)]
    unfold actualQueryInput
    rw [same,states _ (by omega)]

#print axioms scanner_raw
#print axioms accepted_logged_chain
end AspisRR.Round113
end
