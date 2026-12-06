import AspisRR340Sum

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round340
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

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326
open AspisRR.Round98

open AspisRR.Round331

open AspisRR.Round334

open AspisRR.Round111 AspisRR.Round103
attribute [local irreducible] buildState
theorem matching_root_parser (D : LiteralByteProtocol.Decoder) (P : Prover)
    (decision : Decision) (aligned : Round334.ReceiptAligned decision)
    (H : Bytes → State) (accepted : (eval H (HitMass.original D decision P)).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored
      (AspisR33.Run.reached40 D P H) = some p)
    (query : queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q)
    (c : State) (word : LiteralTranscript.C1Word) (b : Nat → SelectedTranscriptParams.Message)
    (initial : (AspisR33.Run.input P H).proof 0 = .initial c word)
    (payload : ∀ r, 0 < r → r ≤ 31 →
      LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload (b r))
    (kind : Fin 3) :
    inputRoot (buildAddress H (AspisR33.Run.input P H).statement c
      (fun r => (b r).val) (rootPhase kind.val)) = some (committedRoot p kind.val,kind.val) := by
  obtain ⟨p',q',data,parsed',query',matching⟩ := aligned D P H accepted
  have samep : p' = p := Option.some.inj (parsed'.symm.trans parsed)
  have sameq : q' = q := Option.some.inj (query'.symm.trans query)
  subst p'
  subst q'
  have target := Round334.parsed_matching_targets D P H p q data parsed matching kind
  rw [← canonical_root_frame D P H c word b initial payload kind] at target
  fin_cases kind
  · change BinRawByteCollisionTargets.pred 2 (Fixed.semanticStartAddress _ c) = some (committedRoot p 0) at target
    have actual : BinRawByteCollisionTargets.pred 2 (Fixed.semanticStartAddress (AspisR33.Run.input P H).statement c) = some c := by
      simp only [Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
        BinRawByteCollisionTargets.pred_tail,BinRawByteCollisionTargets.trailing_frame]
    have same := Option.some.inj (actual.symm.trans target)
    simpa only [rootPhase,ite_true,buildAddress,same] using initial_root (AspisR33.Run.input P H).statement c
  · change BinRawByteCollisionTargets.pred 2
      (buildAddress H (AspisR33.Run.input P H).statement c (fun r => (b r).val) 5) = _ at target
    rw [buildAddress] at target
    rw [(semantic_input _ c _ _ 2 (by omega) (by omega)).1] at target
    change inputRoot (buildAddress H (AspisR33.Run.input P H).statement c (fun r => (b r).val) 5) = _
    rw [buildAddress]
    rw [(semantic_input _ c _ _ 2 (by omega) (by omega)).1]
    exact row_target _ _ _ 0 target
  · change BinRawByteCollisionTargets.pred 3
      (buildAddress H (AspisR33.Run.input P H).statement c (fun r => (b r).val) 62) = _ at target
    rw [buildAddress] at target
    rw [(opening_input _ c _ _ 30 (by omega) (by omega)).1] at target
    change inputRoot (buildAddress H (AspisR33.Run.input P H).statement c (fun r => (b r).val) 62) = _
    rw [buildAddress]
    rw [(opening_input _ c _ _ 30 (by omega) (by omega)).1]
    exact row_target _ _ _ 1 target

theorem parsed_decoder_at (D : LiteralByteProtocol.Decoder) (P : Prover)
    (decision : Decision) (aligned : Round334.ReceiptAligned decision)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D decision P)).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored
      (AspisR33.Run.reached40 D P H) = some p)
    (query : queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q)
    (budget : firstReads emptyTable (eval H (HitMass.original D decision P)).1 ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q ((eval H (HitMass.original D decision P)).1,()))
    (d : Nat) (hd : d < 8)
    (pre tail : List (Bytes × State)) (value : State)
    (cut : (eval H (HitMass.original D decision P)).1 = pre ++
      (actualQueryInput D H (AspisR33.Run.input P H) d,value)::tail) :
    ∀ kind : Fin 3,
      decodeRootAt pre (actualQueryInput D H (AspisR33.Run.input P H) d) d kind.val =
        some (committedRoot p kind.val) ∧
      ∃ frame answer, (frame,answer) ∈ pre ∧
        inputRoot frame = some (committedRoot p kind.val,kind.val) := by
  obtain ⟨c,word,b,initial,payload,recorded⟩ := Round327.parsed_prefix D decision P H p parsed
  have operand : actualQueryInput D H (AspisR33.Run.input P H) d =
      Fixed.challengeInput (buildState H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d)) := by
    have same : queryPayload (AspisR33.Run.input P H).proof = b 31 := by
      simp only [queryPayload,payload 31 (by omega) (by omega)]
    unfold actualQueryInput
    rw [same,query_state_build D H _ _ c word b initial payload d (by omega)]
  have consistent : ∀ av ∈ (eval H (HitMass.original D decision P)).1, av.2 = H av.1 :=
    FS.eval_consistent H _
  have prefixRecorded : BuildRecorded H pre (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d) := by
    apply recorded_prefix H iv Q _ pre tail _ value cut consistent budget noCollision
      (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d) (by
        apply canonical_recorded_queries D H _ _ c word b _ initial payload _ d (by omega)
        exact fun r hr av mem => Round327.row_inclusion D decision P H r (by omega) av mem)
    refine ⟨4,?_⟩
    rw [operand,BinRawByteCollisionTargets.pred_prefix]
    apply BinRawByteCollisionTargets.prefix_of_take
    simp [Fixed.challengeInput,List.take_append,bytes_length]
  have sub : ∀ av ∈ pre, av ∈ (eval H (HitMass.original D decision P)).1 := by
    intro av mem
    rw [cut]
    exact List.mem_append_left _ mem
  have injective := prefix_injective H iv Q _ pre sub consistent budget noCollision
  have consistentPre : ∀ av ∈ pre, av.2 = H av.1 := fun av mem => consistent av (sub av mem)
  intro kind
  have phase : rootPhase kind.val ≤ 64+d := by
    unfold rootPhase
    split_ifs <;> omega
  have frame := matching_root_parser D P decision aligned H accepted p q parsed query c word b initial payload kind
  refine ⟨?_,?_⟩
  · rw [operand]
    have leading : BinRawByteCollisionTargets.fixed 0
        (Fixed.challengeInput (buildState H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d))) =
          some (buildState H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d)) := by
      apply BinRawByteCollisionTargets.prefix_of_take
      simp [Fixed.challengeInput,List.take_append,bytes_length]
    rw [decodeRootAt,leading]
    change (traceBack pre (64+d-rootPhase kind.val) (64+d)
      (buildState H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d))).bind _ = _
    rw [traceBack_build H pre _ c _ consistentPre injective (64+d-rootPhase kind.val)
      (64+d) (by omega) prefixRecorded,Nat.sub_sub_self phase]
    change (inputRoot (buildAddress H (AspisR33.Run.input P H).statement c
      (fun r => (b r).val) (rootPhase kind.val))).bind _ = _
    rw [frame]
    simp
  · have recovered : BuildRecorded H pre (AspisR33.Run.input P H).statement c (fun r => (b r).val)
        (rootPhase kind.val) := by
      intro av mem
      apply prefixRecorded av
      have monotone : ∀ m n, m ≤ n → ∀ av ∈ buildLog H (AspisR33.Run.input P H).statement c
          (fun r => (b r).val) m, av ∈ buildLog H (AspisR33.Run.input P H).statement c (fun r => (b r).val) n := by
        intro m n le
        induction n with
        | zero =>
          have eq : m = 0 := by omega
          subst m
          exact fun av mem => mem
        | succ n ih =>
          by_cases eq : m = n+1
          · subst m; exact fun av mem => mem
          · exact fun av mem => List.mem_append_left _ (ih (by omega) av mem)
      exact monotone _ (64+d) phase av mem
    exact ⟨_,_,recovered _ (buildAddress_mem H _ c _ _),frame⟩

theorem parsed_opening_scanner (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (query : queries (take33 (reached40 D P H)) = some q)
    (budget : firstReads emptyTable (eval H (HitMass.original D decision P)).1 ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q
      ((eval H (HitMass.original D decision P)).1,()))
    (d : Nat) (hd : d < 8) (pre tail : List (Bytes × State)) (value : State)
    (cut : (eval H (HitMass.original D decision P)).1 = pre ++
      (actualQueryInput D H (input P H) d,value)::tail) :
    ∀ S : Finset (Fin 262144), Round96.rawChoice q ⊆ S →
      ∃ (x : Public) (a : Bytes) (states : Nat → State),
        Round84.Frame x .opening a ∧ (a,states 0) ∈ pre ∧
        (∀ j, j < d → (Fixed.advanceInput (states j),states (j+1)) ∈ pre) ∧
        actualQueryInput D H (input P H) d = Fixed.challengeInput (states d) ∧
        Round111.ScannerInside H (states 0) S := by
  intro S covered
  obtain ⟨c,word,b,initial,payload,recorded⟩ := Round327.parsed_prefix D decision P H p parsed
  have operand : actualQueryInput D H (AspisR33.Run.input P H) d =
      Fixed.challengeInput (buildState H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d)) := by
    have same : queryPayload (AspisR33.Run.input P H).proof = b 31 := by
      simp only [queryPayload,payload 31 (by omega) (by omega)]
    unfold actualQueryInput
    rw [same,query_state_build D H _ _ c word b initial payload d (by omega)]
  have consistent : ∀ av ∈ (eval H (HitMass.original D decision P)).1, av.2 = H av.1 :=
    FS.eval_consistent H _
  have prefixRecorded : BuildRecorded H pre (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d) := by
    apply recorded_prefix H iv Q _ pre tail _ value cut consistent budget noCollision
      (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d) (by
        apply canonical_recorded_queries D H _ _ c word b _ initial payload _ d (by omega)
        exact fun r hr av mem => Round327.row_inclusion D decision P H r (by omega) av mem)
    refine ⟨4,?_⟩
    rw [operand,BinRawByteCollisionTargets.pred_prefix]
    apply BinRawByteCollisionTargets.prefix_of_take
    simp [Fixed.challengeInput,List.take_append,bytes_length]
  let x := (AspisR33.Run.input P H).statement
  let pay := fun r => (b r).val
  have phase (n : Nat) (bound : n ≤ d) :
      (buildAddress H x c pay (64+n),buildState H x c pay (64+n)) ∈ pre :=
    Round110.recorded_le H pre x c pay (64+n) (64+d) (by omega) prefixRecorded _
      (buildAddress_mem H x c pay (64+n))
  have aligned := (AspisOneTx.parsedS _ _ p parsed).2.2.1
  rw [AspisR33.Run.reached_take33] at aligned
  obtain ⟨_,_,_,_,rows⟩ := aligned
  obtain ⟨msg,challenge,row,wire⟩ := rows 31 (by omega) (by omega)
  obtain ⟨c',atRow⟩ := OraclePortReachedRootsC6.erased_index D P H 31 (by omega)
  have eqMsg := congrArg Prod.fst (Option.some.inj (atRow.symm.trans row))
  rw [payload 31 (by omega) (by omega)] at eqMsg
  have msgEq := TranscriptView.Message.payload.inj eqMsg
  have payEq : (b 31).val = framed (slice p.wire 8007 2048) := by
    rw [msgEq,wire]
    rfl
  have wireLen := AspisOneTx.parsedSummed_length _ _ (AspisOneTx.parsedS _ _ p parsed).1
  have rawLen : (slice p.wire 8007 2048).length = 2048 := by
    simp only [slice,List.length_take,List.length_drop]
    omega
  have absorb : buildAddress H x c pay 64 =
      RawTranscriptFrameBytes.absorb (buildState H x c pay 63) 31 (b 31).val := by
    rw [buildAddress]
    rfl
  have encoding : le32 2048 = RawTranscriptFrameBytes.lengthBytes 2048 := by rfl
  have frame : Round84.Frame x .opening (buildAddress H x c pay 64) := by
    rw [absorb,payEq]
    simpa only [framed,rawLen,encoding] using
      Round87.opening_framed x (buildState H x c pay 63) 31 2048 _ rfl rawLen
  refine ⟨x,buildAddress H x c pay 64,
    (fun n => buildState H x c pay (64+n)),frame,phase 0 (by omega),?_,operand,?_⟩
  · intro n hn
    have edge := phase (n+1) (by omega)
    have addr : buildAddress H x c pay (64+(n+1)) =
        Fixed.advanceInput (buildState H x c pay (64+n)) := by
      rw [show 64+(n+1) = (64+n)+1 by omega,buildAddress]
      exact query_advance x c _ pay _ (by omega) (by omega)
    rw [addr] at edge
    exact edge

  · have scanned := accepted_scanner D P H q query (b 31) (payload 31 (by omega) (by omega))
    have start := query_state_build D H (AspisR33.Run.input P H).statement
      (AspisR33.Run.input P H).proof c word b initial payload 0 (by omega)
    rw [start] at scanned
    exact scanner_inside H _ q S scanned covered


#print axioms matching_root_parser
#print axioms parsed_decoder_at
#print axioms parsed_opening_scanner
end AspisRR.Round340
end
