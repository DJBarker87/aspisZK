import AspisRR111Scanner
import AspisRR87SourceChain

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round111
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired Round77 Round98
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local irreducible] buildState
open Round110 (recorded_le)

/-- A selected chain is certified entirely by strict-prefix producers;
only its scanner output depends on the continuation oracle. -/
def ChainInside (H : Bytes → State) (log : List (Bytes × State))
    (address : Bytes) (d : Nat) (S : Finset (Fin 262144)) : Prop :=
  ∃ (x : Public) (a : Bytes) (k : Round84.Kind) (s : Nat → State),
    Round84.Frame x k a ∧ k ≠ .advance ∧ (a,s 0) ∈ log ∧
    (∀ n, n < d → (Fixed.advanceInput (s n),s (n+1)) ∈ log) ∧
    address = Fixed.challengeInput (s d) ∧ ScannerInside H (s 0) S

theorem accepted_prefix_scanner (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (AspisR33.Run.run40 D P H).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored
      (AspisR33.Run.reached40 D P H) = some p)
    (query : queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q)
    (budget : firstReads emptyTable (AspisR33.Run.run40 D P H).1 ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q ((AspisR33.Run.run40 D P H).1,()))
    (d : Nat) (hd : d < 8)
    (pre tail : List (Bytes × State)) (value : State)
    (cut : (AspisR33.Run.run40 D P H).1 = pre ++
      (actualQueryInput D H (AspisR33.Run.input P H) d,value)::tail) :
    ∀ S : Finset (Fin 262144), Round96.rawChoice q ⊆ S →
    ChainInside H pre (actualQueryInput D H (AspisR33.Run.input P H) d) d S := by
  intro S covered
  obtain ⟨c,word,b,initial,payload,recorded⟩ := accepted_prefix D P H accepted
  have operand : actualQueryInput D H (AspisR33.Run.input P H) d =
      Fixed.challengeInput (buildState H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d)) := by
    have same : queryPayload (AspisR33.Run.input P H).proof = b 31 := by
      simp only [queryPayload,payload 31 (by omega) (by omega)]
    unfold actualQueryInput
    rw [same,query_state_build D H _ _ c word b initial payload d (by omega)]
  have consistent : ∀ av ∈ (AspisR33.Run.run40 D P H).1, av.2 = H av.1 :=
    AspisR33.Run.consistent40 D P H
  have prefixRecorded : BuildRecorded H pre (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d) := by
    apply recorded_prefix H iv Q _ pre tail _ value cut consistent budget noCollision
      (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d) (by
        apply canonical_recorded_queries D H _ _ c word b _ initial payload _ d (by omega)
        exact fun r hr av mem => actual_row_inclusion D P H r (by omega) av mem)
    refine ⟨4,?_⟩
    rw [operand,BinRawByteCollisionTargets.pred_prefix]
    apply BinRawByteCollisionTargets.prefix_of_take
    simp [Fixed.challengeInput,List.take_append,bytes_length]
  let x := (AspisR33.Run.input P H).statement
  let pay := fun r => (b r).val
  have phase (n : Nat) (bound : n ≤ d) :
      (buildAddress H x c pay (64+n),buildState H x c pay (64+n)) ∈ pre :=
    recorded_le H pre x c pay (64+n) (64+d) (by omega) prefixRecorded _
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
  refine ⟨x,buildAddress H x c pay 64,.opening,
    (fun n => buildState H x c pay (64+n)),frame,(by intro h; cases h),phase 0 (by omega),?_,operand,?_⟩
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

#print axioms accepted_prefix_scanner
end AspisRR.Round111
end
