import AspisRR110PrefixSelector
import AspisRR87SourceChain

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round110
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired Round77 Round98
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local irreducible] buildState

/-- Monotonicity of the symbolic producer inventory, independent of values. -/
theorem recorded_le (H : Bytes → State) (log : List (Bytes × State))
    (x : Public) (c : State) (p : Nat → Bytes) (m n : Nat) (le : m ≤ n)
    (rec : BuildRecorded H log x c p n) : BuildRecorded H log x c p m := by
  induction n with
  | zero =>
    have eq : m = 0 := by omega
    subst m
    exact rec
  | succ n ih =>
    by_cases eq : m = n+1
    · subst m; exact rec
    · exact ih (by omega) (recorded_previous H log x c p n rec)

/-- Every producer of an accepted query coordinate is in its strict prefix.
The frame width is recovered from the accepted parser, not a new premise. -/
theorem accepted_prefix_chain (D : LiteralByteProtocol.Decoder) (P : Prover)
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
    PrefixChain pre (actualQueryInput D H (AspisR33.Run.input P H) d) d := by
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
    (fun n => buildState H x c pay (64+n)),frame,(by intro h; cases h),phase 0 (by omega),?_,operand⟩
  intro n hn
  have edge := phase (n+1) (by omega)
  have addr : buildAddress H x c pay (64+(n+1)) =
      Fixed.advanceInput (buildState H x c pay (64+n)) := by
    rw [show 64+(n+1) = (64+n)+1 by omega,buildAddress]
    exact query_advance x c _ pay _ (by omega) (by omega)
  rw [addr] at edge
  exact edge

#print axioms recorded_le
#print axioms accepted_prefix_chain
end AspisRR.Round110
end
