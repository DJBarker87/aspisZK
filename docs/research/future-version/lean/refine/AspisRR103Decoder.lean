import AspisRR98AcceptedFrames

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round103
open Round98
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired Round77
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local irreducible] buildState

/-- At ANY occurrence of ANY of the eight Q22 inputs, including its first definition,
the committed roots of this same accepted proof are decoded from the strict
pre-answer log. No selection, publication or parser agreement is a premise. -/
def decodeRootAt (log : List (Bytes × State)) (a : Bytes) (d kind : Nat) : Option State := do
  let s ← BinRawByteCollisionTargets.fixed 0 a
  let frame ← traceBack log (64+d-rootPhase kind) (64+d) s
  let (root,k) ← inputRoot frame
  if k = kind then some root else none

theorem accepted_decoder_at (D : LiteralByteProtocol.Decoder) (P : Prover)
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
    ∀ kind : Fin 3,
      decodeRootAt pre (actualQueryInput D H (AspisR33.Run.input P H) d) d kind.val =
        some (committedRoot p kind.val) ∧
      ∃ frame answer, (frame,answer) ∈ pre ∧
        inputRoot frame = some (committedRoot p kind.val,kind.val) := by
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
  have sub : ∀ av ∈ pre, av ∈ (AspisR33.Run.run40 D P H).1 := by
    intro av mem
    rw [cut]
    exact List.mem_append_left _ mem
  have injective := prefix_injective H iv Q _ pre sub consistent budget noCollision
  have consistentPre : ∀ av ∈ pre, av.2 = H av.1 := fun av mem => consistent av (sub av mem)
  intro kind
  have phase : rootPhase kind.val ≤ 64+d := by
    unfold rootPhase
    split_ifs <;> omega
  have frame := accepted_root_parser D P H accepted p q parsed query c word b initial payload kind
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

#print axioms accepted_decoder_at
end AspisRR.Round103
end
