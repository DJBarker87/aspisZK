import AspisRR327Prefix

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round327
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

open AspisRR.Round98 AspisRR.Round111
open AspisRR.Round110 (recorded_le)
attribute [local irreducible] buildState

/-- Prefix producer chain using the supplied node grammar throughout. -/
def ChainInside (node : Round320.NodeAddress) (H : Bytes → State)
    (log : List (Bytes × State)) (address : Bytes) (d : Nat)
    (S : Finset (Fin 262144)) : Prop :=
  ∃ (x : Public) (a : Bytes) (k : Round84.Kind) (states : Nat → State),
    Round321.Frame node x k a ∧ k ≠ .advance ∧ (a,states 0) ∈ log ∧
    (∀ n, n < d → (Fixed.advanceInput (states n),states (n+1)) ∈ log) ∧
    address = Fixed.challengeInput (states d) ∧ ScannerInside H (states 0) S

/-- At any actual challenge-read occurrence, the strict chronological prefix
contains its full producer chain. The supplied terminal decision is arbitrary.
Coverage is an explicit local implication, to be discharged by residual recovery. -/
theorem parsed_prefix_scanner (node : Round320.NodeAddress) (D : LiteralByteProtocol.Decoder) (decision : Decision)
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
      ChainInside node H pre (actualQueryInput D H (input P H) d) d S := by
  intro S covered
  obtain ⟨c,word,b,initial,payload,recorded⟩ := parsed_prefix D decision P H p parsed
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
        exact fun r hr av mem => row_inclusion D decision P H r (by omega) av mem)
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
  have frameOld : Round84.Frame x .opening (buildAddress H x c pay 64) := by
    rw [absorb,payEq]
    simpa only [framed,rawLen,encoding] using
      Round87.opening_framed x (buildState H x c pay 63) 31 2048 _ rfl rawLen
  have frame : Round321.Frame node x .opening (buildAddress H x c pay 64) := by
    cases frameOld with
    | opening state row n payload shape width => exact .opening state row n payload shape width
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

#print axioms parsed_prefix_scanner
end AspisRR.Round327
end
