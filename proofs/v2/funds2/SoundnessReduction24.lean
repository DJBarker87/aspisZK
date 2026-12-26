import BCHLink.Cost
import Sound.Campaign
import Cost2.Security
import funds.BoundedCollision
import funds.UtxoConservation24
import funds2.CheckpointProvenance24

/-!
# Soundness and Collision Reductions (`O5` and `O6`) with Constrained `t`

Discharges the referee objections to `funds/TheoremA5V2.lean` (`REFEREE-FUNDS.md`):
1. **Constrained `t`**: defines `f1CollisionAllowance24 N := 199 * N + 421 * N * N` and proves
   deterministically that for every valid trace from genesis of at most `N` committed events,
   `charge24 (ledgerQueries24 ops events extW) ≤ f1CollisionAllowance24 N`. Sets total Poseidon2
   work to the constrained formula
   `v2FundsPoseidonWork U Q k N := U + C_log * Q + C_acc * k + f1CollisionAllowance24 N`
   (`C_log = 513`, `C_acc = 98,595,259,726` from refereed `Cost2.Security`).
2. **Exact equivalence `epsP2Coll24 t = poseidonBound t 0`**: connects `BoundedCollision.epsP2Coll24`
   directly to refereed `V2.Cost2.Security.poseidonBound` (yielding `0 ≤ epsP2Coll24 t ≤ 1` and
   monotonicity in `t`).
3. **Reduction of `O6` to `CollisionBound24`**: proves `o6_reduction_to_collisionBound24` reducing
   `prob (SeqPoseidon2Break24)` to `epsP2Coll24 (v2FundsPoseidonWork U Q k N)` from the Poseidon2
   collision/zero-preimage assumption `CollisionBound24` at constrained `t`.
4. **Reduction of `O5` to refereed `BCHLink.Cost` and `Sound.Campaign`**: removes assumed
   probability bounds and proves:
   - `o5_reduction_byteOracle` directly from refereed `V2.Cost2.v2_costed_campaign_byteOracle_proved`
     (zero `BCH25_Theorem_4_6` premise!), given the isolated deterministic event inclusion
     `O5_ByteOracleCpiBridge`;
   - `o5_reduction_campaign` directly from refereed `V2.Sound.campaign`, given the isolated
     deterministic event inclusion `O5_CampaignCpiBridge`.
5. **Concrete numerical bounds at constrained `t`**: proves exact `< 1 / 2^133` single-submission
   security (`Q = 0, k = 1, N = 1024`), `< 1 / 2^69` at `Q = 2^64, k = 2^20, N = 2^20`, and
   `< 1 / 2^37` at `Q = 2^96, k = 2^20, N = 2^20` (all with `f1CollisionAllowance24 N` included).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace V2.Funds2.SoundnessReduction24

open Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom
open V2.Cost V2.Cost2 V2.Cost2.Security
open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2.Funds.UtxoConservation24
open V2.Funds2.CheckpointProvenance24

/-! ## 1. Deterministic F1 Query-Charge Bound (Port of V1 `E2ETheoremA4.lean`) -/

/-- Exact number of leaves in `leaves` lying in the half-open interval `[start, start + 2^d)`. -/
def activeLeafCount {D : Type} (d start : Nat) (leaves : List D) : Nat :=
  min leaves.length (start + 2 ^ d) - min leaves.length start

private theorem activeLeafCount_zero_of_le {D : Type} (d start : Nat) (leaves : List D)
    (h : leaves.length ≤ start) :
    activeLeafCount d start leaves = 0 := by
  unfold activeLeafCount
  have h1 : min leaves.length (start + 2 ^ d) = leaves.length :=
    min_eq_left (h.trans (Nat.le_add_right start (2 ^ d)))
  have h2 : min leaves.length start = leaves.length := min_eq_left h
  omega

private theorem activeLeafCount_split {D : Type} (d start : Nat) (leaves : List D) :
    activeLeafCount (d + 1) start leaves =
      activeLeafCount d start leaves + activeLeafCount d (start + 2 ^ d) leaves := by
  unfold activeLeafCount
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
  rw [hpow]
  omega

private theorem activeLeafCount_pos_of_lt {D : Type} (d start : Nat) (leaves : List D)
    (h : start < leaves.length) :
    1 ≤ activeLeafCount (d + 1) start leaves := by
  unfold activeLeafCount
  have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem subtreeCompressPairs_nil_length {D : Type} (compress : D → D → D) (emptyLeaf : D) :
    ∀ (d start : Nat), (subtreeCompressPairs compress emptyLeaf d start []).length = d
  | 0, _ => rfl
  | d + 1, start => by
    simp only [subtreeCompressPairs, List.length_nil, Nat.zero_le, ↓reduceIte, List.length_cons]
    rw [subtreeCompressPairs_nil_length compress emptyLeaf d start]

/-- Sharp quadratic-in-depth, linear-in-leaves upper bound on `subtreeCompressPairs.length`:
at depth `d`, at most `(d^2 + d + 1) * activeLeafCount d start leaves + d` compressions occur. -/
theorem subtreeCompressPairs_length_le {D : Type} (compress : D → D → D) (emptyLeaf : D) :
    ∀ (d start : Nat) (leaves : List D),
      (subtreeCompressPairs compress emptyLeaf d start leaves).length ≤
        (d * d + d + 1) * activeLeafCount d start leaves + d
  | 0, start, leaves => by
    simp [subtreeCompressPairs]
  | d + 1, start, leaves => by
    unfold subtreeCompressPairs
    split_ifs with hLe
    · simp only [List.length_cons, subtreeCompressPairs_nil_length]
      have h0 : activeLeafCount (d + 1) start leaves = 0 :=
        activeLeafCount_zero_of_le (d + 1) start leaves hLe
      rw [h0]
      omega
    · have hLt : start < leaves.length := Nat.lt_of_not_ge hLe
      have hPos : 1 ≤ activeLeafCount (d + 1) start leaves :=
        activeLeafCount_pos_of_lt d start leaves hLt
      have hSplit := activeLeafCount_split d start leaves
      have ihL := subtreeCompressPairs_length_le compress emptyLeaf d start leaves
      have ihR := subtreeCompressPairs_length_le compress emptyLeaf d (start + 2 ^ d) leaves
      simp only [List.length_cons, List.length_append]
      set aL := activeLeafCount d start leaves
      set aR := activeLeafCount d (start + 2 ^ d) leaves
      set a := activeLeafCount (d + 1) start leaves
      have hDist : (d * d + d + 1) * aL + (d * d + d + 1) * aR = (d * d + d + 1) * a := by
        rw [← Nat.mul_add, ← hSplit]
      have hStep : (d + 1) * (d + 1) + (d + 1) + 1 = (d * d + d + 1) + (2 * d + 2) := by ring
      rw [hStep, Nat.add_mul]
      have hExtra : 2 * d + 2 ≤ (2 * d + 2) * a := Nat.le_mul_of_pos_right _ hPos
      omega

/-- Total leaves stored across all 8 lanes in a forest snapshot. -/
def totalLaneLeaves (laneLeaves : Fin 8 → List Digest24) : Nat :=
  ((List.finRange 8).map fun l => (laneLeaves l).length).sum

theorem forestCompressPairs_length_le (compress : Digest24 → Digest24 → Digest24)
    (emptyLeaf : Digest24) (laneLeaves : Fin 8 → List Digest24) :
    (forestCompressPairs compress emptyLeaf laneLeaves).length ≤
      167 + 421 * totalLaneLeaves laneLeaves := by
  unfold forestCompressPairs totalLaneLeaves
  rw [List.length_append]
  have hSuper : 7 = ([(compress (compress (subtreeAt compress emptyLeaf 20 0 (laneLeaves 0))
        (subtreeAt compress emptyLeaf 20 0 (laneLeaves 1)))
        (compress (subtreeAt compress emptyLeaf 20 0 (laneLeaves 2))
        (subtreeAt compress emptyLeaf 20 0 (laneLeaves 3))),
      compress (compress (subtreeAt compress emptyLeaf 20 0 (laneLeaves 4))
        (subtreeAt compress emptyLeaf 20 0 (laneLeaves 5)))
        (compress (subtreeAt compress emptyLeaf 20 0 (laneLeaves 6))
        (subtreeAt compress emptyLeaf 20 0 (laneLeaves 7)))),
      (compress (subtreeAt compress emptyLeaf 20 0 (laneLeaves 0))
        (subtreeAt compress emptyLeaf 20 0 (laneLeaves 1)),
       compress (subtreeAt compress emptyLeaf 20 0 (laneLeaves 2))
        (subtreeAt compress emptyLeaf 20 0 (laneLeaves 3))),
      (compress (subtreeAt compress emptyLeaf 20 0 (laneLeaves 4))
        (subtreeAt compress emptyLeaf 20 0 (laneLeaves 5)),
       compress (subtreeAt compress emptyLeaf 20 0 (laneLeaves 6))
        (subtreeAt compress emptyLeaf 20 0 (laneLeaves 7))),
      (subtreeAt compress emptyLeaf 20 0 (laneLeaves 0),
       subtreeAt compress emptyLeaf 20 0 (laneLeaves 1)),
      (subtreeAt compress emptyLeaf 20 0 (laneLeaves 2),
       subtreeAt compress emptyLeaf 20 0 (laneLeaves 3)),
      (subtreeAt compress emptyLeaf 20 0 (laneLeaves 4),
       subtreeAt compress emptyLeaf 20 0 (laneLeaves 5)),
      (subtreeAt compress emptyLeaf 20 0 (laneLeaves 6),
       subtreeAt compress emptyLeaf 20 0 (laneLeaves 7))] : List (Digest24 × Digest24)).length := rfl
  have hPerLane : ∀ l : Fin 8,
      (subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves l)).length ≤
        421 * (laneLeaves l).length + 20 := by
    intro l
    have hSub := subtreeCompressPairs_length_le compress emptyLeaf 20 0 (laneLeaves l)
    have hAct : activeLeafCount 20 0 (laneLeaves l) ≤ (laneLeaves l).length := by
      unfold activeLeafCount
      omega
    have hMul : 421 * activeLeafCount 20 0 (laneLeaves l) ≤ 421 * (laneLeaves l).length :=
      Nat.mul_le_mul_left 421 hAct
    have hC : 20 * 20 + 20 + 1 = 421 := by decide
    rw [hC] at hSub
    omega
  have hFlat : ∀ (ls : List (Fin 8)),
      (ls.flatMap fun l => subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves l)).length ≤
        421 * (ls.map fun l => (laneLeaves l).length).sum + 20 * ls.length := by
    intro ls
    induction ls with
    | nil => simp
    | cons l rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, List.length_cons]
      have hl := hPerLane l
      have hMul : 421 * ((laneLeaves l).length + (rest.map fun x => (laneLeaves x).length).sum) =
          421 * (laneLeaves l).length + 421 * (rest.map fun x => (laneLeaves x).length).sum :=
        Nat.mul_add _ _ _
      omega
  have h8 := hFlat (List.finRange 8)
  have hLen8 : (List.finRange 8).length = 8 := by simp
  rw [hLen8] at h8
  simp only [List.length_cons, List.length_nil]
  omega

private theorem pathCompressPairs_length {D : Type} (compress : D → D → D) :
    ∀ (d : Nat) (leaf : D) (path : Fin d → Bool × D),
      (pathCompressPairs compress leaf d path).length = d
  | 0, _, _ => rfl
  | d + 1, leaf, path => by
    simp only [pathCompressPairs, List.length_cons]
    rw [pathCompressPairs_length compress d leaf (fun i => path i.castSucc)]

/-- Every checkpoint event in `events` has at most `N` total leaves across all 8 lanes. -/
def CheckpointLeavesBounded24 (N : Nat) (events : List LedgerEvent24) : Prop :=
  ∀ ls, LedgerEvent24.checkpoint ls ∈ events → totalLaneLeaves ls ≤ N

private theorem totalLaneLeaves_update_append (laneLeaves : Fin 8 → List Digest24)
    (laneId : Fin 8) (leaf : Digest24) :
    totalLaneLeaves (fun l => if l = laneId then laneLeaves l ++ [leaf] else laneLeaves l) =
      totalLaneLeaves laneLeaves + 1 := by
  unfold totalLaneLeaves
  have hGen : ∀ (ls : List (Fin 8)), ls.Nodup →
      (ls.map fun l => (if l = laneId then laneLeaves l ++ [leaf] else laneLeaves l).length).sum =
        (ls.map fun l => (laneLeaves l).length).sum + (if laneId ∈ ls then 1 else 0) := by
    intro ls hNd
    induction ls with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hNd
      have hTail := ih hNd.2
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases hx : x = laneId
      · subst hx
        have hNotMem : x ∉ xs := hNd.1
        simp only [↓reduceIte, List.length_append, List.length_singleton, true_or, hNotMem] at hTail ⊢
        omega
      · have hx' : ¬ (laneId = x) := fun h => hx h.symm
        simp only [hx, hx', false_or, ↓reduceIte]
        omega
  have h8 := hGen (List.finRange 8) (List.nodup_finRange 8)
  have hMem : laneId ∈ List.finRange 8 := List.mem_finRange laneId
  simp only [hMem, ↓reduceIte] at h8
  exact h8

private theorem forestTrace_checkpoint_leaves_le_aux (ops : HashOps24)
    (steps : List (PinnedForestStep24 ops)) :
    ∀ (hist : List LedgerEvent24) (st : ForestSnapshot24),
      totalLaneLeaves st.laneLeaves ≤ hist.length →
      CheckpointLeavesBounded24 hist.length hist →
      CheckpointLeavesBounded24 (hist.length + (forestTraceEvents24 ops st steps).length)
        (hist ++ forestTraceEvents24 ops st steps) := by
  induction steps with
  | nil =>
    intro hist st _ hCk
    simpa [forestTraceEvents24] using hCk
  | cons s rest ih =>
    intro hist st hTot hCk
    cases s with
    | neutral =>
      simpa [forestTraceEvents24, stepForest24] using ih hist st hTot hCk
    | deposit laneId owner amount assetId salt =>
      set st1 := (stepForest24 ops st (.deposit laneId owner amount assetId salt)).1
      have hTot' : totalLaneLeaves st1.laneLeaves ≤
          (hist ++ [LedgerEvent24.deposit laneId owner amount assetId salt]).length := by
        dsimp only [st1, stepForest24]
        rw [totalLaneLeaves_update_append, List.length_append, List.length_singleton]
        omega
      have hCk' : CheckpointLeavesBounded24
          (hist ++ [LedgerEvent24.deposit laneId owner amount assetId salt]).length
          (hist ++ [LedgerEvent24.deposit laneId owner amount assetId salt]) := by
        intro ls hMem
        rw [List.mem_append, List.mem_singleton] at hMem
        rcases hMem with hOld | hNew
        · exact (hCk ls hOld).trans (by simp)
        · cases hNew
      have hRes := ih (hist ++ [LedgerEvent24.deposit laneId owner amount assetId salt]) st1 hTot' hCk'
      simpa [forestTraceEvents24, st1, stepForest24, List.length_append, List.length_singleton,
        List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRes
    | checkpoint seq =>
      set st1 := (stepForest24 ops st (.checkpoint seq)).1
      have hTot' : totalLaneLeaves st1.laneLeaves ≤
          (hist ++ [LedgerEvent24.checkpoint st.laneLeaves]).length := by
        dsimp only [st1, stepForest24]
        rw [List.length_append, List.length_singleton]; omega
      have hCk' : CheckpointLeavesBounded24
          (hist ++ [LedgerEvent24.checkpoint st.laneLeaves]).length
          (hist ++ [LedgerEvent24.checkpoint st.laneLeaves]) := by
        intro ls hMem
        rw [List.mem_append, List.mem_singleton] at hMem
        rcases hMem with hOld | hNew
        · exact (hCk ls hOld).trans (by simp)
        · cases hNew
          exact hTot'
      have hRes := ih (hist ++ [LedgerEvent24.checkpoint st.laneLeaves]) st1 hTot' hCk'
      simpa [forestTraceEvents24, st1, stepForest24, List.length_append, List.length_singleton,
        List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRes
    | terminal laneId pub reqSeq hPair =>
      set st1 := (stepForest24 ops st (.terminal laneId pub reqSeq hPair)).1
      have hTot' : totalLaneLeaves st1.laneLeaves ≤
          (hist ++ [LedgerEvent24.terminal laneId pub]).length := by
        dsimp only [st1, stepForest24]
        cases hOpt : terminalPairLeaf24 ops pub with
        | none =>
          have hEq : (fun l => if l = laneId then st.laneLeaves l else st.laneLeaves l) =
              st.laneLeaves := by funext l; simp
          rw [hEq, List.length_append, List.length_singleton]; omega
        | some leaf =>
          rw [totalLaneLeaves_update_append, List.length_append, List.length_singleton]
          omega
      have hCk' : CheckpointLeavesBounded24
          (hist ++ [LedgerEvent24.terminal laneId pub]).length
          (hist ++ [LedgerEvent24.terminal laneId pub]) := by
        intro ls hMem
        rw [List.mem_append, List.mem_singleton] at hMem
        rcases hMem with hOld | hNew
        · exact (hCk ls hOld).trans (by simp)
        · cases hNew
      have hRes := ih (hist ++ [LedgerEvent24.terminal laneId pub]) st1 hTot' hCk'
      simpa [forestTraceEvents24, st1, stepForest24, List.length_append, List.length_singleton,
        List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRes

/-- Every trace starting from clean `AS2I` genesis automatically satisfies
`CheckpointLeavesBounded24 (events.length) events` (no extra leaf-count assumption needed). -/
theorem genesis_forestTrace_checkpoint_leaves_le (ops : HashOps24)
    (steps : List (PinnedForestStep24 ops)) :
    let events := forestTraceEvents24 ops (genesisForestSnapshot24 ops) steps
    CheckpointLeavesBounded24 events.length events := by
  have hTot0 : totalLaneLeaves (genesisForestSnapshot24 ops).laneLeaves ≤ ([] : List LedgerEvent24).length := by
    simp [totalLaneLeaves, genesisForestSnapshot24, List.finRange]
  have hCk0 : CheckpointLeavesBounded24 ([] : List LedgerEvent24).length [] := by
    intro ls hMem; simp at hMem
  have h := forestTrace_checkpoint_leaves_le_aux ops steps [] (genesisForestSnapshot24 ops) hTot0 hCk0
  simpa using h

/-- Deterministic F1 width-24 Poseidon2 permutation allowance for a trace of at most `N` committed
events (`199 * N + 421 * N^2`). -/
def f1CollisionAllowance24 (N : Nat) : Nat :=
  199 * N + 421 * N * N

private theorem seqSpendSks24_length_le (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) :
    (seqSpendSks24 events extW).length ≤ events.length := by
  unfold seqSpendSks24
  have hGen : ∀ (l : List Nat),
      (l.flatMap fun i =>
        match (events[i]? : Option LedgerEvent24) with
        | some (.terminal _ _) => match extW i with | some w => [w.sk] | none => []
        | _ => []).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      cases events[i]? with
      | none => simp only [List.length_nil]; omega
      | some ev =>
        cases ev with
        | deposit _ _ _ _ _ => simp only [List.length_nil]; omega
        | checkpoint _ => simp only [List.length_nil]; omega
        | terminal _ _ =>
          cases extW i <;> simp only [List.length_cons, List.length_nil] <;> omega
  exact (hGen (List.range events.length)).trans (by rw [List.length_range])

private theorem list_flatMap_length_le_mul {α β : Type} (l : List α) (f : α → List β) (C : Nat)
    (hf : ∀ x ∈ l, (f x).length ≤ C) :
    (l.flatMap f).length ≤ C * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := hf x List.mem_cons_self
    have hxs := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    rw [Nat.mul_add, Nat.mul_one]
    omega

private theorem seqNotePreimages24_length_le (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) :
    (seqNotePreimages24 ops events extW).length ≤ 3 * events.length := by
  unfold seqNotePreimages24
  have h := list_flatMap_length_le_mul (List.range events.length)
    (fun i =>
      match (events[i]? : Option LedgerEvent24) with
      | some (.deposit _ owner amount assetId salt) => [⟨owner, amount, assetId, salt⟩]
      | some (.terminal _ pub) =>
          match extW i with
          | some w =>
              let inp : NotePreimage24 := ⟨ops.ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩
              let chg : NotePreimage24 := ⟨w.changeOwner, w.changeValue, pub.assetId, w.changeSalt⟩
              match pub.kind with
              | .privateTransfer => [inp, ⟨w.recipientOwner, w.outputValue, pub.assetId, w.recipientSalt⟩, chg]
              | .withdrawal => [inp, chg]
          | none => []
      | _ => []) 3 (by
    intro i _
    cases events[i]? with
    | none => simp
    | some ev =>
      cases ev with
      | deposit _ _ _ _ _ => simp
      | checkpoint _ => simp
      | terminal _ pub =>
        cases extW i with
        | none => simp
        | some w =>
          cases hk : pub.kind <;> simp [hk])
  exact h.trans (by rw [List.length_range])

private theorem eventLeafPairs24_length_le (ops : HashOps24) {N : Nat}
    (events : List LedgerEvent24)
    (hCk : CheckpointLeavesBounded24 N events) :
    (eventLeafPairs24 ops events).length ≤ events.length * (167 + 421 * N) := by
  unfold eventLeafPairs24
  have h := list_flatMap_length_le_mul events
    (fun ev =>
      match ev with
      | .deposit _ owner amount assetId salt =>
          [(ops.noteCommitment owner (amount.val : M24) assetId salt, zeroDigest24)]
      | .checkpoint laneLeaves => forestCompressPairs ops.nodeCompress zeroDigest24 laneLeaves
      | .terminal _ pub =>
          match pub.kind, pub.recipientCommitment with
          | .privateTransfer, some r => [(r, pub.changeCommitment)]
          | .withdrawal, _ => [(pub.changeCommitment, zeroDigest24)]
          | _, _ => []) (167 + 421 * N) (by
    intro ev hMem
    cases ev with
    | deposit _ _ _ _ _ => simp; omega
    | checkpoint ls =>
      dsimp only
      have hLs : totalLaneLeaves ls ≤ N := hCk ls hMem
      have hF := forestCompressPairs_length_le ops.nodeCompress zeroDigest24 ls
      have hMul : 421 * totalLaneLeaves ls ≤ 421 * N := Nat.mul_le_mul_left 421 hLs
      omega
    | terminal _ pub =>
      cases hk : pub.kind <;> cases hr : pub.recipientCommitment <;> simp [hk, hr] <;> omega)
  exact h.trans (by rw [Nat.mul_comm])

private theorem terminalPathInputs_length_le (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) :
    ((List.range events.length).flatMap fun i =>
      match (events[i]? : Option LedgerEvent24) with
      | some (.terminal _ pub) =>
          match extW i with
          | some w =>
              (w.pair.firstCommitment, w.pair.secondCommitment) ::
                pathCompressPairs ops.nodeCompress (inputCommitment24 ops pub w) 24 w.path
          | none => []
      | _ => []).length ≤ 25 * events.length := by
  have hGen : ∀ (l : List Nat),
      (l.flatMap fun i =>
        match (events[i]? : Option LedgerEvent24) with
        | some (.terminal _ pub) =>
            match extW i with
            | some w =>
                (w.pair.firstCommitment, w.pair.secondCommitment) ::
                  pathCompressPairs ops.nodeCompress (inputCommitment24 ops pub w) 24 w.path
            | none => []
        | _ => []).length ≤ 25 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      cases events[i]? with
      | none => simp only [List.length_nil]; omega
      | some ev =>
        cases ev with
        | deposit _ _ _ _ _ => simp only [List.length_nil]; omega
        | checkpoint _ => simp only [List.length_nil]; omega
        | terminal _ pub =>
          cases extW i with
          | none => simp only [List.length_nil]; omega
          | some w =>
            simp only [List.length_cons, pathCompressPairs_length]
            omega
  exact (hGen (List.range events.length)).trans (by rw [List.length_range])

/-- **Deterministic F1 Charge Bound**: for any event list `events` of length `≤ N` whose checkpoints
each hold at most `N` total leaves (automatically satisfied by any valid trace from genesis of
length `≤ N`), the permutation charge of `ledgerQueries24 ops events extW` is at most
`f1CollisionAllowance24 N = 199 * N + 421 * N * N`. -/
theorem ledgerQueries24_charge_le (ops : HashOps24) {N : Nat}
    (events : List LedgerEvent24) (extW : Nat → Option SpendWitness24)
    (hLen : events.length ≤ N) (hCk : CheckpointLeavesBounded24 N events) :
    charge24 (ledgerQueries24 ops events extW) ≤ f1CollisionAllowance24 N := by
  unfold charge24 ledgerQueries24 f1CollisionAllowance24
  dsimp only
  have hOwn := seqSpendSks24_length_le events extW
  have hNot := seqNotePreimages24_length_le ops events extW
  have hEv := eventLeafPairs24_length_le ops events hCk
  have hPath := terminalPathInputs_length_le ops events extW
  have hNodes : (seqCompressInputs24 ops events extW).length ≤
      events.length * (167 + 421 * N) + 25 * events.length := by
    unfold seqCompressInputs24
    rw [List.length_append]
    exact Nat.add_le_add hEv hPath
  have hEvN : events.length * (167 + 421 * N) ≤ N * (167 + 421 * N) :=
    Nat.mul_le_mul_right _ hLen
  have hExpand : N * (167 + 421 * N) = 167 * N + 421 * N * N := by ring
  omega

/-- Deterministic reduction from `SeqPoseidon2Break24` to `BoundedCollision.wins24` within
`f1CollisionAllowance24 N`. -/
theorem seqPoseidon2Break24_imp_wins24 (ops : HashOps24) {N : Nat}
    (events : List LedgerEvent24) (extW : Nat → Option SpendWitness24)
    (hLen : events.length ≤ N) (hCk : CheckpointLeavesBounded24 N events)
    (hBreak : SeqPoseidon2Break24 ops events extW) :
    wins24 ops.ownerKey (NotePreimage24.commit ops) (fun p => ops.nodeCompress p.1 p.2)
      (f1CollisionAllowance24 N) (ledgerQueries24 ops events extW) :=
  ⟨ledgerQueries24_charge_le ops events extW hLen hCk,
    seqPoseidon2Break24_imp_found24 ops events extW hBreak⟩

/-! ## 2. Constrained Poseidon2 Work `t` and Exact Link to `Cost2.Security.poseidonBound` -/

/-- **Constrained Poseidon2-24 work budget `t`** for the V2 funds theorem:
- `U`: adversary off-chain Poseidon2 permutation queries;
- `C_log * Q + C_acc * k`: proved shared-trie extractor work of `extractCampaignV2M`
  (`513 * Q + 98,595,259,726 * k`, from refereed `Cost2.Security`);
- `f1CollisionAllowance24 N`: proved F1 ledger collision-search overhead (`199 * N + 421 * N^2`)
  for a trace of at most `N` committed ledger events. -/
def v2FundsPoseidonWork (U Q k N : Nat) : Nat :=
  U + V2.Cost2.Security.C_log * Q + V2.Cost2.Security.C_acc * k + f1CollisionAllowance24 N

/-- Exact rational identity: `BoundedCollision.epsP2Coll24 t = Cost2.Security.poseidonBound t 0`. -/
theorem epsP2Coll24_eq_poseidonBound_zero (t : Nat) :
    epsP2Coll24 t = V2.Cost2.Security.poseidonBound t 0 := by
  unfold epsP2Coll24 V2.Cost2.Security.poseidonBound V2.Cost2.Security.poseidonCR
    V2.Cost2.Security.poseidonPre V2.Cost2.Security.pM P24
  have hIff : (t < (2 ^ 31 - 1) ^ 10) ↔ ((t : ℚ) < ((2 ^ 31 - 1 : ℕ) : ℚ) ^ 10) := by
    exact_mod_cast Iff.rfl
  by_cases h : t < (2 ^ 31 - 1) ^ 10
  · have hq : (t : ℚ) < ((2 ^ 31 - 1 : ℕ) : ℚ) ^ 10 := hIff.mp h
    simp only [h, hq, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
  · have hq : ¬ ((t : ℚ) < ((2 ^ 31 - 1 : ℕ) : ℚ) ^ 10) := fun x => h (hIff.mpr x)
    simp only [h, hq, ↓reduceIte]

theorem epsP2Coll24_le_one (t : Nat) : epsP2Coll24 t ≤ 1 := by
  rw [epsP2Coll24_eq_poseidonBound_zero]
  exact V2.Cost2.Security.poseidonBound_le_one t 0

theorem epsP2Coll24_mono {t1 t2 : Nat} (h : t1 ≤ t2) :
    epsP2Coll24 t1 ≤ epsP2Coll24 t2 := by
  rw [epsP2Coll24_eq_poseidonBound_zero, epsP2Coll24_eq_poseidonBound_zero]
  exact V2.Cost2.Security.poseidonBound_mono h

/-! ## 3. Reduction of `O6` to `CollisionBound24` at Constrained `t` -/

/-- **Obligation `O6` Reduced (`o6_reduction_to_collisionBound24`)**:
for any probability measure `prob` (only monotonicity is required), given `CollisionBound24` on the
deterministic ledger query strategy `ledgerQueries24` with external work
`U + C_log * Q + C_acc * k` and allowance `f1CollisionAllowance24 N`, the probability of
`SeqPoseidon2Break24` is provably bounded by `epsP2Coll24 (v2FundsPoseidonWork U Q k N)`
(`= Cost2.Security.poseidonBound (v2FundsPoseidonWork U Q k N) 0`). -/
theorem o6_reduction_to_collisionBound24 {Ω : Type}
    (prob : (Ω → Prop) → ℚ)
    (hMono : ∀ (A B : Ω → Prop), (∀ ω, A ω → B ω) → prob A ≤ prob B)
    (ops : HashOps24) (U Q k N : Nat)
    (events : Ω → List LedgerEvent24)
    (extW : Ω → Nat → Option SpendWitness24)
    (hLen : ∀ ω, (events ω).length ≤ N)
    (hCk : ∀ ω, CheckpointLeavesBounded24 N (events ω))
    (hColl : CollisionBound24 prob ops.ownerKey (NotePreimage24.commit ops)
      (fun p => ops.nodeCompress p.1 p.2)
      (U + V2.Cost2.Security.C_log * Q + V2.Cost2.Security.C_acc * k)
      (f1CollisionAllowance24 N)
      (fun ω => ledgerQueries24 ops (events ω) (extW ω))) :
    prob (fun ω => SeqPoseidon2Break24 ops (events ω) (extW ω)) ≤
      epsP2Coll24 (v2FundsPoseidonWork U Q k N) := by
  have hInc : ∀ ω, SeqPoseidon2Break24 ops (events ω) (extW ω) →
      wins24 ops.ownerKey (NotePreimage24.commit ops) (fun p => ops.nodeCompress p.1 p.2)
        (f1CollisionAllowance24 N) (ledgerQueries24 ops (events ω) (extW ω)) :=
    fun ω hB => seqPoseidon2Break24_imp_wins24 ops (events ω) (extW ω) (hLen ω) (hCk ω) hB
  exact (hMono _ _ hInc).trans hColl

/-! ## 4. Reduction of `O5` to Refereed `BCHLink.Cost` and `Sound.Campaign` -/

/-- Exact event that some committed terminal spend in `events` lacks an extracted witness
satisfying `SpendRelation24`. -/
def MissingSpendWitness24 (ops : HashOps24) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Prop :=
  ∃ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : PublicPayment24),
    events[i]'hi = .terminal laneId pub ∧
    ¬ (∃ w, extW i = some w ∧ SpendRelation24 ops pub w)

/-- **Remaining Obligation `O5_ByteOracleCpiBridge` (exact Lean text)**:
deterministic event inclusion connecting a missing `SpendRelation24` witness on a committed
pinned-Pool `ASQ2` CPI execution (`process_pair_forest_terminal_w24` invoking pinned verifier ELF
`86bd5702`) to `V2.Cost2.v2CostedCampaignWireFailure` over the byte-oracle sample space
`Exchange.Words Q`.

This single deterministic event inclusion isolates the two remaining cross-crate links:
(a) Pool-to-Verifier CPI syscall (`invoke` + `get_return_data`) binding to `AspisV2.Funs`
    (blocked from joint import in one Lean file by shared `TypesExternal` symbol names); and
(b) `f5w24` AIR trace-to-`SpendRelation24` witness extraction (`P7/Spend.lean`) composed with
    `BCHLink.Refinement`. -/
def O5_ByteOracleCpiBridge (u : Exchange.User) (k Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (ops : HashOps24)
    (events : Exchange.Words Q → List LedgerEvent24)
    (extW : Exchange.Words Q → Nat → Option SpendWitness24) : Prop :=
  ∀ y : Exchange.Words Q,
    MissingSpendWitness24 ops (events y) (extW y) →
    v2CostedCampaignWireFailure u (fun _ : Fin k => p) env scan Q
      (Exchange.byteRun u Q [] y)

/-- **Obligation `O5` Reduced (Byte-Oracle Path, zero `BCH25_Theorem_4_6` premise)**:
directly invokes refereed `V2.Cost2.v2_costed_campaign_byteOracle_proved` (`BCHLink/Cost.lean:37`,
`REFEREE-BCHLINK.md` ACCEPT) to bound `prob (MissingSpendWitness24)` by
`Q * (factor * readLimit) + J Q`, with `factor * readLimit < R`. -/
theorem o5_reduction_byteOracle (u : Exchange.User) (k Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (ops : HashOps24)
    (events : Exchange.Words Q → List LedgerEvent24)
    (extW : Exchange.Words Q → Nat → Option SpendWitness24)
    (hBridge : O5_ByteOracleCpiBridge u k Q p env scan ops events extW) :
    V2.Sound.prob (V2.Sound.event fun y => MissingSpendWitness24 ops (events y) (extW y)) ≤
      Q * (factor * readLimit) + J Q ∧
    factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R := by
  have hRef := V2.Cost2.v2_costed_campaign_byteOracle_proved u k p env scan Q
  have hSub :
      (V2.Sound.event fun y => MissingSpendWitness24 ops (events y) (extW y)) ⊆
      (V2.Sound.event fun y => v2CostedCampaignWireFailure u (fun _ : Fin k => p) env scan Q
        (Exchange.byteRun u Q [] y)) := by
    intro y hy
    simp only [V2.Sound.event, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hBridge y hy
  exact ⟨(V2.Sound.prob_mono hSub).trans hRef.1, hRef.2.1, hRef.2.2⟩

/-- **Remaining Obligation `O5_CampaignCpiBridge` (exact Lean text)**:
event-inclusion interface to refereed `V2.Sound.campaign` (`Sound/Campaign.lean:52`) on an
arbitrary finite probability space `Ω`. -/
structure O5_CampaignCpiBridge {Ω : Type} [Fintype Ω] (Q k : ℕ)
    (ops : HashOps24)
    (events : Ω → List LedgerEvent24)
    (extW : Ω → Nat → Option SpendWitness24) where
  read : Fin Q → Test → Finset Ω
  submit : Fin k → Test → Finset Ω
  sha : ℕ → Finset Ω
  weight : Fin Q → Test → ℚ
  pos : ∀ j i, 0 ≤ weight j i
  total : ∀ j, ∑ i ∈ tests, weight j i ≤ 1
  reads : ∀ j i, V2.Sound.prob (read j i) ≤ weight j i * Sound.cost i
  submissions : ∀ j i, V2.Sound.prob (submit j i) ≤ Sound.cost i
  binding : ∀ i ∈ Finset.range (Q + 1369 * k),
    V2.Sound.prob (sha i) ≤ ((i : ℚ) + 2 * ((i : ℚ) + 1)) / 2 ^ 256
  accounted :
    (Finset.univ.filter fun ω => MissingSpendWitness24 ops (events ω) (extW ω)) ⊆
      (unionAll (fun j => groups (read j)) ∪ unionAll (fun j => groups (submit j))) ∪
      (Finset.range (Q + 1369 * k)).biUnion sha

/-- **Obligation `O5` Reduced (General Campaign Path)**:
directly invokes refereed `V2.Sound.campaign` (`Sound/Campaign.lean:52`) to bound
`prob (MissingSpendWitness24)` by `Q * readLimit + k * submitLimit + J (Q + 1369 * k)`. -/
theorem o5_reduction_campaign {Ω : Type} [Fintype Ω] (Q k : ℕ)
    (ops : HashOps24)
    (events : Ω → List LedgerEvent24)
    (extW : Ω → Nat → Option SpendWitness24)
    (hBridge : O5_CampaignCpiBridge Q k ops events extW) :
    V2.Sound.prob (Finset.univ.filter fun ω => MissingSpendWitness24 ops (events ω) (extW ω)) ≤
      Q * readLimit + k * submitLimit + J (Q + 1369 * k) :=
  V2.Sound.campaign Q k
    (Finset.univ.filter fun ω => MissingSpendWitness24 ops (events ω) (extW ω))
    hBridge.read hBridge.submit hBridge.sha hBridge.weight
    hBridge.pos hBridge.total hBridge.reads hBridge.submissions
    hBridge.binding hBridge.accounted

private theorem prob_union_le {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {A B : Finset Ω} {a b : ℚ}
    (hp : V2.Sound.prob A ≤ a) (hq : V2.Sound.prob B ≤ b) :
    V2.Sound.prob (A ∪ B) ≤ a + b := by
  apply le_trans _ (add_le_add hp hq)
  unfold V2.Sound.prob
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_union_le _ _)) (Nat.cast_nonneg _)

/-- **Unified `O5 + O6` Composition (Byte-Oracle Path)**:
combines refereed `BCHLink.Cost.v2_costed_campaign_byteOracle_proved` (zero `BCH25` premise) with
`CollisionBound24` at constrained work `t = v2FundsPoseidonWork U Q k N`. -/
theorem o5_o6_combined_byteOracle (u : Exchange.User) (k U Q N : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (ops : HashOps24)
    (events : Exchange.Words Q → List LedgerEvent24)
    (extW : Exchange.Words Q → Nat → Option SpendWitness24)
    (hLen : ∀ y, (events y).length ≤ N)
    (hCk : ∀ y, CheckpointLeavesBounded24 N (events y))
    (hO5 : O5_ByteOracleCpiBridge u k Q p env scan ops events extW)
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q => P y))
      ops.ownerKey (NotePreimage24.commit ops) (fun pr => ops.nodeCompress pr.1 pr.2)
      (U + V2.Cost2.Security.C_log * Q + V2.Cost2.Security.C_acc * k)
      (f1CollisionAllowance24 N)
      (fun y => ledgerQueries24 ops (events y) (extW y))) :
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q =>
      MissingSpendWitness24 ops (events y) (extW y) ∨
      SeqPoseidon2Break24 ops (events y) (extW y)) ≤
      Q * (factor * readLimit) + J Q + epsP2Coll24 (v2FundsPoseidonWork U Q k N) := by
  have h1 := (o5_reduction_byteOracle u k Q p env scan ops events extW hO5).1
  have h2 := o6_reduction_to_collisionBound24
    (fun P => V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q => P y))
    (fun A B hAB => V2.Sound.prob_mono (by
      intro y hy
      simp only [V2.Sound.event, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hAB y hy))
    ops U Q k N events extW hLen hCk hColl
  have hSub :
      (V2.Sound.event fun y : Exchange.Words Q =>
        MissingSpendWitness24 ops (events y) (extW y) ∨
        SeqPoseidon2Break24 ops (events y) (extW y)) ⊆
      (V2.Sound.event fun y => MissingSpendWitness24 ops (events y) (extW y)) ∪
      (V2.Sound.event fun y => SeqPoseidon2Break24 ops (events y) (extW y)) := by
    intro y hy
    simp only [V2.Sound.event, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
    exact hy
  exact (V2.Sound.prob_mono hSub).trans (prob_union_le h1 h2)

/-- **Unified `O5 + O6` Composition (General Campaign Path)**:
combines refereed `V2.Sound.campaign` with `CollisionBound24` at constrained work
`t = v2FundsPoseidonWork U Q k N`. -/
theorem o5_o6_combined_campaign {Ω : Type} [Fintype Ω] (U Q k N : ℕ)
    (ops : HashOps24)
    (events : Ω → List LedgerEvent24)
    (extW : Ω → Nat → Option SpendWitness24)
    (hLen : ∀ ω, (events ω).length ≤ N)
    (hCk : ∀ ω, CheckpointLeavesBounded24 N (events ω))
    (hO5 : O5_CampaignCpiBridge Q k ops events extW)
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (Finset.univ.filter fun ω : Ω => P ω))
      ops.ownerKey (NotePreimage24.commit ops) (fun pr => ops.nodeCompress pr.1 pr.2)
      (U + V2.Cost2.Security.C_log * Q + V2.Cost2.Security.C_acc * k)
      (f1CollisionAllowance24 N)
      (fun ω => ledgerQueries24 ops (events ω) (extW ω))) :
    V2.Sound.prob (Finset.univ.filter fun ω : Ω =>
      MissingSpendWitness24 ops (events ω) (extW ω) ∨
      SeqPoseidon2Break24 ops (events ω) (extW ω)) ≤
      Q * readLimit + k * submitLimit + J (Q + 1369 * k) +
        epsP2Coll24 (v2FundsPoseidonWork U Q k N) := by
  have h1 := o5_reduction_campaign Q k ops events extW hO5
  have h2 := o6_reduction_to_collisionBound24
    (fun P => V2.Sound.prob (Finset.univ.filter fun ω : Ω => P ω))
    (fun A B hAB => V2.Sound.prob_mono (by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact hAB ω hω))
    ops U Q k N events extW hLen hCk hColl
  have hSub :
      (Finset.univ.filter fun ω : Ω =>
        MissingSpendWitness24 ops (events ω) (extW ω) ∨
        SeqPoseidon2Break24 ops (events ω) (extW ω)) ⊆
      (Finset.univ.filter fun ω => MissingSpendWitness24 ops (events ω) (extW ω)) ∪
      (Finset.univ.filter fun ω => SeqPoseidon2Break24 ops (events ω) (extW ω)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    exact hω
  exact (V2.Sound.prob_mono hSub).trans (V2.Sound.prob_join h1 h2)

/-! ## 5. Concrete Numerical Bounds with Constrained `t` (Including `f1CollisionAllowance24 N`) -/

/-- Exact funds campaign upper bound expression at `(U, Q, k, N)`. -/
noncomputable def v2FundsCampaignBound (U Q k N : ℕ) : ℚ :=
  (Q : ℚ) * readLimit + (k : ℚ) * submitLimit + J (Q + 1369 * k) +
    epsP2Coll24 (v2FundsPoseidonWork U Q k N)

private theorem poseidonBound_zero_le_one (t : ℕ) :
    poseidonBound t 0 ≤ poseidonBound t 1 := by
  unfold poseidonBound poseidonPre
  split_ifs with ht
  · refine min_le_min le_rfl ?_
    have h10 : 0 < pM ^ 10 - (t : ℚ) := by linarith
    have hp1 : (1 : ℚ) ≤ pM := by unfold pM; norm_num
    have h14 : 0 < pM ^ 14 - (t : ℚ) := by
      have : pM ^ 10 ≤ pM ^ 14 := pow_le_pow_right₀ hp1 (by decide)
      linarith
    have h24 : 0 < pM ^ 24 - (t : ℚ) := by
      have : pM ^ 10 ≤ pM ^ 24 := pow_le_pow_right₀ hp1 (by decide)
      linarith
    have hp14 : 0 ≤ pM ^ 14 := pow_nonneg pM_pos.le 14
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, le_add_iff_nonneg_right]
    positivity
  · exact le_rfl

/-- **Single-submission funds security (`Q = 0, k = 1, N = 1024`)**:
even with `f1CollisionAllowance24 1024 = 441,654,272` ledger collision permutations added on top of
extractor and adversary work, `t < 2^37`, `epsP2Coll24 t < 1 / 2^234`, and
`v2FundsCampaignBound < (701 / 1000) * unit133 < 1 / 2^133`. -/
theorem v2_funds_single_submission_133_bits :
    let U := baselineAdversaryWork 0 0 1
    let t := v2FundsPoseidonWork U 0 1 1024
    t < 2 ^ 37 ∧
    epsP2Coll24 t < 1 / (2 : ℚ) ^ 234 ∧
    v2FundsCampaignBound U 0 1 1024 < (701 / 1000 : ℚ) * unit133 ∧
    v2FundsCampaignBound U 0 1 1024 < 1 / (2 : ℚ) ^ 133 := by
  dsimp only
  have htEq : v2FundsPoseidonWork (baselineAdversaryWork 0 0 1) 0 1 1024 = 99042170958 := by
    unfold v2FundsPoseidonWork baselineAdversaryWork totalOracleCalls f1CollisionAllowance24
    rw [C_log_eq, C_acc_eq]
  have htLt : v2FundsPoseidonWork (baselineAdversaryWork 0 0 1) 0 1 1024 < 2 ^ 37 := by
    rw [htEq]; decide
  have hp : epsP2Coll24 (v2FundsPoseidonWork (baselineAdversaryWork 0 0 1) 0 1 1024) <
      1 / (2 : ℚ) ^ 234 := by
    rw [epsP2Coll24_eq_poseidonBound_zero, htEq]
    refine lt_of_le_of_lt (poseidonBound_zero_le_one 99042170958) ?_
    have hdom : (99042170958 : ℚ) ≤ (2 : ℚ) ^ 300 :=
      (by norm_num : (99042170958 : ℚ) ≤ (2 : ℚ) ^ 37).trans
        (pow_le_pow_right₀ (by norm_num) (by decide))
    have h1 := poseidonBound_le_simple 99042170958 1 hdom
    refine lt_of_le_of_lt h1 ?_
    have hnum : (5 * (99042170958 : ℚ) ^ 2 + (7 + 3 * 1) * 99042170958) <
        (98 / 100 : ℚ) * (2 : ℚ) ^ 76 := by norm_num
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℚ) ^ 310 = (2 : ℚ) ^ 76 * (2 : ℚ) ^ 234 := by rw [← pow_add]
    rw [one_mul, hpow]
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 234 by positivity]
  have hJ : J (0 + 1369 * 1) < 1 / (2 : ℚ) ^ 233 := by
    have h1 := J_le_simple 1369
    change J 1369 < _
    refine lt_of_le_of_lt h1 ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpow : (2 : ℚ) ^ 256 = (2 : ℚ) ^ 23 * (2 : ℚ) ^ 233 := by rw [← pow_add]
    rw [hpow]
    have hsmall : (3 / 2 * (1369 : ℚ) ^ 2 + 1369) < (2 : ℚ) ^ 23 := by norm_num
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 233 by positivity]
  have hp233 : epsP2Coll24 (v2FundsPoseidonWork (baselineAdversaryWork 0 0 1) 0 1 1024) <
      1 / (2 : ℚ) ^ 233 := by
    refine hp.trans ?_
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by decide))
  have hcomb : v2FundsCampaignBound (baselineAdversaryWork 0 0 1) 0 1 1024 <
      (701 / 1000 : ℚ) * unit133 := by
    unfold v2FundsCampaignBound submitLimit
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
    have hgap : (2 : ℚ) / (2 : ℚ) ^ 233 < (1 / 1000 : ℚ) * unit133 := by
      unfold unit133
      rw [div_lt_iff₀ (by positivity)]
      have hpow : (2 : ℚ) ^ 233 = (2 : ℚ) ^ 100 * (2 : ℚ) ^ 133 := by rw [← pow_add]
      rw [hpow]
      have : (2 : ℚ) < (1 / 1000 : ℚ) * (2 : ℚ) ^ 100 := by norm_num
      have hmul : (1 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133) * ((2 : ℚ) ^ 100 * (2 : ℚ) ^ 133) =
          (1 / 1000 : ℚ) * (2 : ℚ) ^ 100 := by field_simp
      linarith
    linarith
  refine ⟨htLt, hp, hcomb, hcomb.trans ?_⟩
  unfold unit133
  have : (0 : ℚ) < 1 / (2 : ℚ) ^ 133 := by positivity
  linarith

private theorem one_div_two_pow_lt_ten_thousandth {n : ℕ} (hn : 14 ≤ n) :
    (1 : ℚ) / (2 : ℚ) ^ n < 1 / 10000 := by
  have h14 : (10000 : ℚ) < (2 : ℚ) ^ 14 := by norm_num
  have hge : (2 : ℚ) ^ 14 ≤ (2 : ℚ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  exact one_div_lt_one_div_of_lt (by norm_num) (lt_of_lt_of_le h14 hge)

private theorem k20_overhead_le_two_pow_64 :
    (3840 * (1369 * (2 : ℚ) ^ 20) + 98595259726 * (2 : ℚ) ^ 20 +
      (199 * (2 : ℚ) ^ 20 + 421 * (2 : ℚ) ^ 20 * (2 : ℚ) ^ 20) : ℚ) ≤ (2 : ℚ) ^ 64 := by
  have h1 : (3840 * (1369 * (2 : ℚ) ^ 20) + 98595259726 * (2 : ℚ) ^ 20 +
      (199 * (2 : ℚ) ^ 20 + 421 * (2 : ℚ) ^ 20 * (2 : ℚ) ^ 20) : ℚ) ≤ (2 : ℚ) ^ 58 := by
    have h20 : (2 : ℚ) ^ 20 = 1048576 := by norm_num
    have h58 : (2 : ℚ) ^ 58 = (2 : ℚ) ^ 29 * (2 : ℚ) ^ 29 := by rw [← pow_add]
    have h29 : (2 : ℚ) ^ 29 = 536870912 := by norm_num
    rw [h20, h58, h29]
    norm_num
  exact h1.trans (pow_le_pow_right₀ (by norm_num) (by decide))

private theorem v2_funds_power_work_le (e : ℕ) (he_lo : 64 ≤ e) :
    (v2FundsPoseidonWork (baselineAdversaryWork (2 ^ e) 0 (2 ^ 20)) (2 ^ e) (2 ^ 20) (2 ^ 20) : ℚ) ≤
      4354 * (2 : ℚ) ^ e := by
  have h2e_ge : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he_lo
  unfold v2FundsPoseidonWork baselineAdversaryWork totalOracleCalls f1CollisionAllowance24
  rw [C_log_eq, C_acc_eq]
  push_cast
  linarith only [k20_overhead_le_two_pow_64, h2e_ge]

private theorem v2_funds_power_poseidon_lt (e : ℕ) (he_lo : 64 ≤ e) (he_hi : e ≤ 96) :
    epsP2Coll24
      (v2FundsPoseidonWork (baselineAdversaryWork (2 ^ e) 0 (2 ^ 20)) (2 ^ e) (2 ^ 20) (2 ^ 20)) <
      1 / (2 : ℚ) ^ (282 - 2 * e) := by
  have h2e_ge : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he_lo
  have h2e_le : (2 : ℚ) ^ e ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) he_hi
  have htLe := v2_funds_power_work_le e he_lo
  have h10c : (10 : ℚ) * 4354 ≤ (2 : ℚ) ^ e :=
    ((by norm_num : (10 : ℚ) * 4354 ≤ (2 : ℚ) ^ 16).trans
      (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 64))).trans h2e_ge
  have hdom : (4354 : ℚ) * (2 : ℚ) ^ e ≤ (2 : ℚ) ^ 300 := by
    have h1 : (4354 : ℚ) * (2 : ℚ) ^ e ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 96 :=
      mul_le_mul (by norm_num) h2e_le (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
    rw [← pow_add] at h1
    exact h1.trans (pow_le_pow_right₀ (by norm_num) (by decide))
  rw [epsP2Coll24_eq_poseidonBound_zero]
  refine lt_of_le_of_lt (poseidonBound_zero_le_one _) ?_
  exact poseidonBound_lt_scaled _ 4354 e (282 - 2 * e) 28
    ⟨_, rfl⟩ htLe (by norm_num) h10c hdom (by norm_num) (by omega) _ rfl

private theorem v2_funds_power_J_lt (e : ℕ) (he_lo : 64 ≤ e) (he_hi : e ≤ 96) :
    J (2 ^ e + 1369 * 2 ^ 20) < 1 / (2 : ℚ) ^ (253 - 2 * e) := by
  have h2e_ge : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he_lo
  have hS : ((2 ^ e + 1369 * 2 ^ 20 : ℕ) : ℚ) ≤ 2 * (2 : ℚ) ^ e := by
    push_cast
    have h1 : (1369 : ℚ) * (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ 32 := by norm_num
    have h2 : (2 : ℚ) ^ 32 ≤ (2 : ℚ) ^ 64 := pow_le_pow_right₀ (by norm_num) (by decide)
    linarith only [h1, h2, h2e_ge]
  have h2le : (2 : ℚ) ≤ (2 : ℚ) ^ e := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : 1 ≤ e))
  exact J_lt_scaled _ 2 e (253 - 2 * e) 3 hS (by norm_num) h2le (by norm_num) (by omega)

/-- **Uniform multi-submission funds security (`Q = 2^e` for `64 ≤ e ≤ 96`, `k = 2^20`, `N = 2^20`)**:
for every `e ∈ [64, 96]` at `2^e` oracle reads and `2^20` committed ledger events (including
`f1CollisionAllowance24 (2^20)`),
`epsP2Coll24 (v2FundsPoseidonWork U Q k N) < 1 / 2^(282 - 2*e)` and
`v2FundsCampaignBound U Q k N < (66 / 100) * (1 / 2^(133 - e)) < 1 / 2^(133 - e)`
(more than `133` bits of security parameter `log2(Q / eps)` across the entire range). -/
theorem v2_funds_campaign_power_bound (e : ℕ) (he_lo : 64 ≤ e) (he_hi : e ≤ 96) :
    let Q := 2 ^ e
    let k := 2 ^ 20
    let N := 2 ^ 20
    let U := baselineAdversaryWork Q 0 k
    epsP2Coll24 (v2FundsPoseidonWork U Q k N) < 1 / (2 : ℚ) ^ (282 - 2 * e) ∧
    v2FundsCampaignBound U Q k N < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) ∧
    v2FundsCampaignBound U Q k N < 1 / (2 : ℚ) ^ (133 - e) := by
  dsimp only
  have hp := v2_funds_power_poseidon_lt e he_lo he_hi
  have hJ := v2_funds_power_J_lt e he_lo he_hi
  have hpos_tail : (0 : ℚ) < 1 / (2 : ℚ) ^ (133 - e) :=
    div_pos zero_lt_one (pow_pos zero_lt_two _)
  have hcomb :
      v2FundsCampaignBound (baselineAdversaryWork (2 ^ e) 0 (2 ^ 20)) (2 ^ e) (2 ^ 20) (2 ^ 20) <
        (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
    unfold v2FundsCampaignBound readLimit submitLimit unit133
    have hQcast : ((2 ^ e : ℕ) : ℚ) = (2 : ℚ) ^ e := by rw [Nat.cast_pow, Nat.cast_ofNat]
    have hKcast : ((2 ^ 20 : ℕ) : ℚ) = (2 : ℚ) ^ 20 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hQcast, hKcast]
    have h133 : (2 : ℚ) ^ 133 = (2 : ℚ) ^ e * (2 : ℚ) ^ (133 - e) := by
      rw [← pow_add, show e + (133 - e) = 133 by omega]
    have h2e_ne : (2 : ℚ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
    have h20_ne : (2 : ℚ) ^ 20 ≠ 0 := pow_ne_zero _ two_ne_zero
    have hQ : (2 : ℚ) ^ e * ((659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133)) =
        (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
      rw [h133]
      calc (2 : ℚ) ^ e * ((659 / 1000 : ℚ) * (1 / ((2 : ℚ) ^ e * (2 : ℚ) ^ (133 - e))))
          = (659 / 1000 : ℚ) * (((2 : ℚ) ^ e / (2 : ℚ) ^ e) * (1 / (2 : ℚ) ^ (133 - e))) := by ring
        _ = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by rw [div_self h2e_ne, one_mul]
    have hK : (2 : ℚ) ^ 20 * ((7 / 10 : ℚ) * (1 / (2 : ℚ) ^ 133)) <
        (1 / 10000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
      have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 20 * (2 : ℚ) ^ (e - 20) * (2 : ℚ) ^ (133 - e) := by
        rw [← pow_add, ← pow_add, show 20 + (e - 20) + (133 - e) = 133 by omega]
      rw [hpow]
      have hgap : (1 : ℚ) / (2 : ℚ) ^ (e - 20) < 1 / 10000 :=
        one_div_two_pow_lt_ten_thousandth (n := e - 20) (by omega)
      have hsmall : (7 / 10 : ℚ) * (1 / (2 : ℚ) ^ (e - 20)) < 1 / 10000 := by
        linarith only [hgap]
      have hEq : (2 : ℚ) ^ 20 * ((7 / 10 : ℚ) *
          (1 / ((2 : ℚ) ^ 20 * (2 : ℚ) ^ (e - 20) * (2 : ℚ) ^ (133 - e)))) =
          ((7 / 10 : ℚ) * (1 / (2 : ℚ) ^ (e - 20))) * (1 / (2 : ℚ) ^ (133 - e)) := by
        calc (2 : ℚ) ^ 20 * ((7 / 10 : ℚ) *
              (1 / ((2 : ℚ) ^ 20 * (2 : ℚ) ^ (e - 20) * (2 : ℚ) ^ (133 - e))))
            = ((2 : ℚ) ^ 20 / (2 : ℚ) ^ 20) *
              (((7 / 10 : ℚ) * (1 / (2 : ℚ) ^ (e - 20))) * (1 / (2 : ℚ) ^ (133 - e))) := by ring
          _ = ((7 / 10 : ℚ) * (1 / (2 : ℚ) ^ (e - 20))) * (1 / (2 : ℚ) ^ (133 - e)) := by
              rw [div_self h20_ne, one_mul]
      rw [hEq]
      exact mul_lt_mul_of_pos_right hsmall hpos_tail
    have hJ' : J (2 ^ e + 1369 * 2 ^ 20) < (1 / 10000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
      refine hJ.trans ?_
      have hpow : (2 : ℚ) ^ (253 - 2 * e) = (2 : ℚ) ^ (120 - e) * (2 : ℚ) ^ (133 - e) := by
        rw [← pow_add, show (120 - e) + (133 - e) = 253 - 2 * e by omega]
      rw [hpow, ← one_div_mul_one_div]
      exact mul_lt_mul_of_pos_right
        (one_div_two_pow_lt_ten_thousandth (n := 120 - e) (by omega)) hpos_tail
    have hP' : epsP2Coll24
        (v2FundsPoseidonWork (baselineAdversaryWork (2 ^ e) 0 (2 ^ 20)) (2 ^ e) (2 ^ 20) (2 ^ 20)) <
        (1 / 10000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
      refine hp.trans ?_
      have hpow : (2 : ℚ) ^ (282 - 2 * e) = (2 : ℚ) ^ (149 - e) * (2 : ℚ) ^ (133 - e) := by
        rw [← pow_add, show (149 - e) + (133 - e) = 282 - 2 * e by omega]
      rw [hpow, ← one_div_mul_one_div]
      exact mul_lt_mul_of_pos_right
        (one_div_two_pow_lt_ten_thousandth (n := 149 - e) (by omega)) hpos_tail
    linarith only [hQ, hK, hJ', hP', hpos_tail]
  refine ⟨hp, hcomb, hcomb.trans ?_⟩
  linarith only [hpos_tail]

/-- **Multi-submission funds security (`Q = 2^64, k = 2^20, N = 2^20`)**. -/
theorem v2_funds_campaign_Q64_k20_N20 :
    let Q := 2 ^ 64
    let k := 2 ^ 20
    let N := 2 ^ 20
    let U := baselineAdversaryWork Q 0 k
    epsP2Coll24 (v2FundsPoseidonWork U Q k N) < 1 / (2 : ℚ) ^ 154 ∧
    v2FundsCampaignBound U Q k N < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 69) ∧
    v2FundsCampaignBound U Q k N < 1 / (2 : ℚ) ^ 69 :=
  v2_funds_campaign_power_bound 64 (by decide) (by decide)

/-- **High-query multi-submission funds security (`Q = 2^96, k = 2^20, N = 2^20`)**. -/
theorem v2_funds_campaign_Q96_k20_N20 :
    let Q := 2 ^ 96
    let k := 2 ^ 20
    let N := 2 ^ 20
    let U := baselineAdversaryWork Q 0 k
    epsP2Coll24 (v2FundsPoseidonWork U Q k N) < 1 / (2 : ℚ) ^ 90 ∧
    v2FundsCampaignBound U Q k N < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) ∧
    v2FundsCampaignBound U Q k N < 1 / (2 : ℚ) ^ 37 :=
  v2_funds_campaign_power_bound 96 (by decide) (by decide)

#print axioms subtreeCompressPairs_length_le
#print axioms forestCompressPairs_length_le
#print axioms genesis_forestTrace_checkpoint_leaves_le
#print axioms ledgerQueries24_charge_le
#print axioms seqPoseidon2Break24_imp_wins24
#print axioms epsP2Coll24_eq_poseidonBound_zero
#print axioms o6_reduction_to_collisionBound24
#print axioms o5_reduction_byteOracle
#print axioms o5_reduction_campaign
#print axioms o5_o6_combined_byteOracle
#print axioms o5_o6_combined_campaign
#print axioms v2_funds_single_submission_133_bits
#print axioms v2_funds_campaign_Q64_k20_N20
#print axioms v2_funds_campaign_Q96_k20_N20

end V2.Funds2.SoundnessReduction24
