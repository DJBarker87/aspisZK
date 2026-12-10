/-!
Generic multi-root sequence induction for double-spend prevention (gm-dsinv4).

TARGET LINE: release on main 61abe449c8f
(selection build/proofs/selection/SELECTION-RELEASE-20261208.tsv, 9,881 modules,
one environment); the Pool program's translation AspisX2 as selected there;
custody lane ("fund-v3"); nothing here is adopted.

Zero project imports. Generalizes `DoubleSpendInduction.lean` from single-root
transactions (`Option Nullifier`) to arbitrary multi-root transactions
(`List Root`, threaded root-by-root via `Sequence rootPre rootPost`).

Proves:
1. `roots_occupied_and_nodup`: threading `SpentOccupied` root-by-root across a
   single transaction's instruction list establishes that no root reuses an
   earlier nullifier, no two roots in the SAME transaction share a nullifier
   (F4), and every spent nullifier's marker is occupied at tentative post-state.
2. `sequence_multi_occupied_and_nodup`: threading across a sequence of
   committed and failed transactions establishes `Nodup` of the concatenated
   nullifier list and `SpentOccupied` at `after`.
3. `same_tx_duplicate_nullifier_not_committed`: if a transaction's root list
   contains two occurrences of the same nullifier, it CANNOT be committed.
-/

set_option autoImplicit false

namespace AspisSequenceInvariants.Multi

/-- Ordered threading of states across a list of steps (roots or transactions). -/
def Sequence {State Step : Type}
    (stepPre stepPost : Step → State) : List Step → State → State → Prop
  | [], before, after => before = after
  | t :: ts, before, after => stepPre t = before ∧ Sequence stepPre stepPost ts (stepPost t) after

/-- Sequence invariant: every nullifier in `spent` has its marker occupied in `s`. -/
def SpentOccupied {State Key Nullifier : Type}
    (occupied : State → Key → Prop) (markerKey : Nullifier → Key)
    (spent : List Nullifier) (s : State) : Prop :=
  ∀ n ∈ spent, occupied s (markerKey n)

/-- Nullifiers extracted from a single transaction's root list, in execution order. -/
def rootsNullifiers {Root Nullifier : Type}
    (rootNullifier : Root → Option Nullifier) (rs : List Root) : List Nullifier :=
  rs.filterMap rootNullifier

/-- Concatenated nullifiers across all committed transactions in a sequence. -/
def committedNullifiersMulti {Tx Root Nullifier : Type}
    (txCommitted : Tx → Bool)
    (txRoots : Tx → List Root)
    (rootNullifier : Root → Option Nullifier)
    (ts : List Tx) : List Nullifier :=
  ts.flatMap (fun t => if txCommitted t = true then rootsNullifiers rootNullifier (txRoots t) else [])

/-- Root-level induction (F4): threading `SpentOccupied` root-by-root via
`Sequence rootPre rootPost rs entry tentative`. Each root's consumption check
(`hRootS1_pre`) is evaluated at its own threaded `rootPre r` (which equals the
previous root's `rootPost`), NOT at the transaction's entry state. -/
theorem roots_occupied_and_nodup
    {State Root Key Nullifier : Type}
    (rootPre rootPost : Root → State)
    (rootNullifier : Root → Option Nullifier)
    (occupied : State → Key → Prop)
    (markerKey : Nullifier → Key)
    (rs : List Root) (entry tentative : State)
    (spent₀ : List Nullifier)
    (hThread : Sequence rootPre rootPost rs entry tentative)
    (hInit : SpentOccupied occupied markerKey spent₀ entry)
    (hRootS1_pre : ∀ r ∈ rs, ∀ n,
      rootNullifier r = some n → ¬ occupied (rootPre r) (markerKey n))
    (hRootS1_post : ∀ r ∈ rs, ∀ n,
      rootNullifier r = some n → occupied (rootPost r) (markerKey n))
    (hRootS2 : ∀ r ∈ rs, ∀ k,
      occupied (rootPre r) k → occupied (rootPost r) k) :
    (∀ n ∈ rootsNullifiers rootNullifier rs, n ∉ spent₀) ∧
    (rootsNullifiers rootNullifier rs).Nodup ∧
    SpentOccupied occupied markerKey (spent₀ ++ rootsNullifiers rootNullifier rs) tentative := by
  induction rs generalizing entry spent₀ with
  | nil =>
    cases hThread
    refine ⟨(by intro n hn; cases hn), List.nodup_nil, ?_⟩
    simpa [rootsNullifiers] using hInit
  | cons r rs ih =>
    rcases hThread with ⟨hPre, hTail⟩
    have hPreTail : ∀ u ∈ rs, ∀ n, rootNullifier u = some n → ¬ occupied (rootPre u) (markerKey n) :=
      fun u hu => hRootS1_pre u (List.mem_cons_of_mem r hu)
    have hPostTail : ∀ u ∈ rs, ∀ n, rootNullifier u = some n → occupied (rootPost u) (markerKey n) :=
      fun u hu => hRootS1_post u (List.mem_cons_of_mem r hu)
    have hS2Tail : ∀ u ∈ rs, ∀ k, occupied (rootPre u) k → occupied (rootPost u) k :=
      fun u hu => hRootS2 u (List.mem_cons_of_mem r hu)
    cases hNull : rootNullifier r with
    | none =>
      have hPostSpent : SpentOccupied occupied markerKey spent₀ (rootPost r) := by
        intro m hm
        exact hRootS2 r List.mem_cons_self (markerKey m) (hPre ▸ hInit m hm)
      have hRec := ih (rootPost r) spent₀ hTail hPostSpent hPreTail hPostTail hS2Tail
      simpa [rootsNullifiers, List.filterMap_cons, hNull] using hRec
    | some n =>
      have hNotSpent : n ∉ spent₀ := by
        intro hMem
        have hOcc : occupied (rootPre r) (markerKey n) := hPre ▸ hInit n hMem
        exact hRootS1_pre r List.mem_cons_self n hNull hOcc
      have hPostSpent : SpentOccupied occupied markerKey (n :: spent₀) (rootPost r) := by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hOld
        · exact hRootS1_post r List.mem_cons_self m hNull
        · exact hRootS2 r List.mem_cons_self (markerKey m) (hPre ▸ hInit m hOld)
      have ⟨hDisjTail, hNodupTail, hOccTail⟩ :=
        ih (rootPost r) (n :: spent₀) hTail hPostSpent hPreTail hPostTail hS2Tail
      refine ⟨?_, ?_, ?_⟩
      · intro m hm
        simp only [rootsNullifiers, List.filterMap_cons, hNull, List.mem_cons] at hm
        rcases hm with rfl | hmTail
        · exact hNotSpent
        · intro hIn
          exact hDisjTail m hmTail (List.mem_cons_of_mem n hIn)
      · simp only [rootsNullifiers, List.filterMap_cons, hNull, List.nodup_cons]
        refine ⟨?_, hNodupTail⟩
        intro hInTail
        exact hDisjTail n hInTail List.mem_cons_self
      · intro m hm
        simp only [rootsNullifiers, List.filterMap_cons, hNull, List.mem_append, List.mem_cons] at hm
        apply hOccTail m
        simp only [List.mem_append, List.mem_cons]
        rcases hm with hIn0 | rfl | hInTail
        · exact Or.inl (Or.inr hIn0)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hInTail

/-- Helper: `Nodup (a ++ b)` from `Nodup a`, `Nodup b`, and disjointness. -/
private theorem nodup_append_of_disjoint {α : Type} {a b : List α}
    (ha : a.Nodup) (hb : b.Nodup) (hdisj : ∀ x ∈ a, x ∉ b) : (a ++ b).Nodup := by
  induction a with
  | nil => simpa using hb
  | cons x xs ih =>
    rw [List.nodup_cons] at ha
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih ha.2 (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩
    intro hMem
    rcases List.mem_append.mp hMem with hInXs | hInB
    · exact ha.1 hInXs
    · exact hdisj x List.mem_cons_self hInB

/-- Two-level multi-root sequence induction:
threads `SpentOccupied` across `ts` (transaction level) and across each
committed transaction's `txRoots t` (root level via `Sequence rootPre rootPost`). -/
theorem sequence_multi_occupied_and_nodup
    {State Tx Root Key Nullifier : Type}
    (txPre txPost txEntry txTentative : Tx → State)
    (txCommitted : Tx → Bool)
    (txRoots : Tx → List Root)
    (rootPre rootPost : Root → State)
    (rootNullifier : Root → Option Nullifier)
    (occupied : State → Key → Prop)
    (markerKey : Nullifier → Key)
    (ts : List Tx) (before after : State)
    (spent₀ : List Nullifier)
    (hThread : Sequence txPre txPost ts before after)
    (hInit : SpentOccupied occupied markerKey spent₀ before)
    -- Committed transaction structure & preprocessing:
    (hCommAfter : ∀ t ∈ ts, txCommitted t = true → txPost t = txTentative t)
    (hCommPreprocess : ∀ t ∈ ts, txCommitted t = true → ∀ k,
      occupied (txPre t) k → occupied (txEntry t) k)
    (hCommThread : ∀ t ∈ ts, txCommitted t = true →
      Sequence rootPre rootPost (txRoots t) (txEntry t) (txTentative t))
    -- Root-level step facts inside committed transactions:
    (hRootS1_pre : ∀ t ∈ ts, txCommitted t = true → ∀ r ∈ txRoots t, ∀ n,
      rootNullifier r = some n → ¬ occupied (rootPre r) (markerKey n))
    (hRootS1_post : ∀ t ∈ ts, txCommitted t = true → ∀ r ∈ txRoots t, ∀ n,
      rootNullifier r = some n → occupied (rootPost r) (markerKey n))
    (hRootS2 : ∀ t ∈ ts, txCommitted t = true → ∀ r ∈ txRoots t, ∀ k,
      occupied (rootPre r) k → occupied (rootPost r) k)
    -- S3: uncommitted transactions roll back and preserve occupied markers:
    (hS3_uncommitted : ∀ t ∈ ts, txCommitted t = false → ∀ k,
      occupied (txPre t) k → occupied (txPost t) k) :
    (∀ n ∈ committedNullifiersMulti txCommitted txRoots rootNullifier ts, n ∉ spent₀) ∧
    (committedNullifiersMulti txCommitted txRoots rootNullifier ts).Nodup ∧
    SpentOccupied occupied markerKey
      (spent₀ ++ committedNullifiersMulti txCommitted txRoots rootNullifier ts) after := by
  induction ts generalizing before spent₀ with
  | nil =>
    cases hThread
    refine ⟨(by intro n hn; cases hn), List.nodup_nil, ?_⟩
    simpa [committedNullifiersMulti] using hInit
  | cons t ts ih =>
    rcases hThread with ⟨hPre, hTail⟩
    have hCommAfterT := fun u hu => hCommAfter u (List.mem_cons_of_mem t hu)
    have hCommPreT := fun u hu => hCommPreprocess u (List.mem_cons_of_mem t hu)
    have hCommThT := fun u hu => hCommThread u (List.mem_cons_of_mem t hu)
    have hRootS1PreT := fun u hu => hRootS1_pre u (List.mem_cons_of_mem t hu)
    have hRootS1PostT := fun u hu => hRootS1_post u (List.mem_cons_of_mem t hu)
    have hRootS2T := fun u hu => hRootS2 u (List.mem_cons_of_mem t hu)
    have hS3T := fun u hu => hS3_uncommitted u (List.mem_cons_of_mem t hu)
    cases hComm : txCommitted t with
    | false =>
      have hPostSpent : SpentOccupied occupied markerKey spent₀ (txPost t) := by
        intro m hm
        exact hS3_uncommitted t List.mem_cons_self hComm (markerKey m) (hPre ▸ hInit m hm)
      have hRec := ih (txPost t) spent₀ hTail hPostSpent
        hCommAfterT hCommPreT hCommThT hRootS1PreT hRootS1PostT hRootS2T hS3T
      simpa [committedNullifiersMulti, List.flatMap_cons, hComm] using hRec
    | true =>
      have hEntrySpent : SpentOccupied occupied markerKey spent₀ (txEntry t) := by
        intro m hm
        exact hCommPreprocess t List.mem_cons_self hComm (markerKey m) (hPre ▸ hInit m hm)
      have ⟨hTxDisj, hTxNodup, hTxOcc⟩ :=
        roots_occupied_and_nodup rootPre rootPost rootNullifier occupied markerKey
          (txRoots t) (txEntry t) (txTentative t) spent₀
          (hCommThread t List.mem_cons_self hComm) hEntrySpent
          (hRootS1_pre t List.mem_cons_self hComm)
          (hRootS1_post t List.mem_cons_self hComm)
          (hRootS2 t List.mem_cons_self hComm)
      have hPostSpent : SpentOccupied occupied markerKey
          (spent₀ ++ rootsNullifiers rootNullifier (txRoots t)) (txPost t) := by
        rw [hCommAfter t List.mem_cons_self hComm]
        exact hTxOcc
      have ⟨hTailDisj, hTailNodup, hTailOcc⟩ :=
        ih (txPost t) (spent₀ ++ rootsNullifiers rootNullifier (txRoots t)) hTail hPostSpent
          hCommAfterT hCommPreT hCommThT hRootS1PreT hRootS1PostT hRootS2T hS3T
      refine ⟨?_, ?_, ?_⟩
      · intro n hn
        simp only [committedNullifiersMulti, List.flatMap_cons, hComm, ite_true, List.mem_append] at hn
        rcases hn with hInT | hInTail
        · exact hTxDisj n hInT
        · intro hIn0
          exact hTailDisj n hInTail (List.mem_append_left _ hIn0)
      · simp only [committedNullifiersMulti, List.flatMap_cons, hComm, ite_true]
        refine nodup_append_of_disjoint hTxNodup hTailNodup ?_
        intro n hInT hInTail
        exact hTailDisj n hInTail (List.mem_append_right _ hInT)
      · intro n hn
        simp only [committedNullifiersMulti, List.flatMap_cons, hComm, ite_true, List.mem_append] at hn
        apply hTailOcc n
        simp only [List.mem_append]
        rcases hn with hIn0 | hInT | hInTail
        · exact Or.inl (Or.inl hIn0)
        · exact Or.inl (Or.inr hInT)
        · exact Or.inr hInTail

/-- Sequence double-spend prevention for multi-root transactions (without S4). -/
theorem no_double_spend_multi
    {State Tx Root Key Nullifier : Type}
    (txPre txPost txEntry txTentative : Tx → State)
    (txCommitted : Tx → Bool)
    (txRoots : Tx → List Root)
    (rootPre rootPost : Root → State)
    (rootNullifier : Root → Option Nullifier)
    (occupied : State → Key → Prop)
    (markerKey : Nullifier → Key)
    (ts : List Tx) (before after : State)
    (hThread : Sequence txPre txPost ts before after)
    (hCommAfter : ∀ t ∈ ts, txCommitted t = true → txPost t = txTentative t)
    (hCommPreprocess : ∀ t ∈ ts, txCommitted t = true → ∀ k,
      occupied (txPre t) k → occupied (txEntry t) k)
    (hCommThread : ∀ t ∈ ts, txCommitted t = true →
      Sequence rootPre rootPost (txRoots t) (txEntry t) (txTentative t))
    (hRootS1_pre : ∀ t ∈ ts, txCommitted t = true → ∀ r ∈ txRoots t, ∀ n,
      rootNullifier r = some n → ¬ occupied (rootPre r) (markerKey n))
    (hRootS1_post : ∀ t ∈ ts, txCommitted t = true → ∀ r ∈ txRoots t, ∀ n,
      rootNullifier r = some n → occupied (rootPost r) (markerKey n))
    (hRootS2 : ∀ t ∈ ts, txCommitted t = true → ∀ r ∈ txRoots t, ∀ k,
      occupied (rootPre r) k → occupied (rootPost r) k)
    (hS3_uncommitted : ∀ t ∈ ts, txCommitted t = false → ∀ k,
      occupied (txPre t) k → occupied (txPost t) k) :
    (committedNullifiersMulti txCommitted txRoots rootNullifier ts).Nodup ∧
    SpentOccupied occupied markerKey
      (committedNullifiersMulti txCommitted txRoots rootNullifier ts) after := by
  have h := sequence_multi_occupied_and_nodup txPre txPost txEntry txTentative
    txCommitted txRoots rootPre rootPost rootNullifier occupied markerKey
    ts before after [] hThread (by intro n hn; cases hn)
    hCommAfter hCommPreprocess hCommThread hRootS1_pre hRootS1_post hRootS2 hS3_uncommitted
  exact ⟨h.2.1, h.2.2⟩

/-- Explicit F4 rejection corollary: if a transaction's root list contains a
duplicate nullifier (`¬ (rootsNullifiers rootNullifier (txRoots t)).Nodup`),
then under threaded root semantics it CANNOT commit (`txCommitted t = false`). -/
theorem same_tx_duplicate_nullifier_not_committed
    {State Tx Root Key Nullifier : Type}
    (txEntry txTentative : Tx → State)
    (txCommitted : Tx → Bool)
    (txRoots : Tx → List Root)
    (rootPre rootPost : Root → State)
    (rootNullifier : Root → Option Nullifier)
    (occupied : State → Key → Prop)
    (markerKey : Nullifier → Key)
    (t : Tx)
    (hDup : ¬ (rootsNullifiers rootNullifier (txRoots t)).Nodup)
    (hCommThread : txCommitted t = true →
      Sequence rootPre rootPost (txRoots t) (txEntry t) (txTentative t))
    (hRootS1_pre : txCommitted t = true → ∀ r ∈ txRoots t, ∀ n,
      rootNullifier r = some n → ¬ occupied (rootPre r) (markerKey n))
    (hRootS1_post : txCommitted t = true → ∀ r ∈ txRoots t, ∀ n,
      rootNullifier r = some n → occupied (rootPost r) (markerKey n))
    (hRootS2 : txCommitted t = true → ∀ r ∈ txRoots t, ∀ k,
      occupied (rootPre r) k → occupied (rootPost r) k) :
    txCommitted t = false := by
  cases hComm : txCommitted t with
  | false => rfl
  | true =>
    exfalso
    have hNodup := (roots_occupied_and_nodup rootPre rootPost rootNullifier occupied markerKey
      (txRoots t) (txEntry t) (txTentative t) []
      (hCommThread hComm) (by intro n hn; cases hn)
      (hRootS1_pre hComm) (hRootS1_post hComm) (hRootS2 hComm)).2.1
    exact hDup hNodup

#print axioms roots_occupied_and_nodup
#print axioms sequence_multi_occupied_and_nodup
#print axioms no_double_spend_multi
#print axioms same_tx_duplicate_nullifier_not_committed

end AspisSequenceInvariants.Multi
