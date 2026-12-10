/-!
Generic sequence induction for double-spend prevention (Part 2a of gm-dsinv).

TARGET LINE: release on main 61abe449c8f
(selection build/proofs/selection/SELECTION-RELEASE-20261208.tsv, 9,881 modules,
one environment); the Pool program's translation AspisX2 as selected there;
custody lane ("fund-v3"); nothing here is adopted.

Zero project imports. Every step hypothesis (S1-pre, S1-post, S2, S3, and
optionally S4) is an individually named argument so that its discharge can be
reported one by one.

Key structural observation: no-double-spend (`Nodup` of committed nullifiers)
requires ONLY determinism of `markerKey : Nullifier → Key` (i.e. being a
function), NOT injectivity (S4). S4 is only needed if one additionally wants
`Nodup` of the occupied marker keys.
-/

set_option autoImplicit false

namespace AspisSequenceInvariants

/-- Ordered threading of physical states across a list of steps. -/
def Sequence {State Step : Type}
    (stepPre stepPost : Step → State) : List Step → State → State → Prop
  | [], before, after => before = after
  | t :: ts, before, after => stepPre t = before ∧ Sequence stepPre stepPost ts (stepPost t) after

/-- Nullifiers of all committed payment steps in a sequence, in execution order. -/
def committedNullifiers {Step Nullifier : Type}
    (stepCommitted : Step → Bool)
    (stepNullifier : Step → Option Nullifier) : List Step → List Nullifier
  | [] => []
  | t :: ts =>
      if stepCommitted t = true then
        match stepNullifier t with
        | some n => n :: committedNullifiers stepCommitted stepNullifier ts
        | none => committedNullifiers stepCommitted stepNullifier ts
      else
        committedNullifiers stepCommitted stepNullifier ts

/-- Sequence invariant: every nullifier in `spent` has its marker occupied in `s`. -/
def SpentOccupied {State Key Nullifier : Type}
    (occupied : State → Key → Prop) (markerKey : Nullifier → Key)
    (spent : List Nullifier) (s : State) : Prop :=
  ∀ n ∈ spent, occupied s (markerKey n)

/-- Inductive core: threading `SpentOccupied` across `ts` establishes:
1. No committed payment in `ts` reuses any nullifier in `spent₀`;
2. No two committed payments in `ts` share a nullifier (`Nodup`);
3. Every nullifier in `spent₀` or committed in `ts` has its marker occupied in `after`.

Notice S4 (injectivity of `markerKey`) is NOT used here. -/
theorem sequence_occupied_and_nodup
    {State Step Key Nullifier : Type}
    (stepPre stepPost : Step → State)
    (stepCommitted : Step → Bool)
    (stepNullifier : Step → Option Nullifier)
    (occupied : State → Key → Prop)
    (markerKey : Nullifier → Key)
    (ts : List Step) (before after : State)
    (spent₀ : List Nullifier)
    (hThread : Sequence stepPre stepPost ts before after)
    (hInit : SpentOccupied occupied markerKey spent₀ before)
    (hS1_pre : ∀ t ∈ ts, stepCommitted t = true → ∀ n,
      stepNullifier t = some n → ¬ occupied (stepPre t) (markerKey n))
    (hS1_post : ∀ t ∈ ts, stepCommitted t = true → ∀ n,
      stepNullifier t = some n → occupied (stepPost t) (markerKey n))
    (hS2_preserve : ∀ t ∈ ts, stepCommitted t = true → ∀ k,
      occupied (stepPre t) k → occupied (stepPost t) k)
    (hS3_uncommitted : ∀ t ∈ ts, stepCommitted t = false → ∀ k,
      occupied (stepPre t) k → occupied (stepPost t) k) :
    (∀ n ∈ committedNullifiers stepCommitted stepNullifier ts, n ∉ spent₀) ∧
    (committedNullifiers stepCommitted stepNullifier ts).Nodup ∧
    SpentOccupied occupied markerKey
      (spent₀ ++ committedNullifiers stepCommitted stepNullifier ts) after := by
  induction ts generalizing before spent₀ with
  | nil =>
    cases hThread
    refine ⟨(by intro n hn; cases hn), List.nodup_nil, ?_⟩
    simpa [committedNullifiers] using hInit
  | cons t ts ih =>
    rcases hThread with ⟨hPre, hTail⟩
    have hS1_pre_tail : ∀ u ∈ ts, stepCommitted u = true → ∀ n,
        stepNullifier u = some n → ¬ occupied (stepPre u) (markerKey n) :=
      fun u hu => hS1_pre u (List.mem_cons_of_mem t hu)
    have hS1_post_tail : ∀ u ∈ ts, stepCommitted u = true → ∀ n,
        stepNullifier u = some n → occupied (stepPost u) (markerKey n) :=
      fun u hu => hS1_post u (List.mem_cons_of_mem t hu)
    have hS2_tail : ∀ u ∈ ts, stepCommitted u = true → ∀ k,
        occupied (stepPre u) k → occupied (stepPost u) k :=
      fun u hu => hS2_preserve u (List.mem_cons_of_mem t hu)
    have hS3_tail : ∀ u ∈ ts, stepCommitted u = false → ∀ k,
        occupied (stepPre u) k → occupied (stepPost u) k :=
      fun u hu => hS3_uncommitted u (List.mem_cons_of_mem t hu)
    cases hComm : stepCommitted t with
    | false =>
      have hPostSpent : SpentOccupied occupied markerKey spent₀ (stepPost t) := by
        intro m hm
        exact hS3_uncommitted t List.mem_cons_self hComm (markerKey m) (hPre ▸ hInit m hm)
      have hRec := ih (stepPost t) spent₀ hTail hPostSpent hS1_pre_tail hS1_post_tail hS2_tail hS3_tail
      simpa [committedNullifiers, hComm] using hRec
    | true =>
      cases hNull : stepNullifier t with
      | none =>
        have hPostSpent : SpentOccupied occupied markerKey spent₀ (stepPost t) := by
          intro m hm
          exact hS2_preserve t List.mem_cons_self hComm (markerKey m) (hPre ▸ hInit m hm)
        have hRec := ih (stepPost t) spent₀ hTail hPostSpent hS1_pre_tail hS1_post_tail hS2_tail hS3_tail
        simpa [committedNullifiers, hComm, hNull] using hRec
      | some n =>
        have hNotSpent : n ∉ spent₀ := by
          intro hMem
          have hOcc : occupied (stepPre t) (markerKey n) := hPre ▸ hInit n hMem
          exact hS1_pre t List.mem_cons_self hComm n hNull hOcc
        have hPostSpent : SpentOccupied occupied markerKey (n :: spent₀) (stepPost t) := by
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hOld
          · exact hS1_post t List.mem_cons_self hComm m hNull
          · exact hS2_preserve t List.mem_cons_self hComm (markerKey m) (hPre ▸ hInit m hOld)
        have ⟨hDisjTail, hNodupTail, hOccTail⟩ :=
          ih (stepPost t) (n :: spent₀) hTail hPostSpent hS1_pre_tail hS1_post_tail hS2_tail hS3_tail
        refine ⟨?_, ?_, ?_⟩
        · intro m hm
          simp only [committedNullifiers, hComm, hNull, ite_true, List.mem_cons] at hm
          rcases hm with rfl | hmTail
          · exact hNotSpent
          · intro hIn
            exact hDisjTail m hmTail (List.mem_cons_of_mem n hIn)
        · simp only [committedNullifiers, hComm, hNull, ite_true, List.nodup_cons]
          refine ⟨?_, hNodupTail⟩
          intro hInTail
          exact hDisjTail n hInTail List.mem_cons_self
        · intro m hm
          simp only [committedNullifiers, hComm, hNull, ite_true, List.mem_append, List.mem_cons] at hm
          apply hOccTail m
          simp only [List.mem_append, List.mem_cons]
          rcases hm with hIn0 | rfl | hInTail
          · exact Or.inl (Or.inr hIn0)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hInTail

/-- Sequence double-spend prevention (without S4): no two committed payments in `ts`
carry the same nullifier, and every committed payment's marker is occupied in `after`. -/
theorem no_double_spend
    {State Step Key Nullifier : Type}
    (stepPre stepPost : Step → State)
    (stepCommitted : Step → Bool)
    (stepNullifier : Step → Option Nullifier)
    (occupied : State → Key → Prop)
    (markerKey : Nullifier → Key)
    (ts : List Step) (before after : State)
    (hThread : Sequence stepPre stepPost ts before after)
    (hS1_pre : ∀ t ∈ ts, stepCommitted t = true → ∀ n,
      stepNullifier t = some n → ¬ occupied (stepPre t) (markerKey n))
    (hS1_post : ∀ t ∈ ts, stepCommitted t = true → ∀ n,
      stepNullifier t = some n → occupied (stepPost t) (markerKey n))
    (hS2_preserve : ∀ t ∈ ts, stepCommitted t = true → ∀ k,
      occupied (stepPre t) k → occupied (stepPost t) k)
    (hS3_uncommitted : ∀ t ∈ ts, stepCommitted t = false → ∀ k,
      occupied (stepPre t) k → occupied (stepPost t) k) :
    (committedNullifiers stepCommitted stepNullifier ts).Nodup ∧
    SpentOccupied occupied markerKey
      (committedNullifiers stepCommitted stepNullifier ts) after := by
  have h := sequence_occupied_and_nodup stepPre stepPost stepCommitted stepNullifier
    occupied markerKey ts before after [] hThread (by intro n hn; cases hn)
    hS1_pre hS1_post hS2_preserve hS3_uncommitted
  exact ⟨h.2.1, h.2.2⟩

/-- Adding S4 (injectivity of `markerKey`, cryptographic up to SHA-256 collision)
additionally proves that all committed payments occupy pairwise distinct marker keys. -/
theorem committed_marker_keys_nodup
    {State Step Key Nullifier : Type}
    (stepPre stepPost : Step → State)
    (stepCommitted : Step → Bool)
    (stepNullifier : Step → Option Nullifier)
    (occupied : State → Key → Prop)
    (markerKey : Nullifier → Key)
    (ts : List Step) (before after : State)
    (hThread : Sequence stepPre stepPost ts before after)
    (hS1_pre : ∀ t ∈ ts, stepCommitted t = true → ∀ n,
      stepNullifier t = some n → ¬ occupied (stepPre t) (markerKey n))
    (hS1_post : ∀ t ∈ ts, stepCommitted t = true → ∀ n,
      stepNullifier t = some n → occupied (stepPost t) (markerKey n))
    (hS2_preserve : ∀ t ∈ ts, stepCommitted t = true → ∀ k,
      occupied (stepPre t) k → occupied (stepPost t) k)
    (hS3_uncommitted : ∀ t ∈ ts, stepCommitted t = false → ∀ k,
      occupied (stepPre t) k → occupied (stepPost t) k)
    (hS4_injective : ∀ n₁ n₂, markerKey n₁ = markerKey n₂ → n₁ = n₂) :
    ((committedNullifiers stepCommitted stepNullifier ts).map markerKey).Nodup := by
  have hNodup := (no_double_spend stepPre stepPost stepCommitted stepNullifier
    occupied markerKey ts before after hThread hS1_pre hS1_post hS2_preserve hS3_uncommitted).1
  generalize committedNullifiers stepCommitted stepNullifier ts = ns at hNodup ⊢
  induction ns with
  | nil => exact List.nodup_nil
  | cons n ns ih =>
    rw [List.nodup_cons] at hNodup
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hNodup.2⟩
    intro hMem
    rcases List.mem_map.mp hMem with ⟨m, hm, hEq⟩
    exact hNodup.1 (hS4_injective m n hEq ▸ hm)

#print axioms sequence_occupied_and_nodup
#print axioms no_double_spend
#print axioms committed_marker_keys_nodup

end AspisSequenceInvariants
