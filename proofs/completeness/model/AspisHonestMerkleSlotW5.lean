import AspisHonestSparseInPlace
import AspisHonestMergedOrder

/-! W5b, part 4 (1 December 2026): one merged multiproof accepts at ANY query vector.

`HonestMergedSlot.construct` builds the node slot of one tree for the fixed vector
`HonestMergedOrder.queries` (indices 4i, folded indices i, all distinct and already in order).
At a sampled vector the frozen order `sortedAll q kind` is a merge sort by (index, position), and
two positions can share an index: the folded index is `q i / 4`, so two queries in the same block
of four collide. The verifier's leaf ingestion (`hashLeaves`) merges equal adjacent indices when
the leaf hashes agree, which they do on an honest wire (the leaf is a function of the index).

- `sorted_index`: the indices of `sortedAll q kind` are in non-decreasing order
  (`List.pairwise_mergeSort`).
- `push`, `accum`: the index list `hashLeaves` keeps (reversed); `hashLeaves_dup`: on leaves that
  are a function of the index, `hashLeaves` returns `live f (accum [] idx).reverse`.
- `accum_desc`, `accum_mem`, `accum_length`, `accum_ne_nil`: the kept list is strictly
  increasing, has the same members, at most 22 entries and is nonempty.
- `construct_any`: for every oracle `H`, every query vector `q` and every tree, there is a node
  slot such that every parsed wire whose leaves at the 22 positions are `preimage (index q kind
  pos)`, whose committed root is the tree root of `preimage` under `H`, and which carries the slot,
  is accepted by `verifyMerged p q kind`.

No property of `q` beyond its type is used (distinctness is not needed). Model statements; no
Rust refinement asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestMerkleSlotW5
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortFrozenOrder
open HonestSparseTree

/-! ### The frozen order at any query vector -/

theorem sorted_key (q : Fin 22 → Fin 262144) (kind : Nat) :
    (AspisOneTx.sortedAll q kind).Pairwise (fun a b => decide
      (index q kind a < index q kind b ∨ index q kind a = index q kind b ∧ a ≤ b) = true) := by
  unfold AspisOneTx.sortedAll
  apply List.pairwise_mergeSort
  · intro a b c hab hbc
    simp only [decide_eq_true_eq] at hab hbc ⊢
    omega
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega

theorem sorted_index (q : Fin 22 → Fin 262144) (kind : Nat) :
    ((AspisOneTx.sortedAll q kind).map (index q kind)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ (sorted_key q kind)
  intro a b h
  simp only [decide_eq_true_eq] at h
  omega

theorem sortedAll_perm (q : Fin 22 → Fin 262144) (kind : Nat) :
    (AspisOneTx.sortedAll q kind).Perm (List.range 22) := by
  unfold AspisOneTx.sortedAll
  exact List.mergeSort_perm _ _

theorem sortedAll_length (q : Fin 22 → Fin 262144) (kind : Nat) :
    (AspisOneTx.sortedAll q kind).length = 22 := by
  rw [(sortedAll_perm q kind).length_eq, List.length_range]

theorem index_bound (q : Fin 22 → Fin 262144) (kind pos : Nat) : index q kind pos < 262144 := by
  unfold index
  dsimp only
  split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Fin.isLt _)
  · exact Fin.isLt _

theorem index_bound2 (q : Fin 22 → Fin 262144) (pos : Nat) : index q 2 pos < 65536 := by
  unfold index
  dsimp only
  rw [if_pos rfl]
  exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (Fin.isLt _) (by norm_num))

/-! ### Leaf ingestion with repeated indices -/

/-- One ingestion step on the reversed list of kept indices. -/
def push : List Nat → Nat → List Nat
  | j :: t, i => if i = j then j :: t else i :: j :: t
  | [], i => [i]

def accum : List Nat → List Nat → List Nat
  | r, [] => r
  | r, i :: l => accum (push r i) l

theorem hashLeaves_dup (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat)
    (f : Nat → State) (ps : List Nat) (r : List Nat)
    (hleaf : ∀ pos ∈ ps, H (leaf p kind pos) = f (index q kind pos)) :
    (eval H (hashLeaves p q kind ps (r.map fun i => (i, f i)))).2 =
      some ((accum r (ps.map (index q kind))).reverse.map fun i => (i, f i)) := by
  induction ps generalizing r with
  | nil => simp [hashLeaves, eval, accum, List.map_reverse]
  | cons pos rest ih =>
    have hp := hleaf pos (List.mem_cons_self ..)
    have ih' := fun r => ih r (fun x hx => hleaf x (List.mem_cons_of_mem pos hx))
    cases r with
    | nil =>
      have h := ih' [index q kind pos]
      simpa [hashLeaves, eval, hp, push, accum] using h
    | cons j t =>
      by_cases hij : index q kind pos = j
      · have h := ih' (j :: t)
        subst hij
        simpa [hashLeaves, eval, hp, push, accum] using h
      · have h := ih' (index q kind pos :: j :: t)
        simpa [hashLeaves, eval, hp, push, accum, hij] using h

/-! ### Shape of the kept list -/

theorem push_mem (r : List Nat) (i x : Nat) : x ∈ push r i ↔ x = i ∨ x ∈ r := by
  cases r with
  | nil => simp [push]
  | cons j t =>
    by_cases h : i = j
    · subst h
      simp [push]
      try tauto
    · simp only [push, if_neg h, List.mem_cons]

theorem accum_mem (l r : List Nat) (x : Nat) : x ∈ accum r l ↔ x ∈ r ∨ x ∈ l := by
  induction l generalizing r with
  | nil => simp [accum]
  | cons i l ih =>
    simp only [accum, ih, push_mem, List.mem_cons]
    tauto

theorem push_length (r : List Nat) (i : Nat) : (push r i).length ≤ r.length + 1 := by
  cases r with
  | nil => simp [push]
  | cons j t =>
    by_cases h : i = j
    · simp only [push, if_pos h, List.length_cons]; omega
    · simp only [push, if_neg h, List.length_cons]; omega

theorem accum_length (l r : List Nat) : (accum r l).length ≤ r.length + l.length := by
  induction l generalizing r with
  | nil => simp [accum]
  | cons i l ih =>
    have := ih (push r i)
    have := push_length r i
    simp only [accum, List.length_cons]
    omega

theorem push_ne_nil (r : List Nat) (i : Nat) : push r i ≠ [] := by
  cases r with
  | nil => simp [push]
  | cons j t =>
    by_cases h : i = j
    · simp only [push, if_pos h]; exact List.cons_ne_nil _ _
    · simp only [push, if_neg h]; exact List.cons_ne_nil _ _

theorem accum_ne_nil (l r : List Nat) (h : r ≠ [] ∨ l ≠ []) : accum r l ≠ [] := by
  induction l generalizing r with
  | nil => simpa [accum] using h
  | cons i l ih => exact ih (push r i) (Or.inl (push_ne_nil r i))

/-- `push` keeps a strictly decreasing list strictly decreasing when the new index is at least
every kept one. -/
theorem push_desc (r : List Nat) (i : Nat) (hr : r.Pairwise (· > ·)) (hi : ∀ y ∈ r, y ≤ i) :
    (push r i).Pairwise (· > ·) := by
  cases r with
  | nil => simp [push]
  | cons j t =>
    by_cases hne : i = j
    · simp only [push, if_pos hne]; exact hr
    · simp only [push, if_neg hne]
      have hj : j < i := by have := hi j (List.mem_cons_self ..); omega
      refine List.Pairwise.cons ?_ hr
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hj
      · have := (List.pairwise_cons.mp hr).1 y hy
        omega

theorem accum_desc (l r : List Nat) (hl : l.Pairwise (· ≤ ·)) (hr : r.Pairwise (· > ·))
    (hrl : ∀ y ∈ r, ∀ x ∈ l, y ≤ x) : (accum r l).Pairwise (· > ·) := by
  induction l generalizing r with
  | nil => simpa [accum] using hr
  | cons i l ih =>
    have hl' := List.pairwise_cons.mp hl
    apply ih (push r i) hl'.2 (push_desc r i hr (fun y hy => hrl y hy i (List.mem_cons_self ..)))
    intro y hy x hx
    rcases (push_mem r i y).mp hy with rfl | hy
    · exact hl'.1 x hx
    · exact hrl y hy x (List.mem_cons_of_mem i hx)

/-! ### One merged multiproof at any query vector -/

/-- The kept indices of tree `kind` at `q`, in increasing order. -/
def kept (q : Fin 22 → Fin 262144) (kind : Nat) : List Nat :=
  (accum [] ((AspisOneTx.sortedAll q kind).map (index q kind))).reverse

theorem kept_shape (q : Fin 22 → Fin 262144) (kind : Nat) :
    kept q kind ≠ [] ∧ (kept q kind).length ≤ 22 ∧ (kept q kind).Pairwise (· < ·) ∧
      (∀ i ∈ kept q kind, i < 262144) ∧ (kind = 2 → ∀ i ∈ kept q kind, i < 65536) := by
  have hmem : ∀ i ∈ kept q kind, ∃ pos, i = index q kind pos := by
    intro i hi
    rw [kept, List.mem_reverse, accum_mem] at hi
    rcases hi with hi | hi
    · simp at hi
    · obtain ⟨pos, -, rfl⟩ := List.mem_map.mp hi
      exact ⟨pos, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [kept, Ne, List.reverse_eq_nil_iff]
    apply accum_ne_nil
    right
    intro h
    have := congrArg List.length h
    simp [sortedAll_length] at this
  · rw [kept, List.length_reverse]
    have := accum_length ((AspisOneTx.sortedAll q kind).map (index q kind)) []
    simp only [List.length_nil, List.length_map, sortedAll_length] at this
    omega
  · rw [kept, List.pairwise_reverse]
    exact accum_desc _ [] (sorted_index q kind) List.Pairwise.nil (by simp)
  · intro i hi
    obtain ⟨pos, rfl⟩ := hmem i hi
    exact index_bound q kind pos
  · intro hk i hi
    subst hk
    obtain ⟨pos, rfl⟩ := hmem i hi
    exact index_bound2 q pos

theorem capacity_any (q : Fin 22 → Fin 262144) (kind : Fin 3) :
    nodeCount 18 (kept q kind.val) ≤ AspisOneTx.mergedCapacity kind.val := by
  have shape := kept_shape q kind.val
  fin_cases kind
  · exact HonestSparseBudget.capacity296 _ shape.2.2.1 shape.2.2.2.1 shape.2.1
  · exact HonestSparseBudget.capacity296 _ shape.2.2.1 shape.2.2.2.1 shape.2.1
  · exact HonestSparseBudget.capacity254 _ shape.1 shape.2.2.1 (shape.2.2.2.2 rfl) shape.2.1

/-- MERKLE AUTHENTICATION OF ONE TREE AT ANY QUERY VECTOR AND ANY ORACLE. -/
theorem construct_any (H : Bytes → State) (preimage : Nat → Bytes) (q : Fin 22 → Fin 262144)
    (kind : Fin 3) :
    ∃ slot : Bytes, slot.length = 32*AspisOneTx.mergedCapacity kind.val ∧
      ∀ p : Parsed,
      (∀ pos : Fin 22, leaf p kind.val pos.val = preimage (index q kind.val pos.val)) →
      committedRoot p kind.val = layer H (fun i => H (preimage i)) 18 0 →
      slice p.wire (AspisOneTx.mergedStart kind.val)
        (32*AspisOneTx.mergedCapacity kind.val) = slot →
      (eval H (AspisOneTx.verifyMerged p q kind.val)).2 = true := by
  have shape := kept_shape q kind.val
  have capacity := capacity_any q kind
  obtain ⟨slot, len, pad, run⟩ := HonestSparseInPlace.honest_padded H
    (fun i => H (preimage i)) (kept q kind.val) (AspisOneTx.mergedCapacity kind.val)
    shape.1 shape.2.2.1 shape.2.2.2.1 shape.2.1 capacity
  refine ⟨slot, len, ?_⟩
  intro p leaves root wire
  have hash0 := hashLeaves_dup H p q kind.val (fun i => H (preimage i))
    (AspisOneTx.sortedAll q kind.val) [] (by
      intro pos hp
      have bound : pos < 22 := List.mem_range.mp ((sortedAll_perm q kind.val).mem_iff.mp hp)
      exact congrArg H (leaves ⟨pos, bound⟩))
  have hash : (eval H (hashLeaves p q kind.val (AspisOneTx.sortedAll q kind.val) [])).2 =
      some (live (fun i => H (preimage i)) (kept q kind.val)) := by
    simpa only [List.map_nil, kept, live] using hash0
  have formed0 : AspisOneTx.wellFormedB 22
      ((live (fun i => H (preimage i)) (kept q kind.val)).map Prod.fst) := by
    rw [live_indices]
    exact ⟨shape.1, shape.2.1, shape.2.2.1, shape.2.2.2.1⟩
  have formed : AspisOneTx.wellFormedB 22 (kept q kind.val) := by
    rw [live_indices] at formed0
    exact formed0
  simp only [AspisOneTx.verifyMerged, AspisOneTx.slotB, eval_bind, hash]
  simp only [AspisOneTx.tailB, if_pos formed, live_indices, wire,
    if_pos (And.intro capacity (And.intro len pad)), root, if_pos formed0]
  exact run

#print axioms sorted_key
#print axioms sorted_index
#print axioms sortedAll_perm
#print axioms sortedAll_length
#print axioms index_bound
#print axioms index_bound2
#print axioms hashLeaves_dup
#print axioms push_mem
#print axioms accum_mem
#print axioms accum_length
#print axioms accum_ne_nil
#print axioms push_desc
#print axioms accum_desc
#print axioms kept_shape
#print axioms capacity_any
#print axioms construct_any
end AspisRefine.HonestMerkleSlotW5
