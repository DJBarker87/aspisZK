# Round 28 exact declarations and hypotheses

All results below are mathematical/model helpers, not emitted-source refinement,
ModelAccepts, a consistent oracle or pinned-proof provenance. Every explicit
local premise is included verbatim; the imported audit exposes all generalized
binders. No new structure, class, external contract or axiom is introduced.

## AspisHonestSparseBudget

Source SHA256 `868e92dafc9fbc02d8261d7f51f492b3d94504ec62db38ca2ea3a052e101745b`; clean attempt `P1-PARSE-r28-budget-3`.

`lean/refine/AspisHonestSparseBudget.lean:10`

```lean
theorem length_bound (is : List Nat) (b : Nat)
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < b) : is.length ≤ b
```

`lean/refine/AspisHonestSparseBudget.lean:19`

```lean
theorem full_bound (h : Nat) (is : List Nat)
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 2^h) :
    nodeCount h is + is.length ≤ 2^h
```

`lean/refine/AspisHonestSparseBudget.lean:40`

```lean
theorem split_bound (base extra : Nat) (is : List Nat)
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 2^(base+extra)) :
    nodeCount (base+extra) is + is.length ≤ 2^base + extra*is.length
```

`lean/refine/AspisHonestSparseBudget.lean:63`

```lean
theorem capacity296 (is : List Nat) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22) :
    nodeCount 18 is ≤ 296
```

`lean/refine/AspisHonestSparseBudget.lean:70`

```lean
theorem nodeCount_add (h k : Nat) (is : List Nat) :
    nodeCount (h+k) is = nodeCount h is + nodeCount k (HonestSparseRoot.frontier h is)
```

`lean/refine/AspisHonestSparseBudget.lean:80`

```lean
theorem nodeCount_singleton (h i : Nat) : nodeCount h [i] = h
```

`lean/refine/AspisHonestSparseBudget.lean:88`

```lean
theorem capacity254 (is : List Nat) (nonempty : is ≠ [])
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 65536)
    (length : is.length ≤ 22) : nodeCount 18 is ≤ 254
```

Complete definitions and proof context:

```lean
import AspisHonestSparseRoot

/-! Symbolic counting bounds for sparse authentication. The fixed capacity
specializations use a height split, never evaluation of a concrete frontier. -/
set_option autoImplicit false
namespace AspisRefine.HonestSparseBudget
open AspisR1.OraclePortFrozenOrder
open HonestSparseIndices

theorem length_bound (is : List Nat) (b : Nat)
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < b) : is.length ≤ b := by
  have hn : is.Nodup := sorted.nodup
  calc is.length = is.toFinset.card := (List.toFinset_card_of_nodup hn).symm
       _ ≤ (Finset.range b).card := Finset.card_le_card (by
         intro i hi
         exact Finset.mem_range.mpr (bound i (List.mem_toFinset.mp hi)))
       _ = b := Finset.card_range b

theorem full_bound (h : Nat) (is : List Nat)
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 2^h) :
    nodeCount h is + is.length ≤ 2^h := by
  induction h generalizing is with
  | zero =>
    have hb := length_bound is 1 sorted (by simpa only [pow_zero] using bound)
    simpa only [nodeCount, pow_zero, Nat.zero_add] using hb
  | succ h ih =>
    have hs := count_sorted is.length is (Nat.le_refl _) sorted
    have hb : ∀ p ∈ (countLevel is.length is).1, p < 2^h := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := (count_shape is.length is (Nat.le_refl _)).2.2 p hp
      have hi' := bound i hi
      rw [pow_succ] at hi'
      omega
    have ht := ih _ hs hb
    have hl := length_bound _ _ hs hb
    have hc := count_conservation is.length is (Nat.le_refl _)
    simp only [nodeCount, pow_succ]
    omega

theorem split_bound (base extra : Nat) (is : List Nat)
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 2^(base+extra)) :
    nodeCount (base+extra) is + is.length ≤ 2^base + extra*is.length := by
  induction extra generalizing is with
  | zero => simpa only [Nat.add_zero, Nat.zero_mul] using full_bound base is sorted bound
  | succ extra ih =>
    have hs := count_sorted is.length is (Nat.le_refl _) sorted
    have hb : ∀ p ∈ (countLevel is.length is).1, p < 2^(base+extra) := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := (count_shape is.length is (Nat.le_refl _)).2.2 p hp
      have hi' := bound i hi
      rw [Nat.add_succ, pow_succ] at hi'
      omega
    have ht := ih _ hs hb
    have hl := (count_shape is.length is (Nat.le_refl _)).1
    have hc := count_conservation is.length is (Nat.le_refl _)
    have hm := Nat.mul_le_mul_left extra hl
    rw [Nat.add_succ, nodeCount]
    rw [Nat.succ_mul]
    change nodeCount (base+extra) (countLevel is.length is).1 +
      (countLevel is.length is).1.length ≤ _ at ht
    omega

theorem capacity296 (is : List Nat) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22) :
    nodeCount 18 is ≤ 296 := by
  have h := split_bound 5 13 is sorted bound
  change nodeCount 18 is + is.length ≤ 32 + 13*is.length at h
  omega

theorem nodeCount_add (h k : Nat) (is : List Nat) :
    nodeCount (h+k) is = nodeCount h is + nodeCount k (HonestSparseRoot.frontier h is) := by
  induction h generalizing is with
  | zero => simp only [Nat.zero_add, nodeCount, HonestSparseRoot.frontier]
  | succ h ih =>
    rw [Nat.succ_add]
    simp only [nodeCount, HonestSparseRoot.frontier]
    rw [ih]
    omega

theorem nodeCount_singleton (h i : Nat) : nodeCount h [i] = h := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    change 1 + nodeCount h [i/2] = h+1
    rw [ih]
    omega

theorem capacity254 (is : List Nat) (nonempty : is ≠ [])
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 65536)
    (length : is.length ≤ 22) : nodeCount 18 is ≤ 254 := by
  have h := split_bound 5 11 is sorted bound
  change nodeCount 16 is + is.length ≤ 32 + 11*is.length at h
  have root := HonestSparseRoot.frontier_root 16 is nonempty sorted bound
  have add := nodeCount_add 16 2 is
  rw [root, nodeCount_singleton] at add
  change nodeCount 18 is = nodeCount 16 is + 2 at add
  omega

#print axioms length_bound
#print axioms full_bound
#print axioms split_bound
#print axioms capacity296
#print axioms nodeCount_add
#print axioms nodeCount_singleton
#print axioms capacity254
end AspisRefine.HonestSparseBudget

```

## AspisHonestSparseInPlace

Source SHA256 `3afca936cb633bd2f7e99e3d4f4a25208600304dfbda25a1566870febe7d18eb`; clean attempt `P1-PARSE-r28-inplace-1`.

`lean/refine/AspisHonestSparseInPlace.lean:14`

```lean
theorem honest_inPlace (H : Bytes → State) (leaves : Nat → State) (is : List Nat)
    (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22) :
    ∃ nodes : Bytes, nodes.length = 32*nodeCount 18 is ∧
      (eval H (AspisOneTx.verifyInPlaceB 22 (layer H leaves 18 0)
        (live leaves is) nodes)).2 = true
```

`lean/refine/AspisHonestSparseInPlace.lean:31`

```lean
theorem honest_padded (H : Bytes → State) (leaves : Nat → State) (is : List Nat)
    (cap : Nat) (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22)
    (capacity : nodeCount 18 is ≤ cap) :
    ∃ slot : Bytes, slot.length = 32*cap ∧
      slot.drop (32*nodeCount 18 is) = List.replicate (32*(cap-nodeCount 18 is)) 0 ∧
      (eval H (AspisOneTx.verifyInPlaceB 22 (layer H leaves 18 0)
        (live leaves is) (slot.take (32*nodeCount 18 is)))).2 = true
```

`lean/refine/AspisHonestSparseInPlace.lean:49`

```lean
theorem honest_capacity296 (H : Bytes → State) (leaves : Nat → State) (is : List Nat)
    (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22) :
    ∃ slot : Bytes, slot.length = 32*296 ∧
      slot.drop (32*nodeCount 18 is) = List.replicate (32*(296-nodeCount 18 is)) 0 ∧
      (eval H (AspisOneTx.verifyInPlaceB 22 (layer H leaves 18 0)
        (live leaves is) (slot.take (32*nodeCount 18 is)))).2 = true
```

`lean/refine/AspisHonestSparseInPlace.lean:60`

```lean
theorem honest_capacity254 (H : Bytes → State) (leaves : Nat → State) (is : List Nat)
    (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 65536) (length : is.length ≤ 22) :
    ∃ slot : Bytes, slot.length = 32*254 ∧
      slot.drop (32*nodeCount 18 is) = List.replicate (32*(254-nodeCount 18 is)) 0 ∧
      (eval H (AspisOneTx.verifyInPlaceB 22 (layer H leaves 18 0)
        (live leaves is) (slot.take (32*nodeCount 18 is)))).2 = true
```

Complete definitions and proof context:

```lean
import AspisHonestSparseBudget

/-! The forward sparse construction reaches the unchanged in-place verifier.
This is not yet the packed stored-proof/verifyMerged theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSparseInPlace
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortFrozenOrder
open HonestSparseTree HonestSparseRoot
attribute [local instance] Classical.propDecidable

theorem honest_inPlace (H : Bytes → State) (leaves : Nat → State) (is : List Nat)
    (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22) :
    ∃ nodes : Bytes, nodes.length = 32*nodeCount 18 is ∧
      (eval H (AspisOneTx.verifyInPlaceB 22 (layer H leaves 18 0)
        (live leaves is) nodes)).2 = true := by
  obtain ⟨nodes,len,run⟩ := honest_root H leaves 18 is nonempty sorted bound
  refine ⟨nodes,len,?_⟩
  have formed : AspisOneTx.wellFormedB 22 ((live leaves is).map Prod.fst) := by
    rw [live_indices]
    exact ⟨nonempty,length,sorted,bound⟩
  have mod : nodes.length % 32 = 0 := by rw [len]; omega
  simp only [AspisOneTx.verifyInPlaceB, if_pos (And.intro formed mod), eval_bind, run, eval]
  simp

/-- The generated slot has precisely the capacity and zero suffix the model
checks; its consumed prefix reaches the independently constructed root. -/
theorem honest_padded (H : Bytes → State) (leaves : Nat → State) (is : List Nat)
    (cap : Nat) (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22)
    (capacity : nodeCount 18 is ≤ cap) :
    ∃ slot : Bytes, slot.length = 32*cap ∧
      slot.drop (32*nodeCount 18 is) = List.replicate (32*(cap-nodeCount 18 is)) 0 ∧
      (eval H (AspisOneTx.verifyInPlaceB 22 (layer H leaves 18 0)
        (live leaves is) (slot.take (32*nodeCount 18 is)))).2 = true := by
  obtain ⟨nodes,len,run⟩ := honest_inPlace H leaves is nonempty sorted bound length
  have parts := HonestSparseLevels.padded_parts cap (nodeCount 18 is) nodes len capacity
  refine ⟨HonestSparseLevels.padded cap nodes, ?_, parts.2, ?_⟩
  · apply HonestSparseLevels.padded_length
    rw [len]
    omega
  · rw [parts.1]
    exact run

/-- Exact C1/C2 merged capacities, with no assumed count bound. -/
theorem honest_capacity296 (H : Bytes → State) (leaves : Nat → State) (is : List Nat)
    (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22) :
    ∃ slot : Bytes, slot.length = 32*296 ∧
      slot.drop (32*nodeCount 18 is) = List.replicate (32*(296-nodeCount 18 is)) 0 ∧
      (eval H (AspisOneTx.verifyInPlaceB 22 (layer H leaves 18 0)
        (live leaves is) (slot.take (32*nodeCount 18 is)))).2 = true :=
  honest_padded H leaves is 296 nonempty sorted bound length
    (HonestSparseBudget.capacity296 is sorted bound length)

/-- Exact folded capacity, using its 16-bit leaf index inside the depth-18 tree. -/
theorem honest_capacity254 (H : Bytes → State) (leaves : Nat → State) (is : List Nat)
    (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 65536) (length : is.length ≤ 22) :
    ∃ slot : Bytes, slot.length = 32*254 ∧
      slot.drop (32*nodeCount 18 is) = List.replicate (32*(254-nodeCount 18 is)) 0 ∧
      (eval H (AspisOneTx.verifyInPlaceB 22 (layer H leaves 18 0)
        (live leaves is) (slot.take (32*nodeCount 18 is)))).2 = true :=
  honest_padded H leaves is 254 nonempty sorted
    (fun i hi => Nat.lt_trans (bound i hi) (by omega)) length
    (HonestSparseBudget.capacity254 is nonempty sorted bound length)

#print axioms honest_inPlace
#print axioms honest_padded
#print axioms honest_capacity296
#print axioms honest_capacity254
end AspisRefine.HonestSparseInPlace

```

## AspisHonestSparseIndices

Source SHA256 `80f078ff271af4dfdd53e4a5051175d3c6e79ddea15c140c658e35d1b2cc6fc0`; clean attempt `P1-PARSE-r28-indices-5`.

`lean/refine/AspisHonestSparseIndices.lean:10`

```lean
theorem count_shape (fuel : Nat) (is : List Nat) (enough : is.length ≤ fuel) :
    (countLevel fuel is).1.length ≤ is.length ∧
    ((countLevel fuel is).1 = [] ↔ is = []) ∧
    (∀ p ∈ (countLevel fuel is).1, ∃ i ∈ is, p = i/2)
```

`lean/refine/AspisHonestSparseIndices.lean:52`

```lean
theorem count_sorted (fuel : Nat) (is : List Nat) (enough : is.length ≤ fuel)
    (sorted : is.Pairwise (· < ·)) :
    (countLevel fuel is).1.Pairwise (· < ·)
```

`lean/refine/AspisHonestSparseIndices.lean:106`

```lean
theorem count_conservation (fuel : Nat) (is : List Nat) (enough : is.length ≤ fuel) :
    (countLevel fuel is).2 + is.length = 2*(countLevel fuel is).1.length
```

Complete definitions and proof context:

```lean
import AspisHonestSparseLevel

/-! Symbolic frontier shape facts for the frozen node counter. No concrete
query vector, height-18 recurrence or field term is normalized. -/
set_option autoImplicit false
namespace AspisRefine.HonestSparseIndices
open AspisR1.OraclePortFrozenOrder
attribute [local instance] Classical.propDecidable

theorem count_shape (fuel : Nat) (is : List Nat) (enough : is.length ≤ fuel) :
    (countLevel fuel is).1.length ≤ is.length ∧
    ((countLevel fuel is).1 = [] ↔ is = []) ∧
    (∀ p ∈ (countLevel fuel is).1, ∃ i ∈ is, p = i/2) := by
  induction fuel generalizing is with
  | zero =>
    have : is = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst is
    simp [countLevel]
  | succ fuel ih =>
    cases is with
    | nil => simp [countLevel]
    | cons i rest =>
      cases rest with
      | nil =>
        have h := ih [] (by simp)
        have hn := h.2.1.mpr rfl
        simp only [countLevel, Bool.false_eq_true, ite_false, hn]
        refine ⟨by simp, by simp, ?_⟩
        intro p hp
        have he : p = i/2 := List.mem_singleton.mp hp
        exact ⟨i, by simp, he⟩
      | cons j rest =>
        by_cases hp : paired i j
        · have h := ih rest (by simp only [List.length_cons] at enough; omega)
          simp only [countLevel, decide_eq_true hp, ite_true, List.drop_succ_cons,
            List.drop_zero]
          refine ⟨by simp only [List.length_cons]; omega, by simp, ?_⟩
          intro p hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨i, by simp, rfl⟩
          · obtain ⟨k,hk,he⟩ := h.2.2 p hm
            exact ⟨k, by simp [hk], he⟩
        · have h := ih (j::rest) (by simp only [List.length_cons] at enough ⊢; omega)
          simp only [countLevel, decide_eq_false hp, Bool.false_eq_true, ite_false]
          refine ⟨by simp only [List.length_cons] at h ⊢; omega, by simp, ?_⟩
          intro p hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨i, by simp, rfl⟩
          · obtain ⟨k,hk,he⟩ := h.2.2 p hm
            exact ⟨k, List.mem_cons_of_mem i hk, he⟩

theorem count_sorted (fuel : Nat) (is : List Nat) (enough : is.length ≤ fuel)
    (sorted : is.Pairwise (· < ·)) :
    (countLevel fuel is).1.Pairwise (· < ·) := by
  induction fuel generalizing is with
  | zero =>
    have : is = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst is
    simp [countLevel]
  | succ fuel ih =>
    cases is with
    | nil => simp [countLevel]
    | cons i rest =>
      have hi := (List.pairwise_cons.mp sorted).1
      have hs := (List.pairwise_cons.mp sorted).2
      cases rest with
      | nil =>
        have hn := (count_shape fuel [] (by simp)).2.1.mpr rfl
        simp only [countLevel, Bool.false_eq_true, ite_false, hn]
        exact List.pairwise_singleton _ _
      | cons j rest =>
        have hij : i < j := hi j (by simp)
        have hj := (List.pairwise_cons.mp hs).1
        have ht := (List.pairwise_cons.mp hs).2
        by_cases hp : paired i j
        · have enough' : rest.length ≤ fuel := by
            simp only [List.length_cons] at enough
            omega
          have ht' := ih rest enough' ht
          simp only [countLevel, decide_eq_true hp, ite_true,
            List.drop_succ_cons, List.drop_zero]
          apply List.pairwise_cons.mpr
          refine ⟨?_, ht'⟩
          intro p hm
          obtain ⟨k,hk,rfl⟩ := (count_shape fuel rest enough').2.2 p hm
          have hjk := hj k hk
          rcases hp with ⟨even,eq⟩
          omega
        · have enough' : (j::rest).length ≤ fuel := by
            simp only [List.length_cons] at enough ⊢
            omega
          have hs' := ih (j::rest) enough' hs
          simp only [countLevel, decide_eq_false hp, Bool.false_eq_true, ite_false]
          apply List.pairwise_cons.mpr
          refine ⟨?_, hs'⟩
          intro p hm
          obtain ⟨k,hk,rfl⟩ := (count_shape fuel (j::rest) enough').2.2 p hm
          have hik := hi k hk
          have hjk : j ≤ k := by
            rcases List.mem_cons.mp hk with rfl | hk
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (hj k hk)
          unfold paired at hp
          omega

theorem count_conservation (fuel : Nat) (is : List Nat) (enough : is.length ≤ fuel) :
    (countLevel fuel is).2 + is.length = 2*(countLevel fuel is).1.length := by
  induction fuel generalizing is with
  | zero =>
    have : is = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst is; rfl
  | succ fuel ih =>
    cases is with
    | nil => rfl
    | cons i rest =>
      cases rest with
      | nil =>
        have h := ih [] (by simp)
        simp only [List.length_nil] at h
        simp only [countLevel, Bool.false_eq_true, ite_false, List.length_cons,
          List.length_nil]
        omega
      | cons j rest =>
        by_cases hp : paired i j
        · have h := ih rest (by simp only [List.length_cons] at enough; omega)
          simp only [countLevel, decide_eq_true hp, ite_true, List.drop_succ_cons,
            List.drop_zero, List.length_cons]
          omega
        · have h := ih (j::rest) (by simp only [List.length_cons] at enough ⊢; omega)
          simp only [countLevel, decide_eq_false hp, Bool.false_eq_true, ite_false,
            List.length_cons] at h ⊢
          omega

#print axioms count_shape
#print axioms count_sorted
#print axioms count_conservation
end AspisRefine.HonestSparseIndices

```

## AspisHonestSparseLeaves

Source SHA256 `97a3f57e0f21668503ad8ef84aa0dca33850d8ca4d86797bce1e12e94fb9b124`; clean attempt `P1-PARSE-r28-leaves-2`.

`lean/refine/AspisHonestSparseLeaves.lean:15`

```lean
theorem hashLeaves_forward (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (ps : List Nat) (rev : Live)
    (sorted : (ps.map (index q kind)).Pairwise (· < ·))
    (before : ∀ pos ∈ ps, ∀ e ∈ rev, e.1 < index q kind pos) :
    (eval H (hashLeaves p q kind ps rev)).2 =
      some (rev.reverse ++ ps.map (fun pos => (index q kind pos, H (leaf p kind pos))))
```

Complete definitions and proof context:

```lean
import AspisOneTxMergedSlot

/-! Forward leaf ingestion in the frozen sorted order. The premises concern
only index order; no hash equation, successful run or collision exclusion is
assumed. Duplicate ingestion with canonical repeated payloads is separate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSparseLeaves
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 AspisR1.OraclePortFrozenOrder AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft


theorem hashLeaves_forward (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (ps : List Nat) (rev : Live)
    (sorted : (ps.map (index q kind)).Pairwise (· < ·))
    (before : ∀ pos ∈ ps, ∀ e ∈ rev, e.1 < index q kind pos) :
    (eval H (hashLeaves p q kind ps rev)).2 =
      some (rev.reverse ++ ps.map (fun pos => (index q kind pos, H (leaf p kind pos)))) := by
  induction ps generalizing rev with
  | nil => simp only [hashLeaves, eval, List.map_nil, List.append_nil]
  | cons pos rest ih =>
    have pair : (index q kind pos :: rest.map (index q kind)).Pairwise (· < ·) := sorted
    have hs := (List.pairwise_cons.mp pair).2
    have hb : ∀ x ∈ rest, index q kind pos < index q kind x := by
      intro x hx
      exact (List.pairwise_cons.mp pair).1 _ (List.mem_map_of_mem hx)
    have before' : ∀ x ∈ rest, ∀ e ∈ (index q kind pos, H (leaf p kind pos))::rev,
        e.1 < index q kind x := by
      intro x hx e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hb x hx
      · exact before x (List.mem_cons_of_mem pos hx) e he
    have h := ih ((index q kind pos, H (leaf p kind pos))::rev) hs before'
    cases rev with
    | nil =>
      simpa only [hashLeaves, eval, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.map_cons, List.cons_append, List.singleton_append] using h
    | cons e tail =>
      have ne : index q kind pos ≠ e.1 := by
        have lt := before pos (List.mem_cons_self ..) e (List.mem_cons_self ..)
        omega
      rcases e with ⟨j,v⟩
      simpa only [hashLeaves, eval, ne, ite_false, List.reverse_cons,
        List.append_assoc, List.nil_append, List.map_cons, List.cons_append, List.singleton_append] using h

#print axioms hashLeaves_forward
end AspisRefine.HonestSparseLeaves

```

## AspisHonestSparseLevel

Source SHA256 `8aa7e497f5fbd8b45fe9c74473a1afb8e0ed3b4b05000b513feafd207ff54c7e`; clean attempt `P1-PARSE-r28-level-4`.

`lean/refine/AspisHonestSparseLevel.lean:26`

```lean
theorem state_prefix (s : State) (tail : Bytes) :
    SemanticRecordCodec.decodeState ((bytes s ++ tail).take 32) = some s ∧
    (bytes s ++ tail).drop 32 = tail
```

`lean/refine/AspisHonestSparseLevel.lean:36`

```lean
theorem run_construct (H : Bytes → State) (sibling : Nat → State)
    (fuel : Nat) (live : Live) (extra : Bytes) :
    (eval H (runLevel fuel live ((construct H sibling fuel live).2 ++ extra))).2 =
      some ((construct H sibling fuel live).1, extra)
```

`lean/refine/AspisHonestSparseLevel.lean:69`

```lean
theorem indices (H : Bytes → State) (sibling : Nat → State)
    (fuel : Nat) (live : Live) :
    (construct H sibling fuel live).1.map Prod.fst =
      (countLevel fuel (live.map Prod.fst)).1 ∧
    (construct H sibling fuel live).2.length =
      32 * (countLevel fuel (live.map Prod.fst)).2
```

Complete definitions and proof context:

```lean
import AspisOneTxMergedSlot

/-! Forward construction of the exact frozen-order sparse sibling stream.
Only missing siblings are serialized. The hash function and sibling values
are data; the constructor assumes no successful execution or collision fact. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSparseLevel
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortFrozenOrder AspisR1.OracleDecisionMultiTree
attribute [local instance] Classical.propDecidable

/-- Next live prefix and the supplied sibling bytes, in executor order. -/
def construct (H : Bytes → State) (sibling : Nat → State) : Nat → Live → Live × Bytes
  | 0, _ => ([], [])
  | _+1, [] => ([], [])
  | fuel+1, (i,v)::rest =>
    let both := match rest with | (j,_)::_ => decide (paired i j) | [] => false
    let cs := if both then children v (rest.head!).2
      else if i % 2 = 0 then children v (sibling i) else children (sibling i) v
    let tail := construct H sibling fuel (if both then rest.drop 1 else rest)
    ((i/2, H (BinMerkle32Path.nodeInput cs))::tail.1,
      (if both then [] else bytes (sibling i)) ++ tail.2)

theorem state_prefix (s : State) (tail : Bytes) :
    SemanticRecordCodec.decodeState ((bytes s ++ tail).take 32) = some s ∧
    (bytes s ++ tail).drop 32 = tail := by
  have len : (bytes s).length = 32 := by simp [bytes]
  constructor
  · rw [List.take_left' len]
    exact SemanticRecordCodec.decodeState_bytes s
  · rw [← len, List.drop_left]

/-- Extra bytes remain untouched, enabling composition between levels. -/
theorem run_construct (H : Bytes → State) (sibling : Nat → State)
    (fuel : Nat) (live : Live) (extra : Bytes) :
    (eval H (runLevel fuel live ((construct H sibling fuel live).2 ++ extra))).2 =
      some ((construct H sibling fuel live).1, extra) := by
  induction fuel generalizing live with
  | zero => rfl
  | succ fuel ih =>
    cases live with
    | nil => rfl
    | cons entry rest =>
      rcases entry with ⟨i,v⟩
      cases rest with
      | nil =>
        simp only [construct, runLevel, Bool.false_eq_true, ite_false,
          List.append_assoc]
        rw [(state_prefix (sibling i) _).1]
        simp only [eval, eval_bind, (state_prefix (sibling i) _).2]
        rw [ih]
        rfl
      | cons entry rest =>
        rcases entry with ⟨j,w⟩
        by_cases hp : paired i j
        · simp only [construct, runLevel, decide_eq_true hp, ite_true, List.drop_succ_cons,
            List.drop_zero, List.head!_cons, List.nil_append, eval, eval_bind]
          rw [ih]
          rfl
        · simp only [construct, runLevel, decide_eq_false hp, Bool.false_eq_true, ite_false, List.append_assoc]
          rw [(state_prefix (sibling i) _).1]
          simp only [eval, eval_bind, (state_prefix (sibling i) _).2]
          rw [ih]
          rfl

/-- The constructor's index projection is exactly the model's node counter. -/
theorem indices (H : Bytes → State) (sibling : Nat → State)
    (fuel : Nat) (live : Live) :
    (construct H sibling fuel live).1.map Prod.fst =
      (countLevel fuel (live.map Prod.fst)).1 ∧
    (construct H sibling fuel live).2.length =
      32 * (countLevel fuel (live.map Prod.fst)).2 := by
  induction fuel generalizing live with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    cases live with
    | nil => exact ⟨rfl,rfl⟩
    | cons entry rest =>
      rcases entry with ⟨i,v⟩
      cases rest with
      | nil =>
        have h := ih []
        simp only [List.map_nil] at h
        simp only [construct, countLevel, List.map_cons, List.map_nil,
          Bool.false_eq_true, ite_false, List.length_append, bytes, List.length_ofFn]
        constructor
        · exact congrArg (List.cons (i/2)) h.1
        · omega
      | cons entry rest =>
        rcases entry with ⟨j,w⟩
        by_cases hp : paired i j
        · have h := ih rest
          simpa only [construct, countLevel, List.map_cons, decide_eq_true hp, ite_true,
            List.drop_succ_cons, List.drop_zero, List.nil_append, List.map_nil,
            List.length_nil, Nat.add_zero] using
            And.intro (congrArg (List.cons (i/2)) h.1) h.2
        · have h := ih ((j,w)::rest)
          simp only [List.map_cons] at h
          simp only [construct, countLevel, List.map_cons, decide_eq_false hp, Bool.false_eq_true, ite_false,
            List.length_append, bytes, List.length_ofFn]
          constructor
          · exact congrArg (List.cons (i/2)) h.1
          · omega

#print axioms state_prefix
#print axioms run_construct
#print axioms indices
end AspisRefine.HonestSparseLevel

```

## AspisHonestSparseLevels

Source SHA256 `5a967fcca356f150de50139a979a0d2bbecb7ef843afc535e24e284791e0aa63`; clean attempt `P1-PARSE-r28-levels-2`.

`lean/refine/AspisHonestSparseLevels.lean:21`

```lean
theorem run_construct (H : Bytes → State) (sibling : Nat → Nat → State)
    (h : Nat) (live : Live) (extra : Bytes) :
    (eval H (runLevels h live ((construct H sibling h live).2 ++ extra))).2 =
      some ((construct H sibling h live).1, extra)
```

`lean/refine/AspisHonestSparseLevels.lean:32`

```lean
theorem bytes_length (H : Bytes → State) (sibling : Nat → Nat → State)
    (h : Nat) (live : Live) :
    (construct H sibling h live).2.length = 32 * nodeCount h (live.map Prod.fst)
```

`lean/refine/AspisHonestSparseLevels.lean:48`

```lean
theorem padded_length (cap : Nat) (nodes : Bytes) (bound : nodes.length ≤ 32*cap) :
    (padded cap nodes).length = 32*cap
```

`lean/refine/AspisHonestSparseLevels.lean:53`

```lean
theorem padded_parts (cap count : Nat) (nodes : Bytes)
    (len : nodes.length = 32*count) (bound : count ≤ cap) :
    (padded cap nodes).take (32*count) = nodes ∧
    (padded cap nodes).drop (32*count) = List.replicate (32*(cap-count)) 0
```

Complete definitions and proof context:

```lean
import AspisHonestSparseLevel

/-! Forward composition through the actual breadth-first executor. The suffix
lemma records exact sibling consumption, including the model nodeCount. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSparseLevels
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortFrozenOrder

/-- Sibling data is indexed by remaining height; no authentication fact is stored. -/
def construct (H : Bytes → State) (sibling : Nat → Nat → State) :
    Nat → Live → Live × Bytes
  | 0, live => (live, [])
  | h+1, live =>
    let step := HonestSparseLevel.construct H (sibling h) live.length live
    let tail := construct H sibling h step.1
    (tail.1, step.2 ++ tail.2)

theorem run_construct (H : Bytes → State) (sibling : Nat → Nat → State)
    (h : Nat) (live : Live) (extra : Bytes) :
    (eval H (runLevels h live ((construct H sibling h live).2 ++ extra))).2 =
      some ((construct H sibling h live).1, extra) := by
  induction h generalizing live with
  | zero => rfl
  | succ h ih =>
    simp only [construct, List.append_assoc, runLevels, eval_bind]
    rw [HonestSparseLevel.run_construct]
    exact ih _

theorem bytes_length (H : Bytes → State) (sibling : Nat → Nat → State)
    (h : Nat) (live : Live) :
    (construct H sibling h live).2.length = 32 * nodeCount h (live.map Prod.fst) := by
  induction h generalizing live with
  | zero => rfl
  | succ h ih =>
    have step := HonestSparseLevel.indices H (sibling h) live.length live
    simp only [construct, List.length_append]
    rw [ih, step.2, step.1]
    simp only [nodeCount, List.length_map]
    omega

/-- Whole-word zero padding is appended after the exact consumed prefix. -/
def padded (cap : Nat) (nodes : Bytes) : Bytes :=
  nodes ++ List.replicate (32*cap - nodes.length) 0

theorem padded_length (cap : Nat) (nodes : Bytes) (bound : nodes.length ≤ 32*cap) :
    (padded cap nodes).length = 32*cap := by
  simp only [padded, List.length_append, List.length_replicate]
  omega

theorem padded_parts (cap count : Nat) (nodes : Bytes)
    (len : nodes.length = 32*count) (bound : count ≤ cap) :
    (padded cap nodes).take (32*count) = nodes ∧
    (padded cap nodes).drop (32*count) = List.replicate (32*(cap-count)) 0 := by
  have sub : 32*cap - nodes.length = 32*(cap-count) := by omega
  constructor
  · rw [padded, ← len, List.take_left]
  · rw [padded, ← len, List.drop_left, sub]

#print axioms run_construct
#print axioms bytes_length
#print axioms padded_length
#print axioms padded_parts
end AspisRefine.HonestSparseLevels

```

## AspisHonestSparseRoot

Source SHA256 `3fb391e8b59731dd7561c5da235f11a8fd1b4535b66c2951ac757a3e0390e98b`; clean attempt `P1-PARSE-r28-root-2`.

`lean/refine/AspisHonestSparseRoot.lean:17`

```lean
theorem frontier_root (h : Nat) (is : List Nat) (nonempty : is ≠ [])
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 2^h) :
    frontier h is = [0]
```

`lean/refine/AspisHonestSparseRoot.lean:55`

```lean
theorem construct_root (H : Bytes → State) (leaves : Nat → State)
    (n h : Nat) (is : List Nat) :
    (construct H leaves n h is).1 = live (layer H leaves (n+h)) (frontier h is)
```

`lean/refine/AspisHonestSparseRoot.lean:66`

```lean
theorem construct_length (H : Bytes → State) (leaves : Nat → State)
    (n h : Nat) (is : List Nat) :
    (construct H leaves n h is).2.length = 32*nodeCount h is
```

`lean/refine/AspisHonestSparseRoot.lean:80`

```lean
theorem run_construct (H : Bytes → State) (leaves : Nat → State)
    (n h : Nat) (is : List Nat) (extra : Bytes) :
    (eval H (runLevels h (live (layer H leaves n) is)
      ((construct H leaves n h is).2 ++ extra))).2 =
      some ((construct H leaves n h is).1, extra)
```

`lean/refine/AspisHonestSparseRoot.lean:94`

```lean
theorem honest_root (H : Bytes → State) (leaves : Nat → State)
    (h : Nat) (is : List Nat) (nonempty : is ≠ [])
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 2^h) :
    ∃ nodes : Bytes, nodes.length = 32*nodeCount h is ∧
      (eval H (runLevels h (live leaves is) nodes)).2 =
        some ([(0,layer H leaves h 0)], [])
```

Complete definitions and proof context:

```lean
import AspisHonestSparseTree

/-! Forward root construction: all sparse queries authenticate the same full
symbolic tree. The input shape premises concern indices only. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSparseRoot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortFrozenOrder
open HonestSparseTree

def frontier : Nat → List Nat → List Nat
  | 0, is => is
  | h+1, is => frontier h (countLevel is.length is).1

theorem frontier_root (h : Nat) (is : List Nat) (nonempty : is ≠ [])
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 2^h) :
    frontier h is = [0] := by
  induction h generalizing is with
  | zero =>
    cases is with
    | nil => exact False.elim (nonempty rfl)
    | cons i rest =>
      have hi : i = 0 := by have := bound i (by simp); simp only [pow_zero] at this; omega
      have hr : rest = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j hj
        have hlt := (List.pairwise_cons.mp sorted).1 j hj
        have hb := bound j (List.mem_cons_of_mem i hj)
        simp only [pow_zero] at hb
        omega
      subst i; subst rest; rfl
  | succ h ih =>
    have shape := HonestSparseIndices.count_shape is.length is (Nat.le_refl _)
    apply ih
    · intro he
      exact nonempty (shape.2.1.mp he)
    · exact HonestSparseIndices.count_sorted is.length is (Nat.le_refl _) sorted
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := shape.2.2 p hp
      have hb := bound i hi
      rw [pow_succ] at hb
      omega

def construct (H : Bytes → State) (leaves : Nat → State) :
    Nat → Nat → List Nat → Live × Bytes
  | n, 0, is => (live (layer H leaves n) is, [])
  | n, h+1, is =>
    let step := HonestSparseLevel.construct H
      (fun i => layer H leaves n (siblingIndex i)) is.length (live (layer H leaves n) is)
    let tail := construct H leaves (n+1) h (countLevel is.length is).1
    (tail.1, step.2 ++ tail.2)

theorem construct_root (H : Bytes → State) (leaves : Nat → State)
    (n h : Nat) (is : List Nat) :
    (construct H leaves n h is).1 = live (layer H leaves (n+h)) (frontier h is) := by
  induction h generalizing n is with
  | zero => rfl
  | succ h ih =>
    simp only [construct, frontier]
    rw [ih]
    congr 2
    omega

theorem construct_length (H : Bytes → State) (leaves : Nat → State)
    (n h : Nat) (is : List Nat) :
    (construct H leaves n h is).2.length = 32*nodeCount h is := by
  induction h generalizing n is with
  | zero => rfl
  | succ h ih =>
    have step := HonestSparseLevel.indices H
      (fun i => layer H leaves n (siblingIndex i)) is.length (live (layer H leaves n) is)
    rw [live_indices] at step
    simp only [construct, List.length_append]
    rw [step.2, ih]
    simp only [nodeCount]
    omega

theorem run_construct (H : Bytes → State) (leaves : Nat → State)
    (n h : Nat) (is : List Nat) (extra : Bytes) :
    (eval H (runLevels h (live (layer H leaves n) is)
      ((construct H leaves n h is).2 ++ extra))).2 =
      some ((construct H leaves n h is).1, extra) := by
  induction h generalizing n is with
  | zero => rfl
  | succ h ih =>
    simp only [construct, List.append_assoc, runLevels, eval_bind]
    have len : (live (layer H leaves n) is).length = is.length := List.length_map ..
    rw [len, HonestSparseLevel.run_construct, HonestSparseTree.level_tree]
    exact ih _ _

/-- No root, run or authentication conclusion is supplied as a premise. -/
theorem honest_root (H : Bytes → State) (leaves : Nat → State)
    (h : Nat) (is : List Nat) (nonempty : is ≠ [])
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 2^h) :
    ∃ nodes : Bytes, nodes.length = 32*nodeCount h is ∧
      (eval H (runLevels h (live leaves is) nodes)).2 =
        some ([(0,layer H leaves h 0)], []) := by
  refine ⟨(construct H leaves 0 h is).2, construct_length H leaves 0 h is, ?_⟩
  have hr := run_construct H leaves 0 h is []
  rw [List.append_nil, construct_root, frontier_root h is nonempty sorted bound] at hr
  simpa only [layer, Nat.zero_add, live, List.map_cons, List.map_nil] using hr

#print axioms frontier_root
#print axioms construct_root
#print axioms construct_length
#print axioms run_construct
#print axioms honest_root
end AspisRefine.HonestSparseRoot

```

## AspisHonestSparseTree

Source SHA256 `d8af87919f2bde7a291da986a2c5d3f7c6f1426903307eb0373a4ed39a259a9d`; clean attempt `P1-PARSE-r28-tree-3`.

`lean/refine/AspisHonestSparseTree.lean:22`

```lean
theorem live_indices (value : Nat → State) (is : List Nat) :
    (live value is).map Prod.fst = is
```

`lean/refine/AspisHonestSparseTree.lean:26`

```lean
theorem parent (H : Bytes → State) (leaves : Nat → State) (n i : Nat) :
    H (BinMerkle32Path.nodeInput
      (if i % 2 = 0 then children (layer H leaves n i) (layer H leaves n (siblingIndex i))
        else children (layer H leaves n (siblingIndex i)) (layer H leaves n i))) =
      layer H leaves (n+1) (i/2)
```

`lean/refine/AspisHonestSparseTree.lean:40`

```lean
theorem level_tree (H : Bytes → State) (leaves : Nat → State)
    (n fuel : Nat) (is : List Nat) :
    (HonestSparseLevel.construct H (fun i => layer H leaves n (siblingIndex i))
      fuel (live (layer H leaves n) is)).1 =
    live (layer H leaves (n+1)) (countLevel fuel is).1
```

Complete definitions and proof context:

```lean
import AspisHonestSparseLevels
import AspisHonestSparseIndices

/-! The sparse constructor authenticates a single, query-independent full tree.
Layers are symbolic functions, never enumerated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSparseTree
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.OraclePortFrozenOrder AspisR1.OracleDecisionMultiTree
attribute [local instance] Classical.propDecidable

def layer (H : Bytes → State) (leaves : Nat → State) : Nat → Nat → State
  | 0, i => leaves i
  | n+1, i => H (BinMerkle32Path.nodeInput
      (children (layer H leaves n (2*i)) (layer H leaves n (2*i+1))))

def siblingIndex (i : Nat) : Nat := if i % 2 = 0 then i+1 else i-1

def live (value : Nat → State) (is : List Nat) : Live := is.map (fun i => (i,value i))

theorem live_indices (value : Nat → State) (is : List Nat) :
    (live value is).map Prod.fst = is := by
  simp only [live, List.map_map, Function.comp_def, List.map_id']

theorem parent (H : Bytes → State) (leaves : Nat → State) (n i : Nat) :
    H (BinMerkle32Path.nodeInput
      (if i % 2 = 0 then children (layer H leaves n i) (layer H leaves n (siblingIndex i))
        else children (layer H leaves n (siblingIndex i)) (layer H leaves n i))) =
      layer H leaves (n+1) (i/2) := by
  by_cases he : i % 2 = 0
  · have hi : i = 2*(i/2) := by omega
    simp only [he, ite_true, siblingIndex, layer]
    rw [← hi]
  · have hi : i = 2*(i/2)+1 := by omega
    have hs : i-1 = 2*(i/2) := by omega
    simp only [he, ite_false, siblingIndex, layer]
    rw [hs, ← hi]

theorem level_tree (H : Bytes → State) (leaves : Nat → State)
    (n fuel : Nat) (is : List Nat) :
    (HonestSparseLevel.construct H (fun i => layer H leaves n (siblingIndex i))
      fuel (live (layer H leaves n) is)).1 =
    live (layer H leaves (n+1)) (countLevel fuel is).1 := by
  induction fuel generalizing is with
  | zero => rfl
  | succ fuel ih =>
    cases is with
    | nil => rfl
    | cons i rest =>
      cases rest with
      | nil =>
        simp only [live, List.map_cons, List.map_nil, HonestSparseLevel.construct,
          countLevel, Bool.false_eq_true, ite_false]
        rw [parent H leaves n i]
        exact congrArg (List.cons (i/2, layer H leaves (n+1) (i/2))) (ih [])
      | cons j rest =>
        by_cases hp : paired i j
        · have he := hp.1
          have hj : j = i+1 := hp.2
          have hi : i = 2*(i/2) := by omega
          simp only [live, List.map_cons, HonestSparseLevel.construct, countLevel,
            decide_eq_true hp, ite_true, List.drop_succ_cons, List.drop_zero,
            List.head!_cons]
          have eq : H (BinMerkle32Path.nodeInput
              (children (layer H leaves n i) (layer H leaves n j))) =
              layer H leaves (n+1) (i/2) := by
            simp only [layer]
            rw [← hi, hj]
          rw [eq]
          exact congrArg (List.cons (i/2, layer H leaves (n+1) (i/2))) (ih rest)
        · simp only [live, List.map_cons, HonestSparseLevel.construct, countLevel,
            decide_eq_false hp, Bool.false_eq_true, ite_false]
          rw [parent H leaves n i]
          exact congrArg (List.cons (i/2, layer H leaves (n+1) (i/2))) (ih (j::rest))

#print axioms live_indices
#print axioms parent
#print axioms level_tree
end AspisRefine.HonestSparseTree

```

## AspisHonestRound28Audit

Source SHA256 `4eaafdd191aea3ac824ab3b4cde37e5e2bac65638b359eb19a4b61b0eeb5fe1f`; clean attempt `P1-PARSE-r28-audit-1`.

Complete definitions and proof context:

```lean
import AspisHonestSparseBudget
import AspisHonestSparseInPlace
import AspisHonestSparseIndices
import AspisHonestSparseLeaves
import AspisHonestSparseLevel
import AspisHonestSparseLevels
import AspisHonestSparseRoot
import AspisHonestSparseTree

set_option pp.universes true

#check @AspisRefine.HonestSparseBudget.length_bound
#print axioms AspisRefine.HonestSparseBudget.length_bound

#check @AspisRefine.HonestSparseBudget.full_bound
#print axioms AspisRefine.HonestSparseBudget.full_bound

#check @AspisRefine.HonestSparseBudget.split_bound
#print axioms AspisRefine.HonestSparseBudget.split_bound

#check @AspisRefine.HonestSparseBudget.capacity296
#print axioms AspisRefine.HonestSparseBudget.capacity296

#check @AspisRefine.HonestSparseBudget.nodeCount_add
#print axioms AspisRefine.HonestSparseBudget.nodeCount_add

#check @AspisRefine.HonestSparseBudget.nodeCount_singleton
#print axioms AspisRefine.HonestSparseBudget.nodeCount_singleton

#check @AspisRefine.HonestSparseBudget.capacity254
#print axioms AspisRefine.HonestSparseBudget.capacity254

#check @AspisRefine.HonestSparseInPlace.honest_inPlace
#print axioms AspisRefine.HonestSparseInPlace.honest_inPlace

#check @AspisRefine.HonestSparseInPlace.honest_padded
#print axioms AspisRefine.HonestSparseInPlace.honest_padded

#check @AspisRefine.HonestSparseInPlace.honest_capacity296
#print axioms AspisRefine.HonestSparseInPlace.honest_capacity296

#check @AspisRefine.HonestSparseInPlace.honest_capacity254
#print axioms AspisRefine.HonestSparseInPlace.honest_capacity254

#check @AspisRefine.HonestSparseIndices.count_shape
#print axioms AspisRefine.HonestSparseIndices.count_shape

#check @AspisRefine.HonestSparseIndices.count_sorted
#print axioms AspisRefine.HonestSparseIndices.count_sorted

#check @AspisRefine.HonestSparseIndices.count_conservation
#print axioms AspisRefine.HonestSparseIndices.count_conservation

#check @AspisRefine.HonestSparseLeaves.hashLeaves_forward
#print axioms AspisRefine.HonestSparseLeaves.hashLeaves_forward

#check @AspisRefine.HonestSparseLevel.state_prefix
#print axioms AspisRefine.HonestSparseLevel.state_prefix

#check @AspisRefine.HonestSparseLevel.run_construct
#print axioms AspisRefine.HonestSparseLevel.run_construct

#check @AspisRefine.HonestSparseLevel.indices
#print axioms AspisRefine.HonestSparseLevel.indices

#check @AspisRefine.HonestSparseLevels.run_construct
#print axioms AspisRefine.HonestSparseLevels.run_construct

#check @AspisRefine.HonestSparseLevels.bytes_length
#print axioms AspisRefine.HonestSparseLevels.bytes_length

#check @AspisRefine.HonestSparseLevels.padded_length
#print axioms AspisRefine.HonestSparseLevels.padded_length

#check @AspisRefine.HonestSparseLevels.padded_parts
#print axioms AspisRefine.HonestSparseLevels.padded_parts

#check @AspisRefine.HonestSparseRoot.frontier_root
#print axioms AspisRefine.HonestSparseRoot.frontier_root

#check @AspisRefine.HonestSparseRoot.construct_root
#print axioms AspisRefine.HonestSparseRoot.construct_root

#check @AspisRefine.HonestSparseRoot.construct_length
#print axioms AspisRefine.HonestSparseRoot.construct_length

#check @AspisRefine.HonestSparseRoot.run_construct
#print axioms AspisRefine.HonestSparseRoot.run_construct

#check @AspisRefine.HonestSparseRoot.honest_root
#print axioms AspisRefine.HonestSparseRoot.honest_root

#check @AspisRefine.HonestSparseTree.live_indices
#print axioms AspisRefine.HonestSparseTree.live_indices

#check @AspisRefine.HonestSparseTree.parent
#print axioms AspisRefine.HonestSparseTree.parent

#check @AspisRefine.HonestSparseTree.level_tree
#print axioms AspisRefine.HonestSparseTree.level_tree

```

## Elaborated statements and final imported axioms audit

```text
AspisRefine.HonestSparseBudget.length_bound : ∀ (is : List.{0} ℕ) (b : ℕ),
  List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) is →
    (∀ (i : ℕ), Membership.mem.{0, 0} is i → LT.lt.{0} i b) → LE.le.{0} (List.length.{0} is) b
'AspisRefine.HonestSparseBudget.length_bound' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseBudget.full_bound : ∀ (h : ℕ) (is : List.{0} ℕ),
  List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) is →
    (∀ (i : ℕ), Membership.mem.{0, 0} is i → LT.lt.{0} i (HPow.hPow.{0, 0, 0} 2 h)) →
      LE.le.{0} (HAdd.hAdd.{0, 0, 0} (AspisR1.OraclePortFrozenOrder.nodeCount h is) (List.length.{0} is))
        (HPow.hPow.{0, 0, 0} 2 h)
'AspisRefine.HonestSparseBudget.full_bound' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseBudget.split_bound : ∀ (base extra : ℕ) (is : List.{0} ℕ),
  List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) is →
    (∀ (i : ℕ), Membership.mem.{0, 0} is i → LT.lt.{0} i (HPow.hPow.{0, 0, 0} 2 (HAdd.hAdd.{0, 0, 0} base extra))) →
      LE.le.{0}
        (HAdd.hAdd.{0, 0, 0} (AspisR1.OraclePortFrozenOrder.nodeCount (HAdd.hAdd.{0, 0, 0} base extra) is)
          (List.length.{0} is))
        (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} 2 base) (HMul.hMul.{0, 0, 0} extra (List.length.{0} is)))
'AspisRefine.HonestSparseBudget.split_bound' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseBudget.capacity296 : ∀ (is : List.{0} ℕ),
  List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) is →
    (∀ (i : ℕ), Membership.mem.{0, 0} is i → LT.lt.{0} i 262144) →
      LE.le.{0} (List.length.{0} is) 22 → LE.le.{0} (AspisR1.OraclePortFrozenOrder.nodeCount 18 is) 296
'AspisRefine.HonestSparseBudget.capacity296' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseBudget.nodeCount_add : ∀ (h k : ℕ) (is : List.{0} ℕ),
  Eq.{1} (AspisR1.OraclePortFrozenOrder.nodeCount (HAdd.hAdd.{0, 0, 0} h k) is)
    (HAdd.hAdd.{0, 0, 0} (AspisR1.OraclePortFrozenOrder.nodeCount h is)
      (AspisR1.OraclePortFrozenOrder.nodeCount k (AspisRefine.HonestSparseRoot.frontier h is)))
'AspisRefine.HonestSparseBudget.nodeCount_add' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseBudget.nodeCount_singleton : ∀ (h i : ℕ),
  Eq.{1} (AspisR1.OraclePortFrozenOrder.nodeCount h (List.cons.{0} i List.nil.{0})) h
'AspisRefine.HonestSparseBudget.nodeCount_singleton' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseBudget.capacity254 : ∀ (is : List.{0} ℕ),
  Ne.{1} is List.nil.{0} →
    List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) is →
      (∀ (i : ℕ), Membership.mem.{0, 0} is i → LT.lt.{0} i 65536) →
        LE.le.{0} (List.length.{0} is) 22 → LE.le.{0} (AspisR1.OraclePortFrozenOrder.nodeCount 18 is) 254
'AspisRefine.HonestSparseBudget.capacity254' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseInPlace.honest_inPlace : ∀
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (leaves : ℕ → AspisV8R19.SourceDuplexStep.State) (is : List.{0} ℕ),
  Ne.{1} is List.nil.{0} →
    List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) is →
      (∀ (i : ℕ), Membership.mem.{0, 0} is i → LT.lt.{0} i 262144) →
        LE.le.{0} (List.length.{0} is) 22 →
          ∃ nodes,
            Eq.{1} (List.length.{0} nodes) (HMul.hMul.{0, 0, 0} 32 (AspisR1.OraclePortFrozenOrder.nodeCount 18 is)) ∧
              Eq.{1}
                (AspisV8R19.MemoizedProgramLaw.eval H
                    (AspisOneTx.verifyInPlaceB 22 (AspisRefine.HonestSparseTree.layer H leaves 18 0)
                      (AspisRefine.HonestSparseTree.live leaves is) nodes)).2
                true
'AspisRefine.HonestSparseInPlace.honest_inPlace' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseInPlace.honest_padded : ∀
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (leaves : ℕ → AspisV8R19.SourceDuplexStep.State) (is : List.{0} ℕ) (cap : ℕ),
  Ne.{1} is List.nil.{0} →
    List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) is →
      (∀ (i : ℕ), Membership.mem.{0, 0} is i → LT.lt.{0} i 262144) →
        LE.le.{0} (List.length.{0} is) 22 →
          LE.le.{0} (AspisR1.OraclePortFrozenOrder.nodeCount 18 is) cap →
            ∃ slot,
              Eq.{1} (List.length.{0} slot) (HMul.hMul.{0, 0, 0} 32 cap) ∧
                Eq.{1} (List.drop.{0} (HMul.hMul.{0, 0, 0} 32 (AspisR1.OraclePortFrozenOrder.nodeCount 18 is)) slot)
                    (List.replicate.{0}
                      (HMul.hMul.{0, 0, 0} 32 (HSub.hSub.{0, 0, 0} cap (AspisR1.OraclePortFrozenOrder.nodeCount 18 is)))
                      0) ∧
                  Eq.{1}
                    (AspisV8R19.MemoizedProgramLaw.eval H
                        (AspisOneTx.verifyInPlaceB 22 (AspisRefine.HonestSparseTree.layer H leaves 18 0)
                          (AspisRefine.HonestSparseTree.live leaves is)
                          (List.take.{0} (HMul.hMul.{0, 0, 0} 32 (AspisR1.OraclePortFrozenOrder.nodeCount 18 is))
                            slot))).2
                    true
'AspisRefine.HonestSparseInPlace.honest_padded' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseInPlace.honest_capacity296 : ∀
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (leaves : ℕ → AspisV8R19.SourceDuplexStep.State) (is : List.{0} ℕ),
  Ne.{1} is List.nil.{0} →
    List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) is →
      (∀ (i : ℕ), Membership.mem.{0, 0} is i → LT.lt.{0} i 262144) →
        LE.le.{0} (List.length.{0} is) 22 →
          ∃ slot,
            Eq.{1} (List.length.{0} slot) (HMul.hMul.{0, 0, 0} 32 296) ∧
              Eq.{1} (List.drop.{0} (HMul.hMul.{0, 0, 0} 32 (AspisR1.OraclePortFrozenOrder.nodeCount 18 is)) slot)
                  (List.replicate.{0}
                    (HMul.hMul.{0, 0, 0} 32 (HSub.hSub.{0, 0, 0} 296 (AspisR1.OraclePortFrozenOrder.nodeCount 18 is)))
                    0) ∧
                Eq.{1}
                  (AspisV8R19.MemoizedProgramLaw.eval H
                      (AspisOneTx.verifyInPlaceB 22 (AspisRefine.HonestSparseTree.layer H leaves 18 0)
                        (AspisRefine.HonestSparseTree.live leaves is)
                        (List.take.{0} (HMul.hMul.{0, 0, 0} 32 (AspisR1.OraclePortFrozenOrder.nodeCount 18 is))
                          slot))).2
                  true
'AspisRefine.HonestSparseInPlace.honest_capacity296' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseInPlace.honest_capacity254 : ∀
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (leaves : ℕ → AspisV8R19.SourceDuplexStep.State) (is : List.{0} ℕ),
  Ne.{1} is List.nil.{0} →
    List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) is →
      (∀ (i : ℕ), Membership.mem.{0, 0} is i → LT.lt.{0} i 65536) →
        LE.le.{0} (List.length.{0} is) 22 →
          ∃ slot,
            Eq.{1} (List.length.{0} slot) (HMul.hMul.{0, 0, 0} 32 254) ∧
              Eq.{1} (List.drop.{0} (HMul.hMul.{0, 0, 0} 32 (AspisR1.OraclePortFrozenOrder.nodeCount 18 is)) slot)
                  (List.replicate.{0}
                    (HMul.hMul.{0, 0, 0} 32 (HSub.hSub.{0, 0, 0} 254 (AspisR1.OraclePortFrozenOrder.nodeCount 18 is)))
                    0) ∧
                Eq.{1}
                  (AspisV8R19.MemoizedProgramLaw.eval H
                      (AspisOneTx.verifyInPlaceB 22 (AspisRefine.HonestSparseTree.layer H leaves 18 0)
                        (AspisRefine.HonestSparseTree.live leaves is)
                        (List.take.{0} (HMul.hMul.{0, 0, 0} 32 (AspisR1.OraclePortFrozenOrder.nodeCount 18 is))
                          slot))).2
                  true
'AspisRefine.HonestSparseInPlace.honest_capacity254' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseIndices.count_shape : ∀ (fuel : ℕ) (is : List.{0} ℕ),
  LE.le.{0} (List.length.{0} is) fuel →
    LE.le.{0} (List.length.{0} (AspisR1.OraclePortFrozenOrder.countLevel fuel is).1) (List.length.{0} is) ∧
      (Eq.{1} (AspisR1.OraclePortFrozenOrder.countLevel fuel is).1 List.nil.{0} ↔ Eq.{1} is List.nil.{0}) ∧
        ∀ (p : ℕ),
          Membership.mem.{0, 0} (AspisR1.OraclePortFrozenOrder.countLevel fuel is).1 p →
            ∃ i, Membership.mem.{0, 0} is i ∧ Eq.{1} p (HDiv.hDiv.{0, 0, 0} i 2)
'AspisRefine.HonestSparseIndices.count_shape' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseIndices.count_sorted : ∀ (fuel : ℕ) (is : List.{0} ℕ),
  LE.le.{0} (List.length.{0} is) fuel →
    List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) is →
      List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) (AspisR1.OraclePortFrozenOrder.countLevel fuel is).1
'AspisRefine.HonestSparseIndices.count_sorted' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseIndices.count_conservation : ∀ (fuel : ℕ) (is : List.{0} ℕ),
  LE.le.{0} (List.length.{0} is) fuel →
    Eq.{1} (HAdd.hAdd.{0, 0, 0} (AspisR1.OraclePortFrozenOrder.countLevel fuel is).2 (List.length.{0} is))
      (HMul.hMul.{0, 0, 0} 2 (List.length.{0} (AspisR1.OraclePortFrozenOrder.countLevel fuel is).1))
'AspisRefine.HonestSparseIndices.count_conservation' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseLeaves.hashLeaves_forward : ∀
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (p : AspisR1.OraclePortCompactDraft.Parsed)
  (q : Fin 22 → Fin 262144) (kind : ℕ) (ps : List.{0} ℕ) (rev : AspisR1.OraclePortFrozenOrder.Live),
  List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) (List.map.{0, 0} (AspisR1.OraclePortSelectedDraft.index q kind) ps) →
    (∀ (pos : ℕ),
        Membership.mem.{0, 0} ps pos →
          ∀ (e : Prod.{0, 0} ℕ AspisV8R19.SourceDuplexStep.State),
            Membership.mem.{0, 0} rev e → LT.lt.{0} e.1 (AspisR1.OraclePortSelectedDraft.index q kind pos)) →
      Eq.{1} (AspisV8R19.MemoizedProgramLaw.eval H (AspisR1.OraclePortFrozenOrder.hashLeaves p q kind ps rev)).2
        (some.{0}
          (HAppend.hAppend.{0, 0, 0} (List.reverse.{0} rev)
            (List.map.{0, 0}
              (fun pos =>
                Prod.mk.{0, 0} (AspisR1.OraclePortSelectedDraft.index q kind pos)
                  (H (AspisR1.OraclePortSelectedDraft.leaf p kind pos)))
              ps)))
'AspisRefine.HonestSparseLeaves.hashLeaves_forward' depends on axioms: [propext, Quot.sound.{u}]
AspisRefine.HonestSparseLevel.state_prefix : ∀ (s : AspisV8R19.SourceDuplexStep.State)
  (tail : AspisV8R19.DuplexFrames.Bytes),
  Eq.{1}
      (AspisR1.SemanticRecordCodec.decodeState
        (List.take.{0} 32 (HAppend.hAppend.{0, 0, 0} (AspisV8R19.SourceDuplexStep.bytes s) tail)))
      (some.{0} s) ∧
    Eq.{1} (List.drop.{0} 32 (HAppend.hAppend.{0, 0, 0} (AspisV8R19.SourceDuplexStep.bytes s) tail)) tail
'AspisRefine.HonestSparseLevel.state_prefix' depends on axioms: [propext, Quot.sound.{u}]
AspisRefine.HonestSparseLevel.run_construct : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (sibling : ℕ → AspisV8R19.SourceDuplexStep.State) (fuel : ℕ) (live : AspisR1.OraclePortFrozenOrder.Live)
  (extra : AspisV8R19.DuplexFrames.Bytes),
  Eq.{1}
    (AspisV8R19.MemoizedProgramLaw.eval H
        (AspisR1.OraclePortFrozenOrder.runLevel fuel live
          (HAppend.hAppend.{0, 0, 0} (AspisRefine.HonestSparseLevel.construct H sibling fuel live).2 extra))).2
    (some.{0} (Prod.mk.{0, 0} (AspisRefine.HonestSparseLevel.construct H sibling fuel live).1 extra))
'AspisRefine.HonestSparseLevel.run_construct' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseLevel.indices : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (sibling : ℕ → AspisV8R19.SourceDuplexStep.State) (fuel : ℕ) (live : AspisR1.OraclePortFrozenOrder.Live),
  Eq.{1} (List.map.{0, 0} Prod.fst.{0, 0} (AspisRefine.HonestSparseLevel.construct H sibling fuel live).1)
      (AspisR1.OraclePortFrozenOrder.countLevel fuel (List.map.{0, 0} Prod.fst.{0, 0} live)).1 ∧
    Eq.{1} (List.length.{0} (AspisRefine.HonestSparseLevel.construct H sibling fuel live).2)
      (HMul.hMul.{0, 0, 0} 32 (AspisR1.OraclePortFrozenOrder.countLevel fuel (List.map.{0, 0} Prod.fst.{0, 0} live)).2)
'AspisRefine.HonestSparseLevel.indices' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseLevels.run_construct : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (sibling : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (h : ℕ) (live : AspisR1.OraclePortFrozenOrder.Live)
  (extra : AspisV8R19.DuplexFrames.Bytes),
  Eq.{1}
    (AspisV8R19.MemoizedProgramLaw.eval H
        (AspisR1.OraclePortFrozenOrder.runLevels h live
          (HAppend.hAppend.{0, 0, 0} (AspisRefine.HonestSparseLevels.construct H sibling h live).2 extra))).2
    (some.{0} (Prod.mk.{0, 0} (AspisRefine.HonestSparseLevels.construct H sibling h live).1 extra))
'AspisRefine.HonestSparseLevels.run_construct' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseLevels.bytes_length : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (sibling : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (h : ℕ) (live : AspisR1.OraclePortFrozenOrder.Live),
  Eq.{1} (List.length.{0} (AspisRefine.HonestSparseLevels.construct H sibling h live).2)
    (HMul.hMul.{0, 0, 0} 32 (AspisR1.OraclePortFrozenOrder.nodeCount h (List.map.{0, 0} Prod.fst.{0, 0} live)))
'AspisRefine.HonestSparseLevels.bytes_length' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseLevels.padded_length : ∀ (cap : ℕ) (nodes : AspisV8R19.DuplexFrames.Bytes),
  LE.le.{0} (List.length.{0} nodes) (HMul.hMul.{0, 0, 0} 32 cap) →
    Eq.{1} (List.length.{0} (AspisRefine.HonestSparseLevels.padded cap nodes)) (HMul.hMul.{0, 0, 0} 32 cap)
'AspisRefine.HonestSparseLevels.padded_length' depends on axioms: [propext, Quot.sound.{u}]
AspisRefine.HonestSparseLevels.padded_parts : ∀ (cap count : ℕ) (nodes : AspisV8R19.DuplexFrames.Bytes),
  Eq.{1} (List.length.{0} nodes) (HMul.hMul.{0, 0, 0} 32 count) →
    LE.le.{0} count cap →
      Eq.{1} (List.take.{0} (HMul.hMul.{0, 0, 0} 32 count) (AspisRefine.HonestSparseLevels.padded cap nodes)) nodes ∧
        Eq.{1} (List.drop.{0} (HMul.hMul.{0, 0, 0} 32 count) (AspisRefine.HonestSparseLevels.padded cap nodes))
          (List.replicate.{0} (HMul.hMul.{0, 0, 0} 32 (HSub.hSub.{0, 0, 0} cap count)) 0)
'AspisRefine.HonestSparseLevels.padded_parts' depends on axioms: [propext, Quot.sound.{u}]
AspisRefine.HonestSparseRoot.frontier_root : ∀ (h : ℕ) (is : List.{0} ℕ),
  Ne.{1} is List.nil.{0} →
    List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) is →
      (∀ (i : ℕ), Membership.mem.{0, 0} is i → LT.lt.{0} i (HPow.hPow.{0, 0, 0} 2 h)) →
        Eq.{1} (AspisRefine.HonestSparseRoot.frontier h is) (List.cons.{0} 0 List.nil.{0})
'AspisRefine.HonestSparseRoot.frontier_root' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseRoot.construct_root : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (leaves : ℕ → AspisV8R19.SourceDuplexStep.State) (n h : ℕ) (is : List.{0} ℕ),
  Eq.{1} (AspisRefine.HonestSparseRoot.construct H leaves n h is).1
    (AspisRefine.HonestSparseTree.live (AspisRefine.HonestSparseTree.layer H leaves (HAdd.hAdd.{0, 0, 0} n h))
      (AspisRefine.HonestSparseRoot.frontier h is))
'AspisRefine.HonestSparseRoot.construct_root' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseRoot.construct_length : ∀
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (leaves : ℕ → AspisV8R19.SourceDuplexStep.State) (n h : ℕ) (is : List.{0} ℕ),
  Eq.{1} (List.length.{0} (AspisRefine.HonestSparseRoot.construct H leaves n h is).2)
    (HMul.hMul.{0, 0, 0} 32 (AspisR1.OraclePortFrozenOrder.nodeCount h is))
'AspisRefine.HonestSparseRoot.construct_length' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseRoot.run_construct : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (leaves : ℕ → AspisV8R19.SourceDuplexStep.State) (n h : ℕ) (is : List.{0} ℕ) (extra : AspisV8R19.DuplexFrames.Bytes),
  Eq.{1}
    (AspisV8R19.MemoizedProgramLaw.eval H
        (AspisR1.OraclePortFrozenOrder.runLevels h
          (AspisRefine.HonestSparseTree.live (AspisRefine.HonestSparseTree.layer H leaves n) is)
          (HAppend.hAppend.{0, 0, 0} (AspisRefine.HonestSparseRoot.construct H leaves n h is).2 extra))).2
    (some.{0} (Prod.mk.{0, 0} (AspisRefine.HonestSparseRoot.construct H leaves n h is).1 extra))
'AspisRefine.HonestSparseRoot.run_construct' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseRoot.honest_root : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (leaves : ℕ → AspisV8R19.SourceDuplexStep.State) (h : ℕ) (is : List.{0} ℕ),
  Ne.{1} is List.nil.{0} →
    List.Pairwise.{0} (fun x1 x2 => LT.lt.{0} x1 x2) is →
      (∀ (i : ℕ), Membership.mem.{0, 0} is i → LT.lt.{0} i (HPow.hPow.{0, 0, 0} 2 h)) →
        ∃ nodes,
          Eq.{1} (List.length.{0} nodes) (HMul.hMul.{0, 0, 0} 32 (AspisR1.OraclePortFrozenOrder.nodeCount h is)) ∧
            Eq.{1}
              (AspisV8R19.MemoizedProgramLaw.eval H
                  (AspisR1.OraclePortFrozenOrder.runLevels h (AspisRefine.HonestSparseTree.live leaves is) nodes)).2
              (some.{0}
                (Prod.mk.{0, 0}
                  (List.cons.{0} (Prod.mk.{0, 0} 0 (AspisRefine.HonestSparseTree.layer H leaves h 0)) List.nil.{0})
                  List.nil.{0}))
'AspisRefine.HonestSparseRoot.honest_root' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestSparseTree.live_indices : ∀ (value : ℕ → AspisV8R19.SourceDuplexStep.State) (is : List.{0} ℕ),
  Eq.{1} (List.map.{0, 0} Prod.fst.{0, 0} (AspisRefine.HonestSparseTree.live value is)) is
'AspisRefine.HonestSparseTree.live_indices' depends on axioms: [propext, Quot.sound.{u}]
AspisRefine.HonestSparseTree.parent : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (leaves : ℕ → AspisV8R19.SourceDuplexStep.State) (n i : ℕ),
  Eq.{1}
    (H
      (AspisR1.BinMerkle32Path.nodeInput
        (ite.{1} (Eq.{1} (HMod.hMod.{0, 0, 0} i 2) 0)
          (AspisR1.OracleDecisionMultiTree.children (AspisRefine.HonestSparseTree.layer H leaves n i)
            (AspisRefine.HonestSparseTree.layer H leaves n (AspisRefine.HonestSparseTree.siblingIndex i)))
          (AspisR1.OracleDecisionMultiTree.children
            (AspisRefine.HonestSparseTree.layer H leaves n (AspisRefine.HonestSparseTree.siblingIndex i))
            (AspisRefine.HonestSparseTree.layer H leaves n i)))))
    (AspisRefine.HonestSparseTree.layer H leaves (HAdd.hAdd.{0, 0, 0} n 1) (HDiv.hDiv.{0, 0, 0} i 2))
'AspisRefine.HonestSparseTree.parent' depends on axioms: [propext, Quot.sound.{u}]
AspisRefine.HonestSparseTree.level_tree : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (leaves : ℕ → AspisV8R19.SourceDuplexStep.State) (n fuel : ℕ) (is : List.{0} ℕ),
  Eq.{1}
    (AspisRefine.HonestSparseLevel.construct H
        (fun i => AspisRefine.HonestSparseTree.layer H leaves n (AspisRefine.HonestSparseTree.siblingIndex i)) fuel
        (AspisRefine.HonestSparseTree.live (AspisRefine.HonestSparseTree.layer H leaves n) is)).1
    (AspisRefine.HonestSparseTree.live (AspisRefine.HonestSparseTree.layer H leaves (HAdd.hAdd.{0, 0, 0} n 1))
      (AspisR1.OraclePortFrozenOrder.countLevel fuel is).1)
'AspisRefine.HonestSparseTree.level_tree' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]

```
