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
