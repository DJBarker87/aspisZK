import E2EUtxoConservation

/-! Incremental coverage of the exact checkpoint collision inputs.
This counts candidate pairs, independently of the work of computing their values. -/
set_option autoImplicit false
namespace AspisE2E.HarvestPairs
open AspisE2E.UtxoConservation AspisE2E.MerkleForest

private theorem emptyPairs (d s : Nat) (xs : List DigestM31) (h : xs.length ≤ s) :
    subtreeCompressPairs d s xs = subtreeCompressPairs d 0 [] := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    rw [subtreeCompressPairs, ite_eq_left h, subtreeCompressPairs.eq_2 0 [] d, ite_eq_left (by simp),
      ih [] (by simp)]

private theorem child (d s t : Nat) (xs : List DigestM31)
    (pos : t = s ∨ t = s + 2^d) :
    subtreeCompressPairs d t xs ⊆ subtreeCompressPairs (d+1) s xs := by
  rw [subtreeCompressPairs.eq_2]
  split
  next h =>
    rw [emptyPairs d t xs (by rcases pos with rfl | rfl; exact h; exact Nat.le_trans h (Nat.le_add_right _ _)), emptyPairs d s [] (by simp)]
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  next =>
    intro p hp
    apply List.mem_cons_of_mem
    apply List.mem_append.mpr
    rcases pos with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr hp

private theorem stable (d s : Nat) (xs : List DigestM31) (x : DigestM31)
    (h : s + 2^d ≤ xs.length ∨ xs.length < s) :
    subtreeCompressPairs d s (xs ++ [x]) = subtreeCompressPairs d s xs := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rcases h with h | h
    · rw [pow_succ] at h
      have hp : 0 < 2^d := by positivity
      rw [subtreeCompressPairs, ite_eq_right (by simp only [List.length_append, List.length_singleton]; omega),
          subtreeCompressPairs.eq_2 s xs d, ite_eq_right (by omega),
          subtreeAt_append_of_le _ _ _ _ _ _ (by omega),
          subtreeAt_append_of_le _ _ _ _ _ _ (by omega),
          ih s (Or.inl (by omega)), ih (s+2^d) (Or.inl (by omega))]
    · rw [emptyPairs _ _ _ (by simp only [List.length_append, List.length_singleton]; omega),
          emptyPairs (d+1) s xs (by omega)]

theorem appendCover (d s : Nat) (xs : List DigestM31) (x : DigestM31) :
    ∃ extra : List (DigestM31 × DigestM31), extra.length ≤ d ∧
      subtreeCompressPairs d s (xs ++ [x]) ⊆ extra ++ subtreeCompressPairs d s xs := by
  induction d generalizing s with
  | zero => exact ⟨[], Nat.le_refl _, List.Subset.refl _⟩
  | succ d ih =>
    by_cases outside : s + 2^(d+1) ≤ xs.length ∨ xs.length < s
    · rw [stable _ _ _ _ outside]
      exact ⟨[], Nat.zero_le _, List.Subset.refl _⟩
    rw [pow_succ] at outside
    have inside : ¬ (xs ++ [x]).length ≤ s := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [subtreeCompressPairs, ite_eq_right inside]
    let t := if xs.length < s + 2^d then s else s + 2^d
    obtain ⟨more, size, cover⟩ := ih t
    refine ⟨(subtreeAt nodeCompress emptyLeaf d s (xs ++ [x]),
      subtreeAt nodeCompress emptyLeaf d (s + 2^d) (xs ++ [x])) :: more, Nat.succ_le_succ size, ?_⟩
    apply List.cons_subset_cons
    intro p hp
    have lift : p ∈ subtreeCompressPairs d t (xs ++ [x]) →
        p ∈ more ++ subtreeCompressPairs (d+1) s xs := by
      intro hit
      rcases List.mem_append.mp (cover hit) with a | b
      · exact List.mem_append.mpr (Or.inl a)
      · exact List.mem_append.mpr (Or.inr (child d s t xs (by unfold t; split <;> simp) b))
    rcases List.mem_append.mp hp with left | right
    · by_cases h : xs.length < s + 2^d
      · exact lift (by simpa only [t, ite_eq_left h] using left)
      · rw [stable _ _ _ _ (Or.inl (by omega))] at left
        exact List.mem_append.mpr (Or.inr (child d s s xs (Or.inl rfl) left))
    · by_cases h : xs.length < s + 2^d
      · rw [stable _ _ _ _ (Or.inr h)] at right
        exact List.mem_append.mpr (Or.inr (child d s _ xs (Or.inr rfl) right))
      · exact lift (by simpa only [t, ite_eq_right h] using right)

private def topPairs (laneLeaves : Fin 8 → List DigestM31) : List (DigestM31 × DigestM31) :=
  let r : Fin 8 → DigestM31 := fun i => subtreeAt nodeCompress emptyLeaf 20 0 (laneLeaves i)
  let l0 := nodeCompress (r ⟨0, by decide⟩) (r ⟨1, by decide⟩)
  let l1 := nodeCompress (r ⟨2, by decide⟩) (r ⟨3, by decide⟩)
  let l2 := nodeCompress (r ⟨4, by decide⟩) (r ⟨5, by decide⟩)
  let l3 := nodeCompress (r ⟨6, by decide⟩) (r ⟨7, by decide⟩)
  let m0 := nodeCompress l0 l1
  let m1 := nodeCompress l2 l3
  let superPairs :=
    [(zeroDigest, zeroDigest),
     (m0, m1), (l0, l1), (l2, l3),
     (r ⟨0, by decide⟩, r ⟨1, by decide⟩),
     (r ⟨2, by decide⟩, r ⟨3, by decide⟩),
     (r ⟨4, by decide⟩, r ⟨5, by decide⟩),
     (r ⟨6, by decide⟩, r ⟨7, by decide⟩)]
  superPairs

abbrev Forest := Fin 8 → List DigestM31

theorem checkpointCover (before after : Forest) (lane : Fin 8) (leaf : DigestM31)
    (same : ∀ i, i ≠ lane → after i = before i)
    (added : after lane = before lane ++ [leaf]) :
    ∃ extra : List (DigestM31 × DigestM31), extra.length ≤ 28 ∧
      forestCompressPairs after ⊆ extra ++ forestCompressPairs before := by
  obtain ⟨more, size, cover⟩ := appendCover 20 0 (before lane) leaf
  refine ⟨topPairs after ++ more, ?_, ?_⟩
  · have top : (topPairs after).length = 8 := rfl
    rw [List.length_append, top]
    omega
  intro p hp
  change p ∈ topPairs after ++ (List.finRange 8).flatMap
    (fun i => subtreeCompressPairs 20 0 (after i)) at hp
  rcases List.mem_append.mp hp with t | h
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl t)))
  obtain ⟨i, hi, hit⟩ := List.mem_flatMap.mp h
  have old : p ∈ subtreeCompressPairs 20 0 (before i) → p ∈ forestCompressPairs before := by
    intro prev
    unfold forestCompressPairs
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, hi, prev⟩))
  apply List.mem_append.mpr
  by_cases he : i = lane
  · subst i
    rw [added] at hit
    rcases List.mem_append.mp (cover hit) with new | prior
    · exact Or.inl (List.mem_append.mpr (Or.inr new))
    · exact Or.inr (old prior)
  · rw [same i he] at hit
    exact Or.inr (old hit)

#print axioms appendCover
#print axioms checkpointCover
end AspisE2E.HarvestPairs
