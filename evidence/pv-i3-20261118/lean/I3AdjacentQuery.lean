import I3BooleanSuffixAdjacency
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

/-- The Boolean query only reads the base at indices strictly below the varying round. -/
theorem booleanSuffixQuery_congr (b1 b2 : Nat → QM31Exact) (round a : Nat) (x : QM31Exact) (i : Nat)
    (h : ∀ j, j < round → b1 j = b2 j) (hi : i < 10 ∨ i ≤ round) :
    booleanSuffixQuery b1 round a x i = booleanSuffixQuery b2 round a x i := by
  unfold booleanSuffixQuery
  by_cases h0 : i = round
  · simp only [h0, if_true]
  · by_cases h1 : round < i ∧ i < 10
    · simp only [h0, if_false, if_pos h1]
    · simp only [h0, if_false, if_neg h1]
      apply h
      omega

/-- Two consecutive rounds read the same physical query point: the earlier round at the
challenge, and the later round at the Boolean sample selected by the upper bit. -/
theorem adjacent_query (base base' : Nat → QM31Exact) (ch : QM31Exact) (r a : Nat) (hr : r < 9)
    (ha : a < 2^(8-r)) (upper : Bool)
    (hb' : ∀ j, j < r+1 → base' j = if j = r then ch else base j) (i : Nat) (hi : i < 10) :
    booleanSuffixQuery base r (if upper then 2^(8-r)+a else a) ch i =
      booleanSuffixQuery base' (r+1) a (if upper then 1 else 0) i := by
  rw [boolean_suffix_adjacency base r a hr ha upper ch i hi]
  apply booleanSuffixQuery_congr
  · intro j hj
    rw [hb' j hj]
  · exact Or.inl hi

#print axioms booleanSuffixQuery_congr
#print axioms adjacent_query
end I3
