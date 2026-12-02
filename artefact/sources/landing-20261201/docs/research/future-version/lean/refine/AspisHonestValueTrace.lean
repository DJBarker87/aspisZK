import R0P.Value

/-! Sparse forward assignment for the value-family region of the constructed
2 = 1 + 1 spend. All other rows/columns are preserved. This is not yet a full
semantic trace: later construction must preserve this region when adding the
hash/path/occupancy/copy columns. -/
set_option autoImplicit false
namespace AspisRefine.HonestValueTrace
open R0P
variable {K : Type} [Field K]

/-- Relayer v2: row 1014 column 3 is bit 0 of the partial (1 = 2 - 1); the other 29 partial bit
cells (row 1014 columns 4..12, row 1015 columns 2..15, row 1018 columns 10..15) are zero.
Only eleven columns of the named value/range/conservation rows are set.
The two high chunks and every required range padding cell are explicitly zero. -/
def putValues (A : Trace K) : Trace K := fun c b =>
  if c.val < 11 then
    if b.val = 1008 then
      if c.val = 1 then 1 else if c.val = 10 then 2 else 0
    else if b.val = 1010 ∨ b.val = 1012 then
      if c.val = 0 ∨ c.val = 10 then 1 else 0
    else if b.val = 1009 ∨ b.val = 1011 ∨ b.val = 1013 ∨
        b.val = 1020 ∨ b.val = 1022 ∨ b.val = 1016 then 0
    else if b.val = 1014 then
      if c.val = 0 then 2 else if c.val = 1 ∨ c.val = 2 ∨ c.val = 3 then 1 else 0
    else if b.val = 1015 then
      if c.val = 0 ∨ c.val = 1 then 1 else 0
    else if b.val = 1018 ∧ c.val = 10 then 0
    else A c b
  else if (b.val = 1014 ∧ c.val ≤ 12) ∨ (b.val = 1015 ∧ c.val ≤ 15) ∨
      (b.val = 1018 ∧ c.val ≤ 15) then 0
  else A c b

theorem preserves_high (A : Trace K) (c : Fin 29) (b : Fin 1024) (hc : 16 ≤ c.val) :
    putValues A c b = A c b := by
  have h1 : ¬ c.val < 11 := by omega
  have h2 : ¬ ((b.val = 1014 ∧ c.val ≤ 12) ∨ (b.val = 1015 ∧ c.val ≤ 15) ∨
      (b.val = 1018 ∧ c.val ≤ 15)) := by omega
  simp only [putValues, if_neg h1, if_neg h2]

theorem range_rows (A : Trace K) (b : Fin 1024)
    (hb : b = 1008 ∨ b = 1010 ∨ b = 1012) :
    ∀ r ∈ valueRange (rowOpenings (putValues A) b), r = 0 := by
  rw [value_range_zero_iff]
  rcases hb with rfl | rfl | rfl
  all_goals
    simp [putValues, rowOpenings, succRow, xor12Row]
    refine ⟨?_, ?_, ?_⟩
    all_goals
      intro i
      have hi : i.val < 11 := by omega
      have hne : i.val ≠ 10 := by omega
      simp only [hi, hne, ite_true, ite_false]
      (try split_ifs) <;> simp_all

theorem partial_bits (A : Trace K) (b : Nat) (hb : b < 30) :
    feeBit (rowOpenings (putValues A) 1014) b = if b = 0 then 1 else 0 := by
  interval_cases b <;>
    first
    | rfl
    | simp [feeBit, rowOpenings, putValues, succRow, xor12Row]
    | (norm_num [feeBit, rowOpenings, putValues, succRow, xor12Row])

/-- Relayer v2: the honest assignment carries the partial bits; the fee is zero. -/
theorem value_holds (pub : Public K) (A : Trace K) (hfee : pub.fee_amount.val = 0) :
    Holds valueFamily pub (putValues A) := by
  rw [value_holds_rows_iff]
  refine ⟨range_rows A, ?_, ?_, ?_⟩
  · unfold feePartialRange
    rw [List.forall_mem_ofFn_iff]
    intro j
    by_cases hj : j.val < 30
    · simp only [hj, if_true]
      rw [partial_bits A j.val hj]
      split_ifs <;> simp
    · simp only [hj, if_false]
      have hs : ∑ b ∈ Finset.range 30, feeBit (rowOpenings (putValues A) 1014) b * 2 ^ b = 1 := by
        rw [Finset.sum_eq_single 0]
        · rw [partial_bits A 0 (by omega)]; simp
        · intro b hb hb0
          rw [partial_bits A b (Finset.mem_range.mp hb)]
          simp [hb0]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hs]
      simp [putValues, rowOpenings]
  · simp [putValues]; ring
  · simp [putValues, hfee]

/-- The exact three positive values used by HonestSpend.witness. -/
theorem assigned_values (A : Trace K) :
    putValues A 10 1008 = 2 ∧ putValues A 10 1010 = 1 ∧ putValues A 10 1012 = 1 := by
  simp [putValues]

#print axioms preserves_high
#print axioms range_rows
#print axioms value_holds
#print axioms assigned_values
end AspisRefine.HonestValueTrace
