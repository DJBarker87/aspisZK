import R0P.Core

/-! G1, pinned ebe7cbcdc315cde4f483f47a79262b8010984e98.
Source T = crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs.
Production cfg(not(feature="pool-v1-pair-forest-packed-range-audit"));
35 contributions at scalar slots 49–83, before packing. The two padding
residuals at slots 80–81 are retained: bits plus reconstruction alone do not
imply this family's range constraints. See the G1 finding in LOG.md. -/
set_option autoImplicit false
namespace R0P
variable {K : Type} [Field K]

/-- T:167–173, reconstruct_10. The nine reverse fold iterations are
written in order, preserving acc.add(acc).add(bit) without simplification. -/
def valueReconstruct10 (view : Fin 16 → K) : K :=
  let acc := view 9
  let acc := acc + acc + view 8
  let acc := acc + acc + view 7
  let acc := acc + acc + view 6
  let acc := acc + acc + view 5
  let acc := acc + acc + view 4
  let acc := acc + acc + view 3
  let acc := acc + acc + view 2
  let acc := acc + acc + view 1
  let acc := acc + acc + view 0
  acc

/-- T:477–502, unweighted range array in literal lane order, including
both zero-padding cells. square is written as ^2, with subtraction unchanged. -/
def valueRange (o : Openings K) : List K :=
  List.ofFn (fun i : Fin 10 => (o.z (i.castAdd 6))^2 - o.z (i.castAdd 6)) ++
  List.ofFn (fun i : Fin 10 => (o.succ (i.castAdd 6))^2 - o.succ (i.castAdd 6)) ++
  List.ofFn (fun i : Fin 10 => (o.xor12 (i.castAdd 6))^2 - o.xor12 (i.castAdd 6)) ++
  [o.z 10 - ((valueReconstruct10 o.z + valueReconstruct10 o.succ * (1024 : K)) +
      valueReconstruct10 o.xor12 * (1048576 : K)), o.succ 10, o.xor12 10]

/-- Relayer v2, `fee_conservation.rs` `partial_bit_cell`: bit `b` of the 30-bit partial
(input minus first output) lives in the cells z[3+b] (b < 10), succ_z[b-8] (10 <= b < 24),
xor12_z[b-14] (24 <= b < 30) of the conservation row (value-auxiliary row +6, its successor +7
and its xor-12 partner +10); the cells are otherwise unused. -/
def feeBit (o : Openings K) (b : Nat) : K :=
  if b < 10 then (if h : 3 + b < 16 then o.z ⟨3 + b, h⟩ else 0)
  else if b < 24 then (if h : b - 8 < 16 then o.succ ⟨b - 8, h⟩ else 0)
  else (if h : b - 14 < 16 then o.xor12 ⟨b - 14, h⟩ else 0)

/-- Relayer v2, `fee_conservation.rs` `partial_range` (31 lanes): 30 bit lanes and the
reconstruction of the partial `z[2]` from its bits. -/
def feePartialRange (o : Openings K) : List K :=
  List.ofFn fun j : Fin 31 =>
    if j.val < 30 then feeBit o j.val ^ 2 - feeBit o j.val
    else o.z 2 - ∑ b ∈ Finset.range 30, feeBit o b * 2 ^ b

/-- T:59,466–519, add_value_lanes (relayer v2 form). The source's initial zero and left-to-right
selector addition are retained.  The 31 partial lanes are added into the same packed scalar
slots 49.. as the range lanes (`add_preweighted(packed, 49, &partial)`): the range selector and
the conservation selector are indicators of disjoint rows, so slot `j` carries
`range_selector * range_j + conservation_selector * partial_j`.  The second conservation
lane subtracts the public fee. -/
def valueFamily : Family K where
  residuals := fun pub o sel =>
    let valueSelectors : Fin 3 → K := ![sel (16*63+0), sel (16*63+2), sel (16*63+4)]
    let rangeSelector := ((0 + valueSelectors 0) + valueSelectors 1) + valueSelectors 2
    let conservationSelector := sel (16*63+6)
    (List.ofFn fun j : Fin 33 =>
        rangeSelector * (valueRange o).getD j 0 +
          conservationSelector * (feePartialRange o).getD j 0) ++
      [conservationSelector * ((o.z 0-o.z 1)-o.z 2),
       conservationSelector * ((o.succ 0-o.succ 1) - (pub.fee_amount.val : K))]

theorem value_reconstruct10_eq (view : Fin 16 → K) :
    valueReconstruct10 view = view 0 + 2 * view 1 + 4 * view 2 + 8 * view 3 + 16 * view 4 + 32 * view 5 + 64 * view 6 + 128 * view 7 + 256 * view 8 + 512 * view 9 := by
  dsimp only [valueReconstruct10]
  ring

theorem value_bit_iff (x : K) : x^2-x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [show x^2-x = x*(x-1) by ring, mul_eq_zero, sub_eq_zero]

theorem value_range_zero_iff (o : Openings K) :
    (∀ r ∈ valueRange o, r = 0) ↔
      (∀ i : Fin 10, o.z (i.castAdd 6) = 0 ∨ o.z (i.castAdd 6) = 1) ∧
      (∀ i : Fin 10, o.succ (i.castAdd 6) = 0 ∨ o.succ (i.castAdd 6) = 1) ∧
      (∀ i : Fin 10, o.xor12 (i.castAdd 6) = 0 ∨ o.xor12 (i.castAdd 6) = 1) ∧
      o.z 10 = ((o.z 0 + 2 * o.z 1 + 4 * o.z 2 + 8 * o.z 3 + 16 * o.z 4 + 32 * o.z 5 + 64 * o.z 6 + 128 * o.z 7 + 256 * o.z 8 + 512 * o.z 9) +
        (o.succ 0 + 2 * o.succ 1 + 4 * o.succ 2 + 8 * o.succ 3 + 16 * o.succ 4 + 32 * o.succ 5 + 64 * o.succ 6 + 128 * o.succ 7 + 256 * o.succ 8 + 512 * o.succ 9) * 1024) +
        (o.xor12 0 + 2 * o.xor12 1 + 4 * o.xor12 2 + 8 * o.xor12 3 + 16 * o.xor12 4 + 32 * o.xor12 5 + 64 * o.xor12 6 + 128 * o.xor12 7 + 256 * o.xor12 8 + 512 * o.xor12 9) * 1048576 ∧
      o.succ 10 = 0 ∧ o.xor12 10 = 0 := by
  simp only [valueRange, List.forall_mem_append, List.forall_mem_ofFn_iff,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, and_assoc, value_bit_iff, value_reconstruct10_eq]
  simp only [sub_eq_zero]

theorem value_range_selector (b : Fin 1024) (hb : b = 1008 ∨ b = 1010 ∨ b = 1012) :
    ((0 + rowSel (K := K) b 1008) + rowSel b 1010) + rowSel b 1012 = 1 := by
  rcases hb with rfl | rfl | rfl <;> simp [rowSel]

theorem valueRange_length (o : Openings K) : (valueRange o).length = 33 := by
  simp [valueRange]

theorem feePartialRange_length (o : Openings K) : (feePartialRange o).length = 31 := by
  simp [feePartialRange]

theorem forall_mem_iff_getD (L : List K) (n : Nat) (hL : L.length = n) :
    (∀ r ∈ L, r = 0) ↔ ∀ j : Fin n, L.getD j 0 = 0 := by
  constructor
  · intro h j
    have hj : (j : Nat) < L.length := by omega
    simpa [List.getD_eq_getElem?_getD, hj] using h _ (List.getElem_mem hj)
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have := h ⟨i, by omega⟩
    simpa [List.getD_eq_getElem?_getD, hi] using this

theorem value_holds_rows_iff (pub : Public K) (A : Trace K) :
    Holds valueFamily pub A ↔
      (∀ b : Fin 1024, b = 1008 ∨ b = 1010 ∨ b = 1012 →
        ∀ r ∈ valueRange (rowOpenings A b), r = 0) ∧
      (∀ r ∈ feePartialRange (rowOpenings A 1014), r = 0) ∧
      A 0 1014 = A 1 1014 + A 2 1014 ∧ A 0 1015 = A 1 1015 + (pub.fee_amount.val : K) := by
  change (∀ b, ∀ r ∈
    (List.ofFn fun j : Fin 33 =>
        (((0 + rowSel b 1008) + rowSel b 1010) + rowSel b 1012) *
            (valueRange (rowOpenings A b)).getD j 0 +
          rowSel b 1014 * (feePartialRange (rowOpenings A b)).getD j 0) ++
    [rowSel b 1014 * (((rowOpenings A b).z 0-(rowOpenings A b).z 1)-(rowOpenings A b).z 2),
     rowSel b 1014 * (((rowOpenings A b).succ 0-(rowOpenings A b).succ 1) -
       (pub.fee_amount.val : K))], r = 0) ↔ _
  simp only [List.forall_mem_append, List.forall_mem_ofFn_iff, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b hb
      rw [forall_mem_iff_getD _ 33 (valueRange_length _)]
      intro j
      have h14 : (1014 : Fin 1024) ≠ b := by
        rcases hb with rfl | rfl | rfl <;> decide
      have hj := (h b).1 j
      rwa [value_range_selector b hb, rowSel_ne b 1014 h14, zero_mul, add_zero, one_mul] at hj
    · rw [forall_mem_iff_getD _ 31 (feePartialRange_length _)]
      intro j
      have hj := (h 1014).1 ⟨j.val, by omega⟩
      rw [rowSel_ne 1014 1008 (by decide), rowSel_ne 1014 1010 (by decide),
        rowSel_ne 1014 1012 (by decide), rowSel_self] at hj
      simpa using hj
    · have h1 := (h 1014).2.1
      simpa [rowSel_self, rowOpenings, sub_sub, sub_eq_zero] using h1
    · have h2 := (h 1014).2.2
      simpa [rowSel_self, rowOpenings, succRow, sub_sub, sub_eq_zero] using h2
  · rintro ⟨hrange, hpart, hcon, hcopy⟩ b
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases hb : b = 1008 ∨ b = 1010 ∨ b = 1012
      · have h14 : (1014 : Fin 1024) ≠ b := by
          rcases hb with rfl | rfl | rfl <;> decide
        have hz := (forall_mem_iff_getD _ 33 (valueRange_length _)).mp (hrange b hb) j
        rw [value_range_selector b hb, rowSel_ne b 1014 h14, zero_mul, add_zero, one_mul]
        exact hz
      · by_cases h14 : (1014 : Fin 1024) = b
        · subst b
          have hz := (forall_mem_iff_getD _ 31 (feePartialRange_length _)).mp hpart
          rw [rowSel_ne 1014 1008 (by decide), rowSel_ne 1014 1010 (by decide),
            rowSel_ne 1014 1012 (by decide), rowSel_self]
          by_cases hj : (j : Nat) < 31
          · have := hz ⟨j.val, hj⟩
            simp only [zero_add, zero_mul, one_mul, zero_add] at this ⊢
            exact this
          · have hl : (feePartialRange (rowOpenings A 1014)).getD j 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none
                (by rw [feePartialRange_length]; omega)]
              rfl
            rw [hl]
            simp
        · have h0 : (1008 : Fin 1024) ≠ b := fun h => hb (Or.inl h.symm)
          have h1 : (1010 : Fin 1024) ≠ b := fun h => hb (Or.inr (Or.inl h.symm))
          have h2 : (1012 : Fin 1024) ≠ b := fun h => hb (Or.inr (Or.inr h.symm))
          rw [rowSel_ne b 1008 h0, rowSel_ne b 1010 h1, rowSel_ne b 1012 h2,
            rowSel_ne b 1014 h14]
          simp
    · by_cases hb : (1014 : Fin 1024) = b
      · subst b
        simpa [rowSel_self, rowOpenings, sub_sub, sub_eq_zero] using hcon
      · rw [rowSel_ne b 1014 hb, zero_mul]
    · by_cases hb : (1014 : Fin 1024) = b
      · subst b
        simpa [rowSel_self, rowOpenings, succRow, sub_sub, sub_eq_zero] using hcopy
      · rw [rowSel_ne b 1014 hb, zero_mul]

theorem bits_sum_nat (f : Nat → K) (n : Nat) (hf : ∀ b, b < n → f b = 0 ∨ f b = 1) :
    ∃ p : Nat, p < 2 ^ n ∧ ∑ b ∈ Finset.range n, f b * 2 ^ b = (p : K) := by
  induction n with
  | zero => exact ⟨0, by norm_num, by simp⟩
  | succ n ih =>
      obtain ⟨p, hp, hs⟩ := ih (fun b hb => hf b (by omega))
      rw [Finset.sum_range_succ, hs]
      rcases hf n (by omega) with h0 | h1
      · refine ⟨p, ?_, ?_⟩
        · calc p < 2 ^ n := hp
            _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        · rw [h0]; simp
      · refine ⟨p + 2 ^ n, ?_, ?_⟩
        · rw [pow_succ]; omega
        · rw [h1]; push_cast; ring

/-- Relayer v2: the partial lanes force the partial `z[2]` to be a natural number below 2^30. -/
theorem feePartialRange_nat (o : Openings K) (h : ∀ r ∈ feePartialRange o, r = 0) :
    ∃ p : Nat, p < 2 ^ 30 ∧ o.z 2 = (p : K) := by
  have hl := List.forall_mem_ofFn_iff.mp h
  have hbit : ∀ b, b < 30 → feeBit o b = 0 ∨ feeBit o b = 1 := by
    intro b hb
    have := hl ⟨b, by omega⟩
    simp only [hb, if_true] at this
    exact (value_bit_iff _).mp this
  have hsum := hl ⟨30, by omega⟩
  simp only [show ¬ (30 < 30) from by omega, if_false] at hsum
  obtain ⟨p, hp, hs⟩ := bits_sum_nat (fun b => feeBit o b) 30 hbit
  refine ⟨p, hp, ?_⟩
  rw [← hs]
  exact sub_eq_zero.mp hsum

/-- All range equations, with the source's two padding equations included.
G1(a) without the last two conjuncts is false; LOG.md supplies a counterexample.
Relayer v2: the partial range lanes and the fee-bearing second conservation equation are new. -/
theorem value_holds_iff (pub : Public K) (A : Trace K) :
    Holds valueFamily pub A ↔
      (∀ b : Fin 1024, b = 1008 ∨ b = 1010 ∨ b = 1012 →
      (∀ i : Fin 10, A (i.castAdd 19) b = 0 ∨ A (i.castAdd 19) b = 1) ∧
      (∀ i : Fin 10, A (i.castAdd 19) (succRow b) = 0 ∨ A (i.castAdd 19) (succRow b) = 1) ∧
      (∀ i : Fin 10, A (i.castAdd 19) (xor12Row b) = 0 ∨ A (i.castAdd 19) (xor12Row b) = 1) ∧
      A 10 b = ((A 0 b + 2 * A 1 b + 4 * A 2 b + 8 * A 3 b + 16 * A 4 b + 32 * A 5 b + 64 * A 6 b + 128 * A 7 b + 256 * A 8 b + 512 * A 9 b) +
        (A 0 (succRow b) + 2 * A 1 (succRow b) + 4 * A 2 (succRow b) + 8 * A 3 (succRow b) + 16 * A 4 (succRow b) + 32 * A 5 (succRow b) + 64 * A 6 (succRow b) + 128 * A 7 (succRow b) + 256 * A 8 (succRow b) + 512 * A 9 (succRow b)) * 1024) +
        (A 0 (xor12Row b) + 2 * A 1 (xor12Row b) + 4 * A 2 (xor12Row b) + 8 * A 3 (xor12Row b) + 16 * A 4 (xor12Row b) + 32 * A 5 (xor12Row b) + 64 * A 6 (xor12Row b) + 128 * A 7 (xor12Row b) + 256 * A 8 (xor12Row b) + 512 * A 9 (xor12Row b)) * 1048576 ∧
      A 10 (succRow b) = 0 ∧ A 10 (xor12Row b) = 0) ∧
      (∀ r ∈ feePartialRange (rowOpenings A 1014), r = 0) ∧
      A 0 1014 = A 1 1014 + A 2 1014 ∧ A 0 1015 = A 1 1015 + (pub.fee_amount.val : K) := by
  rw [value_holds_rows_iff]
  simp only [value_range_zero_iff, rowOpenings]
  rfl

#print axioms value_reconstruct10_eq
#print axioms value_bit_iff
#print axioms value_range_zero_iff
#print axioms value_range_selector
#print axioms value_holds_rows_iff
#print axioms value_holds_iff
#print axioms value_holds_rows_iff
#print axioms feePartialRange_nat
end R0P
