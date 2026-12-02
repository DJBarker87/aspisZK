import CompilerRowPartialEntry22S7
import I3PartialHypS7
import CompilerRowValueTerminal22
import CompilerRowValueOpenSummand23

/-! The partial block vanishes at every Boolean row, from the bank-level facts `PartialRows22`
and the agreement of the oracle columns with the bank at the 30 partial cells.  Mirrors
`value_range_summand_zero23` (the three older range blocks). -/
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open I2.PartialWriterValueS7Core
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Column agreement at the 30 newly used partial cells (the mask frame must keep them). -/
def ColumnsAgreePartial23 (columns : QColumns) (c : I1.Compilation) : Prop :=
  ∀ b, b < 30 → colCell23 columns (cellOf b).2 (cellOf b).1 =
    baseToQ (absM31 (I2.partialBitWord c b))

theorem partial_bit_eval23 (c : I1.Compilation) (columns : QColumns)
    (hagP : ColumnsAgreePartial23 columns c) (point z succ xor : Nat → Polynomial QM31Exact)
    (x : QM31Exact)
    (hp : ∀ i, i < 10 → (point i).eval x = if (1014 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hs : ∀ i, i < 16 → succ i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i)
    (hx : ∀ i, i < 16 → xor i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 2 i)
    (b : Nat) (hb : b < 30) :
    (partialBitPolynomial z succ xor b).eval x = baseToQ (absM31 (I2.partialBitWord c b)) := by
  have h := hagP b hb
  unfold partialBitPolynomial
  unfold cellOf at h
  by_cases h1 : b < 10
  · rw [if_pos h1, hz _ (by omega), claimAt_eval23 columns point x 1014 (by omega) hp 0 _ (by omega) (by omega),
      statementRow23_zero]
    rw [if_pos h1] at h; exact h
  · by_cases h2 : b < 24
    · rw [if_neg h1, if_pos h2, hs _ (by omega), claimAt_eval23 columns point x 1014 (by omega) hp 1 _ (by omega) (by omega),
        statementRow23_one]
      rw [if_neg h1, if_pos h2] at h
      have e : 2 + b - 10 = b - 8 := by omega
      rw [e]; exact h
    · rw [if_neg h1, if_neg h2, hx _ (by omega), claimAt_eval23 columns point x 1014 (by omega) hp 2 _ (by omega) (by omega),
        statementRow23_two]
      rw [if_neg h1, if_neg h2] at h
      have e : 10 + b - 24 = b - 14 := by omega
      have r : (1014 ^^^ 12) = 1018 := by decide
      rw [e, r]; exact h



theorem partial_block_zero23 (platform : I1.PlatformWord64) (c : I1.Compilation) (columns : QColumns)
    (hag23 : ColumnsAgree23 columns c) (hagP : ColumnsAgreePartial23 columns c)
    (rows : I2.PartialRows22 c)
    (point z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hs : ∀ i, i < 16 → succ i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i)
    (hx : ∀ i, i < 16 → xor i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 2 i) :
    PartialBlockZeroS7 point z succ xor x := by
  intro j hj
  rw [Polynomial.eval_mul]
  unfold valueConservationSelector
  rw [rowSelector_boolean point x r0 hr0 hp, value_conservation_row_val platform]
  by_cases h : r0 = 1014
  · subst h
    have bit := partial_bit_eval23 c columns hagP point z succ xor x hp hz hs hx
    have two : (z 2).eval x = baseToQ (absM31 (I2.bankWord9 c 2 1014)) := by
      rw [hz 2 (by omega), claimAt_eval23 columns point x 1014 (by omega) hp 0 2 (by omega) (by omega),
        statementRow23_zero]
      exact hag23 2 1014 (Or.inr (Or.inl ⟨rfl, by omega⟩))
    rw [if_pos rfl, one_mul]
    unfold partialRangePolynomial
    by_cases h30 : j < 30
    · rw [if_pos h30, Polynomial.eval_sub, Polynomial.eval_pow, bit j h30]
      have := rows.1 j h30
      rw [← map_pow, ← map_sub]
      have h2 : absM31 (I2.partialBitWord c j) ^ 2 - absM31 (I2.partialBitWord c j) = 0 := by
        rw [pow_two]; exact this
      rw [h2, map_zero]
    · by_cases h30' : j = 30
      · rw [if_neg h30, if_pos h30', Polynomial.eval_sub, two, Polynomial.eval_finsetSum]
        have e : ∀ b : Fin 30, (Polynomial.C ((2:QM31Exact) ^ b.val) * partialBitPolynomial z succ xor b.val).eval x =
            baseToQ (absM31 (I2.partialBitWord c b.val) * 2 ^ b.val) := by
          intro b
          rw [Polynomial.eval_mul, Polynomial.eval_C, bit b.val b.isLt, map_mul, map_pow, map_ofNat]
          ring
        simp only [e]
        rw [← map_sum, ← map_sub]
        have hr := rows.2
        have hs : (∑ b : Fin 30, absM31 (I2.partialBitWord c b.val) * 2 ^ b.val) =
            ∑ b ∈ Finset.range 30, absM31 (I2.partialBitWord c b) * 2 ^ b :=
          Finset.sum_range (fun b => absM31 (I2.partialBitWord c b) * 2 ^ b) |>.symm
        rw [hs, hr, map_zero]
      · rw [if_neg h30, if_neg h30']; simp
  · have : ¬ (1014 = r0) := fun e => h e.symm
    simp [this]

#print axioms partial_block_zero23
end I3
end
