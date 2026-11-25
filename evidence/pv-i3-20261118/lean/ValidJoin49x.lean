import ValidJoin49w
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

/-- No all-cell Nat-lift antecedent: each active branch uses only bank cells. -/
theorem poseidon_summand_arbitrary49 (c : I1.Compilation) (hrows : I2.PoseidonRows25 c) (columns : QColumns)
    (hag : ColumnsAgreePoseidon25 columns c)
    (point z succ xor low : Nat → Polynomial QM31Exact) (block : Polynomial QM31Exact)
    (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 912)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hs : ∀ i, i < 16 → succ i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i)
    (hx : ∀ i, i < 16 → xor i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 2 i)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = r0 % 16 then 1 else 0) (g : Nat) (hg : g < 4) :
    (projectedPoseidonPolynomial z succ xor low block g).eval x = 0 := by
  have hr1 : r0 < 1024 := by omega
  have ez : ∀ i, i < 16 → (z i).eval x = colCell23 columns i r0 := by
    intro i hi
    rw [hz i hi, claimAt_eval23 columns point x r0 hr1 hp 0 i (by omega) (by omega), statementRow23_zero]
  have es : ∀ i, i < 16 → (succ i).eval x = colCell23 columns i (r0 + 1) := by
    intro i hi
    rw [hs i hi, claimAt_eval23 columns point x r0 hr1 hp 1 i (by omega) (by omega), statementRow23_one,
      Nat.mod_eq_of_lt (by omega)]
  have ex : ∀ i, i < 16 → (xor i).eval x = colCell23 columns i (r0 ^^^ 12) := by
    intro i hi
    rw [hx i hi, claimAt_eval23 columns point x r0 hr1 hp 2 i (by omega) (by omega), statementRow23_two]
  have hbank : ∀ i r, I2.UsedPoseidonCell25 i r → colCell23 columns i r =
      (((I2.bankWord9 c i r).val : Nat) : QM31Exact) := by
    intro i r hu
    rw [hag i r hu, baseToQ_word]
  obtain ⟨n, t, hn, ht, hrt⟩ : ∃ n t, n < 57 ∧ t < 16 ∧ r0 = 16 * n + t := ⟨r0 / 16, r0 % 16, by omega, by omega, by omega⟩
  have hl' : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0 := by
    intro j hj
    rw [hl j hj]
    have : r0 % 16 = t := by omega
    rw [this]
  by_cases ht0 : t = 0
  · -- local row 0: leading pair; the absorb row r0 xor 12 = r0 + 12 is used
    subst ht0
    have hr0' : r0 = 16 * n := by omega
    have hxor : r0 ^^^ 12 = 16 * n + 12 := by rw [hr0']; exact row_xor12_16n25 n hn
    have hz' : ∀ i, i < 16 → (z i).eval x = (((I2.bankWord9 c i (16 * n)).val : Nat) : QM31Exact) := by
      intro i hi
      rw [ez i hi, hr0']
      exact hbank i _ ⟨hi, by omega, by omega⟩
    have hs' : ∀ i, i < 16 → (succ i).eval x = (((I2.bankWord9 c i (16 * n + 1)).val : Nat) : QM31Exact) := by
      intro i hi
      rw [es i hi, hr0']
      exact hbank i _ ⟨hi, by omega, by omega⟩
    have hx' : ∀ i, i < 16 → (xor i).eval x = (((I2.bankWord9 c i (16 * n + 12)).val : Nat) : QM31Exact) := by
      intro i hi
      rw [ex i hi, hxor]
      exact hbank i _ ⟨hi, by omega, by omega⟩
    apply projected_branch_zero49 z succ xor low block x (fun j => (I2.bankWord9 c j (16 * n)).val)
      (fun j => (I2.bankWord9 c j (16 * n + 1)).val) (fun j => (I2.bankWord9 c j (16 * n + 12)).val) 0
      (by omega) (fun _ => hz') (fun _ => hs') (fun _ => hx') hl'
    · intro _ i hi
      exact (hrows n hn).1 i hi
    · intro h1
      omega
    · exact hg
  · by_cases ht10 : t ≤ 10
    · have hz' : ∀ i, i < 16 → (z i).eval x = (((I2.bankWord9 c i (16 * n + t)).val : Nat) : QM31Exact) := by
        intro i hi
        rw [ez i hi, hrt]
        exact hbank i _ ⟨hi, by omega, by omega⟩
      have hs' : ∀ i, i < 16 → (succ i).eval x =
          (((I2.bankWord9 c i (16 * n + (t + 1))).val : Nat) : QM31Exact) := by
        intro i hi
        rw [es i hi, hrt, show 16 * n + t + 1 = 16 * n + (t + 1) from by omega]
        exact hbank i _ ⟨hi, by omega, by omega⟩
      apply projected_branch_zero49 z succ xor low block x (fun j => (I2.bankWord9 c j (16 * n + t)).val)
        (fun j => (I2.bankWord9 c j (16 * n + (t + 1))).val) (fun _ => 0) t ht (fun _ => hz') (fun _ => hs') (fun h => (ht0 h).elim) hl'
      · intro h0
        exact absurd h0 ht0
      · intro h1 h2 i hi
        exact (hrows n hn).2 t h1 (by omega) i hi
      · exact hg
    · apply projected_branch_zero49 z succ xor low block x (fun _ => 0) (fun _ => 0) (fun _ => 0)
        t ht (fun h => (ht10 h).elim) (fun h => (ht10 h).elim) (fun h => (ht0 h).elim) hl'
      · intro h0
        exact (ht0 h0).elim
      · intro h1 h2
        exact (ht10 h2).elim
      · exact hg

#print axioms poseidon_summand_arbitrary49
end I3
