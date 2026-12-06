import AspisRR217Chain
import AspisNumeric

/-! Round 217, item 2 (route (a)), the size of the per-call charge.

`perCall_closed`: the chain charge of one honest call is
`1795201 * atom + 4 * openingCap + 2 * queryCap`: rows 0 (twice: initialisation frame and row-zero
absorb), 1 .. 25, 26, 27 .. 30, 31, and `capMax = queryCap` for the reseed frame.

`perCall_le_tight`: `perCall <= 16365 / (10^5 * 2^100)`, about `0.16364` units of `2^-100`.
`perCall_ge`: `16363 / (10^5 * 2^100) <= perCall`.  Pure rational arithmetic on the definitions.
The sum over the 72 indices is taken over the abstract values `classCap 0, 1, 26, 27, 31` and
`capMax` first (`sum_v`), and only then are those values evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round217
open AspisR1 AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts AspisPerStep.RowCharge

/-- `chainCap` with the class caps as parameters. -/
def v (a0 a1 a26 oc a31 cm : ℚ) (n : Nat) : ℚ :=
  if n = 0 then a0 else if n = 1 then a0 else if n = 55 then cm
  else if n ≤ 54 then (if n % 2 = 1 then (if n = 53 then a26 else a1) else 0)
  else if n ≤ 64 then (if n % 2 = 0 then (if n = 64 then a31 else oc) else 0) else 0

theorem sum_v (a0 a1 a26 oc a31 cm : ℚ) :
    ((List.range 72).map (v a0 a1 a26 oc a31 cm)).sum =
      2 * a0 + 25 * a1 + a26 + 4 * oc + a31 + cm := by
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, v]
  norm_num
  ring

theorem chainCap_eq_v (n : Nat) : chainCap n =
    v (classCap 0) (classCap 1) (classCap 26) (classCap 27) (classCap 31) capMax n := by
  unfold chainCap v
  by_cases h0 : n = 0
  · simp [h0]
  by_cases h1 : n = 1
  · simp [h1]
  by_cases h55 : n = 55
  · simp [h55]
  rw [if_neg h0, if_neg h1, if_neg h55, if_neg h0, if_neg h1, if_neg h55]
  by_cases hle : n ≤ 54
  · rw [if_pos hle, if_pos hle]
    by_cases hodd : n % 2 = 1
    · rw [if_pos hodd, if_pos hodd]
      by_cases h53 : n = 53
      · subst h53
        rw [if_pos rfl]
      · rw [if_neg h53]
        apply classCap_congr
        have h2 : 0 < (n - 1) / 2 := by omega
        have h3 : (n - 1) / 2 < 26 := by omega
        rw [cls_sem _ h2 h3]
        exact (cls_sem 1 (by omega) (by omega)).symm
    · rw [if_neg hodd, if_neg hodd]
  · rw [if_neg hle, if_neg hle]
    by_cases hb : n ≤ 64
    · rw [if_pos hb, if_pos hb]
      by_cases hev : n % 2 = 0
      · rw [if_pos hev, if_pos hev]
        by_cases h64 : n = 64
        · subst h64
          rw [if_pos rfl]
        · rw [if_neg h64]
          apply classCap_congr
          rw [cls_open _ (by omega) (by omega)]
          exact (cls_open 27 (by omega) (by omega)).symm
      · rw [if_neg hev, if_neg hev]
    · rw [if_neg hb, if_neg hb]

theorem perCall_v : perCall =
    2 * classCap 0 + 25 * classCap 1 + classCap 26 + 4 * classCap 27 + classCap 31 + capMax := by
  unfold perCall
  rw [List.map_congr_left (fun n _ => chainCap_eq_v n)]
  exact sum_v _ _ _ _ _ _

private theorem cc_one' (k : Nat) (hc : cls k = k) (h1 : k ≠ 1) (h27 : k ≠ 27) (h33 : k ≠ 33) :
    classCap k = LiteralClassifier.budget k := by
  unfold classCap
  rw [hc, if_neg h1, if_neg h27, if_neg h33]

theorem perCall_closed : perCall = 1795201 * SemanticBudget.atom +
    4 * OpeningSamplerBound.openingCap + 2 * UnifiedQueryDensity.queryCap := by
  rw [perCall_v]
  have c0 : classCap 0 = LiteralClassifier.budget 0 :=
    cc_one' 0 rfl (by omega) (by omega) (by omega)
  have c1 : classCap 1 = LiteralClassifier.budget 1 := by
    unfold classCap; rw [if_pos (cls_sem 1 (by omega) (by omega))]
  have c26 : classCap 26 = LiteralClassifier.budget 26 :=
    cc_one' 26 rfl (by omega) (by omega) (by omega)
  have c27 : classCap 27 = OpeningSamplerBound.openingCap := by
    unfold classCap
    rw [cls_open 27 (by omega) (by omega), if_neg (by omega), if_pos rfl]
  have c31 : classCap 31 = LiteralClassifier.budget 31 :=
    cc_one' 31 rfl (by omega) (by omega) (by omega)
  rw [c0, c1, c26, c27, c31, AspisNumeric.budget0_eq, AspisNumeric.budget1_eq,
    AspisNumeric.budget26_eq, AspisNumeric.budget31_eq, AspisNumeric.capMax_eq]
  ring

theorem perCall_le_tight : perCall ≤ 16365 / (100000 * 2 ^ 100) := by
  have ho := OpeningSamplerBound.openingCap_lt_two_neg_199
  rw [perCall_closed, AspisNumeric.atom_eq, AspisNumeric.queryCap_eq]
  norm_num at ho ⊢
  linarith

theorem perCall_ge : 16363 / (100000 * 2 ^ 100) ≤ perCall := by
  have ho := AspisNumeric.openingCap_nonneg
  rw [perCall_closed, AspisNumeric.atom_eq, AspisNumeric.queryCap_eq]
  norm_num at ho ⊢
  linarith

#print axioms sum_v
#print axioms chainCap_eq_v
#print axioms perCall_closed
#print axioms perCall_le_tight
#print axioms perCall_ge
end AspisRR.Round217
end
