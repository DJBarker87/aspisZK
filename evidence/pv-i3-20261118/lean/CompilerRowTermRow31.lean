import CompilerRowTermEntry31
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

theorem comp_zero31 (theta : QM31Exact) (copy : Polynomial QM31Exact) (sem pos : Nat → Polynomial QM31Exact)
    (x : QM31Exact) (h0 : copy.eval x = 0) (hs : ∀ i, i < 24 → (sem i).eval x = 0)
    (hp : ∀ i, i < 4 → (pos i).eval x = 0) :
    (compositionPolynomial theta copy sem pos).eval x = 0 := by
  have e1 : ∑ i ∈ Finset.range 24, (sem i).eval x * theta ^ i = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [hs i (Finset.mem_range.mp hi), zero_mul])
  have e2 : ∑ i ∈ Finset.range 4, (pos i).eval x * theta ^ i = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [hp i (Finset.mem_range.mp hi), zero_mul])
  unfold compositionPolynomial weightedFoldPolynomial
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  rw [h0, e1, e2]
  simp

theorem terminal_parts_eval31 (mu : QM31Exact) (eq comp h1 active : Polynomial QM31Exact) (x : QM31Exact)
    (hc : comp.eval x = 0) :
    (terminalPartsPolynomial mu eq comp h1 active).eval x =
      mu * h1.eval x + mu * mu * ((1 - active.eval x) * h1.eval x) := by
  unfold terminalPartsPolynomial
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one]
  rw [hc, mul_zero, zero_add]

/-- The terminal polynomial at a Boolean row whose composition vanishes: only the helper terms remain. -/
theorem terminal_row_eval31 (platform : I1.PlatformWord64) (trailing : StdU16TrailingZerosAdopted16Nov)
    (sp : DigestPublic) (c : aspis_core.state_only_prefix.r0.Challenges) (columns : QColumns)
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (coord i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hcomp : (completeCompositionPolynomial sp c.lambda (absQM31 c.chi) (absQM31 c.theta)
      (actualSelectedPolynomial columns (fun i : Fin 10 => coord i.val)) coord).eval x = 0) :
    (actualTerminalPolynomial sp columns c coord).eval x =
      absQM31 c.mu * colCell23 columns 26 r0 +
      absQM31 c.mu * absQM31 c.mu *
        ((1 - (if (activeRowMasks[r0 / 16]!).val.testBit (r0 % 16) then 1 else 0)) * colCell23 columns 26 r0) := by
  have h26 : (actualSelectedPolynomial columns (fun i : Fin 10 => coord i.val) 26).eval x = colCell23 columns 26 r0 := by
    rw [hph_lane27, claimAt_eval23 columns coord x r0 hr0 hp 0 26 (by omega) (by omega), statementRow23_zero]
  have hact := active_eval_bool26 platform trailing coord x r0 hr0 hp
  have key := terminal_parts_eval31 (absQM31 c.mu)
    (equalityPolynomial (fun i : Fin 10 => absQM31 c.zc[i.val]!) (fun i : Fin 10 => coord i.val))
    (completeCompositionPolynomial sp c.lambda (absQM31 c.chi) (absQM31 c.theta)
      (actualSelectedPolynomial columns (fun i : Fin 10 => coord i.val)) coord)
    (actualSelectedPolynomial columns (fun i : Fin 10 => coord i.val) 26)
    (activePrefixPolynomial (pointHighPolynomial coord) (pointLowPolynomial coord) 64) x hcomp
  rw [h26, hact] at key
  exact key

#print axioms comp_zero31
#print axioms terminal_parts_eval31
#print axioms terminal_row_eval31
end I3
