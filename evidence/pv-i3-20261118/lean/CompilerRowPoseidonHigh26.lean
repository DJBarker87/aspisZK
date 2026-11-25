import CompilerRowPoseidonPoint25
import I3OracleTerms
import I3CompleteCompositionModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The emitted block-range factor (the 57 Poseidon block selectors) is the indicator of `r0/16 < 57` at a
Boolean row. -/
theorem highRange_boolean26 (point : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1) :
    (highRangePolynomial (pointHighPolynomial point) 0 57).eval x = if r0 / 16 < 57 then 1 else 0 := by
  have hk : ∀ k, k < 57 → (pointHighPolynomial point k).eval x = if k = r0 / 16 then 1 else 0 := by
    intro k hk
    simp only [pointHighPolynomial, selectorTree_eval]
    apply selectorTree_boolean 6 _ (r0 / 16) k (by omega) (by omega)
    intro i hi
    rw [hp i (by omega), bit_high22 r0 i hi]
  unfold highRangePolynomial
  have hsum := map_sum (Polynomial.evalRingHom x) (fun k => pointHighPolynomial point (0 + k)) (Finset.range 57)
  simp only [Polynomial.coe_evalRingHom] at hsum
  rw [hsum]
  have : ∀ k ∈ Finset.range 57, ((pointHighPolynomial point (0 + k)).eval x) = if k = r0 / 16 then 1 else 0 := by
    intro k hk'
    have := hk k (Finset.mem_range.mp hk')
    simpa using this
  rw [Finset.sum_congr rfl this]
  by_cases h : r0 / 16 < 57
  · rw [Finset.sum_ite_eq' (Finset.range 57) (r0 / 16) (fun _ => (1 : QM31Exact))]
    simp [h]
  · simp only [Finset.sum_ite_eq', Finset.mem_range, h, ite_false]

/-- Rows `r0 >= 912`: the block factor vanishes, hence the packed Poseidon summand vanishes, with no hypothesis
on the compiled trace. -/
theorem poseidon_summand_zero_high26 (point z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat)
    (hr0 : r0 < 1024) (h912 : 912 ≤ r0)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1) (g : Nat) :
    (projectedPoseidonPolynomial z succ xor (pointLowPolynomial point)
      (highRangePolynomial (pointHighPolynomial point) 0 57) g).eval x = 0 := by
  unfold projectedPoseidonPolynomial
  rw [Polynomial.eval_mul, highRange_boolean26 point x r0 hr0 hp, if_neg (by omega), zero_mul]

/-- Every Boolean row `r0 < 1024`. -/
theorem poseidon_summand_zero_all26 (c : I1.Compilation) (hrows : I2.PoseidonRows25 c) (columns : QColumns)
    (hag : ColumnsAgreePoseidon25 columns c)
    (hlift : ∀ i r, i < 16 → r < 1024 → ∃ v : Nat, colCell23 columns i r = (v : QM31Exact))
    (point z succ xor : Nat → Polynomial QM31Exact)
    (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hs : ∀ i, i < 16 → succ i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i)
    (hx : ∀ i, i < 16 → xor i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 2 i)
    (g : Nat) (hg : g < 4) :
    (projectedPoseidonPolynomial z succ xor (pointLowPolynomial point)
      (highRangePolynomial (pointHighPolynomial point) 0 57) g).eval x = 0 := by
  by_cases h : r0 < 912
  · exact poseidon_summand_zero_point25 c hrows columns hag hlift point z succ xor x r0 h hp hz hs hx g hg
  · exact poseidon_summand_zero_high26 point z succ xor x r0 hr0 (by omega) hp g

/-- The composition's Poseidon lanes are the oracle's claim polynomials: the selected opening of the oracle's
flattened claims, at statement `w < 3`, lane `i < 16`, is `claimAtPolynomial` of the columns at the point. -/
theorem selected_opening_claim26 (columns : QColumns) (pt : Fin 10 → Polynomial QM31Exact) (w : Nat) (hw : w < 3)
    (i : Nat) (hi : i < 16) :
    selectedOpeningPolynomial (actualSelectedPolynomial columns pt) w i = claimAtPolynomial columns pt w i := by
  unfold selectedOpeningPolynomial guardedPolynomial actualSelectedPolynomial
  rw [if_pos hi]
  show flattenPolynomial (claimAtPolynomial columns pt) (w * 28 + i) = _
  rw [flattenPolynomial_cell _ w i hw (by omega)]

/-- The Poseidon summand of the ORACLE's composition (the lanes are the selected openings of the oracle's
claim polynomials `actualSelectedPolynomial columns pt`, the selectors the emitted point selectors)
vanishes at every Boolean row, for a successful compile return's Poseidon rows and the lifted columns. -/
theorem composition_poseidon_summand_zero26 (c : I1.Compilation) (hrows : I2.PoseidonRows25 c) (columns : QColumns)
    (hag : ColumnsAgreePoseidon25 columns c)
    (hlift : ∀ i r, i < 16 → r < 1024 → ∃ v : Nat, colCell23 columns i r = (v : QM31Exact))
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (coord i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1) (g : Nat) (hg : g < 4) :
    (projectedPoseidonPolynomial
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i : Fin 10 => coord i.val)) 0)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i : Fin 10 => coord i.val)) 1)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i : Fin 10 => coord i.val)) 2)
      (pointLowPolynomial coord) (highRangePolynomial (pointHighPolynomial coord) 0 57) g).eval x = 0 :=
  poseidon_summand_zero_all26 c hrows columns hag hlift coord _ _ _ x r0 hr0 hp
    (fun i hi => selected_opening_claim26 columns _ 0 (by omega) i hi)
    (fun i hi => selected_opening_claim26 columns _ 1 (by omega) i hi)
    (fun i hi => selected_opening_claim26 columns _ 2 (by omega) i hi) g hg

#print axioms highRange_boolean26
#print axioms poseidon_summand_zero_high26
#print axioms poseidon_summand_zero_all26
#print axioms selected_opening_claim26
#print axioms composition_poseidon_summand_zero26
end I3
