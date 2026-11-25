import ValidJoin49x
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
theorem poseidon_all_arbitrary49 (c : I1.Compilation) (hrows : I2.PoseidonRows25 c) (columns : QColumns)
    (hag : ColumnsAgreePoseidon25 columns c)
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
  · exact poseidon_summand_arbitrary49 c hrows columns hag point z succ xor (pointLowPolynomial point)
      (highRangePolynomial (pointHighPolynomial point) 0 57) x r0 h hp hz hs hx
      (fun j hj => pointLow_onehot25 point x r0 hr0 hp j hj) g hg
  · exact poseidon_summand_zero_high26 point z succ xor x r0 hr0 (by omega) hp g

theorem composition_poseidon_arbitrary49 (c : I1.Compilation) (hrows : I2.PoseidonRows25 c) (columns : QColumns)
    (hag : ColumnsAgreePoseidon25 columns c)
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (coord i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1) (g : Nat) (hg : g < 4) :
    (projectedPoseidonPolynomial
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i : Fin 10 => coord i.val)) 0)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i : Fin 10 => coord i.val)) 1)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i : Fin 10 => coord i.val)) 2)
      (pointLowPolynomial coord) (highRangePolynomial (pointHighPolynomial coord) 0 57) g).eval x = 0 :=
  poseidon_all_arbitrary49 c hrows columns hag coord _ _ _ x r0 hr0 hp
    (fun i hi => selected_opening_claim26 columns _ 0 (by omega) i hi)
    (fun i hi => selected_opening_claim26 columns _ 1 (by omega) i hi)
    (fun i hi => selected_opening_claim26 columns _ 2 (by omega) i hi) g hg

#print axioms composition_poseidon_arbitrary49
end I3
