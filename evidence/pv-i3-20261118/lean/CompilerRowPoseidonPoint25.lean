import CompilerRowPoseidonConsumer25
import CompilerRowBoolean22
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem pointLow_onehot25 (point : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (j : Nat) (hj : j < 16) :
    (pointLowPolynomial point j).eval x = if j = r0 % 16 then 1 else 0 := by
  have h := selectorTree_boolean 4 (fun j' => (point (6 + j')).eval x) (r0 % 16) j (by omega) (by omega)
    (fun i hi => by rw [hp (6 + i) (by omega), bit_low22 r0 i hi])
  simp only [pointLowPolynomial, selectorTree_eval]
  exact h

/-- The packed Poseidon summand of the emitted composition, with the emitted point selectors
(`pointLowPolynomial`, `highRangePolynomial (pointHighPolynomial point) 0 57`), vanishes at every Boolean
row `r0 < 912` of the honest witness. The one-hot selector hypothesis of `poseidon_summand_zero25` is
discharged from the point-selector tree at the Boolean point. -/
theorem poseidon_summand_zero_point25 (c : I1.Compilation) (hrows : I2.PoseidonRows25 c) (columns : QColumns)
    (hag : ColumnsAgreePoseidon25 columns c)
    (hlift : ∀ i r, i < 16 → r < 1024 → ∃ v : Nat, colCell23 columns i r = (v : QM31Exact))
    (point z succ xor : Nat → Polynomial QM31Exact)
    (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 912)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hs : ∀ i, i < 16 → succ i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i)
    (hx : ∀ i, i < 16 → xor i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 2 i)
    (g : Nat) (hg : g < 4) :
    (projectedPoseidonPolynomial z succ xor (pointLowPolynomial point)
      (highRangePolynomial (pointHighPolynomial point) 0 57) g).eval x = 0 :=
  poseidon_summand_zero25 c hrows columns hag hlift point z succ xor (pointLowPolynomial point)
    (highRangePolynomial (pointHighPolynomial point) 0 57) x r0 hr0 hp hz hs hx
    (fun j hj => pointLow_onehot25 point x r0 (by omega) hp j hj) g hg

end I3
