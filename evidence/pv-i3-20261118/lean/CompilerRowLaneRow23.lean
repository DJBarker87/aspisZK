import CompilerRowPointBoolean23
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem xor12_lt_1024_23 : ∀ r < 1024, r ^^^ 12 < 1024 := by decide +kernel

/-- Column cell read as an exact QM31 (single instance of `Inhabited` fixed here). -/
def colCell23 (columns : QColumns) (l r : Nat) : QM31Exact := absQM31 ((columns[l]!).val[r]!)

/-- Row read by the statement point `w` at the Boolean row `r`: identity, successor, xor 12. -/
def statementRow23 (w : Fin 3) (r : Nat) : Nat :=
  if w=0 then r else if w=1 then (r+1)%1024 else r ^^^ 12

/-- The opening polynomial of lane `l` at statement point `w`, at a Boolean coordinate point reading
row `r`, evaluates to the column cell of the row `statementRow23 w r`. -/
theorem lane_row_eval23 (columns : QColumns) (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact) (r : Nat)
    (hr : r<1024)
    (hp : ∀ i : Fin 10, (p i).eval x = if (r/2^(9-i.val))%2=0 then 0 else 1)
    (w : Fin 3) (l : Fin 29) :
    (lanePolynomial columns (statementPolynomial p w) l).eval x =
      colCell23 columns l.val (statementRow23 w r) := by
  unfold lanePolynomial colCell23
  have hs : statementRow23 w r<1024 := by
    unfold statementRow23
    split_ifs
    · exact hr
    · omega
    · exact xor12_lt_1024_23 r hr
  have hb : ∀ i : Fin 10, ((statementPolynomial p w) i).eval x =
      if (statementRow23 w r/2^(9-i.val))%2=0 then 0 else 1 := by
    intro i
    unfold statementPolynomial statementRow23
    by_cases h0 : w=0
    · simp only [h0,if_true]; exact hp i
    · by_cases h1 : w=1
      · simp only [h0,h1,if_true,if_false]; exact succ_point_boolean23 p x r hr hp i
      · simp only [h0,h1,if_false]; exact xor_point_boolean23 p x r hr hp i
  exact mle_boolean (fun r => absQM31 ((columns[l.val]!).val[r]!)) _ x _ hs hb

#print axioms lane_row_eval23
#print axioms colCell23
end I3
