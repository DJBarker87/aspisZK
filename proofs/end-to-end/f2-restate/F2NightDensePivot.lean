import F2NightDenseInterp

/-! Retain the in-place pivot search result and count the field zero tests.
The original loop visits every remaining row but skips the field test once
a pivot has been found. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly CompPoly.DenseMatrix

variable {K : Type} [Zero K] [BEq K]

def pivotTest (cols col : Nat) (data : Array K) (row : Nat) (found : Option Nat) :
    Option Nat :=
  if found.isNone && !(data.getD (row * cols + col) 0 == 0) then some row else found

def pivotTests (rows cols startRow col : Nat) (data : Array K) : Option Nat × Nat :=
  Id.run do
    let mut out : Option Nat × Nat := (none, 0)
    for row in [startRow:rows] do
      out := (pivotTest cols col data row out.1, out.2 + if out.1.isNone then 1 else 0)
    pure out

private theorem pivotTests_list (cols col : Nat) (data : Array K) (xs : List Nat)
    (st : Option Nat × Nat) :
    let out := Id.run (forIn xs st fun row s =>
      pure (ForInStep.yield
        (pivotTest cols col data row s.1, s.2 + if s.1.isNone then 1 else 0)))
    out.1 = Id.run (forIn xs st.1 fun row s =>
      pure (ForInStep.yield (pivotTest cols col data row s))) ∧
    out.2 ≤ st.2 + xs.length := by
  induction xs generalizing st with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons row xs ih =>
    let next := (pivotTest cols col data row st.1, st.2 + if st.1.isNone then 1 else 0)
    have h := ih next
    simp only [List.forIn_cons, List.length_cons]
    refine ⟨h.1, h.2.trans ?_⟩
    change st.2 + (if st.1.isNone then 1 else 0) + xs.length ≤ st.2 + (xs.length + 1)
    cases st.1
    · change st.2 + 1 + xs.length ≤ st.2 + (xs.length + 1)
      omega
    · simp

theorem pivotTests_spec (rows cols startRow col : Nat) (data : Array K) :
    (pivotTests rows cols startRow col data).1 = findPivotRowData rows cols startRow col data ∧
    (pivotTests rows cols startRow col data).2 ≤ rows - startRow := by
  have hp (row : Nat) (out : Option Nat) :
      (pure (ForInStep.yield (pivotTest cols col data row out)) : Id _) =
        if out.isNone && !(data.getD (row * cols + col) 0 == 0) then
          pure (ForInStep.yield (some row)) else pure (ForInStep.yield out) := by
    unfold pivotTest
    split <;> rfl
  simpa only [pivotTests, findPivotRowData, hp, Std.Legacy.Range.forIn_eq_forIn_range',
    List.length_range', Nat.zero_add, Std.Legacy.Range.size, Nat.sub_zero, Nat.div_one, Nat.add_sub_cancel, bind_pure] using
    pivotTests_list cols col data (List.range' startRow (Std.Legacy.Range.size [startRow:rows])) (none, 0)

#print axioms pivotTests_spec

end AspisE2E.F2Night
