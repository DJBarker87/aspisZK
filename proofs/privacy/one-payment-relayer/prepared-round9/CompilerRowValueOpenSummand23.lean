import CompilerRowValueOpen23
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem value_rows_arith23 : ∀ j < 3, 1008+2*j<1024 ∧ ((1008+2*j)+1)%1024=1008+(2*j+1) ∧
    (1008+2*j) ^^^ 12=1008+((2*j) ^^^ 12) ∧ 1008+((2*j) ^^^ 12)<1024 := by decide +kernel

theorem statementRow23_zero (r : Nat) (h : 0<3) : statementRow23 ⟨0,h⟩ r=r := by
  simp [statementRow23]

theorem statementRow23_one (r : Nat) (h : 1<3) : statementRow23 ⟨1,h⟩ r=(r+1)%1024 := by
  simp [statementRow23]

theorem statementRow23_two (r : Nat) (h : 2<3) : statementRow23 ⟨2,h⟩ r=r ^^^ 12 := by
  simp [statementRow23]

theorem xor_row_used23 : ∀ j < 3, (1008 ≤ 1008+((2*j) ^^^ 12) ∧ 1008+((2*j) ^^^ 12) ≤ 1013) ∨
    1008+((2*j) ^^^ 12)=1016 ∨ 1008+((2*j) ^^^ 12)=1020 ∨ 1008+((2*j) ^^^ 12)=1022 := by
  decide +kernel

/-- The value-conservation lane summand vanishes at every Boolean row of the honest witness, with the
bank-cell readbacks `hz`/`hs` of the earlier pass now DERIVED from the oracle lane polynomials and the
column/bank agreement. -/
theorem value_conservation_summand_zero23 (platform : I1.PlatformWord64) (c : I1.Compilation) (columns : QColumns)
    (hag : ColumnsAgree23 columns c) (fee_amount : U32) (fee : Polynomial QM31Exact)
    (point z succ : Nat → Polynomial QM31Exact)
    (x : QM31Exact) (r0 : Nat) (hr0 : r0<1024)
    (hp : ∀ i, i<10 → (point i).eval x=if (r0/2^(9-i))%2=0 then 0 else 1) (j : Nat)
    (hz : ∀ i, i<3 → z i=claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hs : ∀ i, i<2 → succ i=claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i)
    (hfee : fee.eval x = baseToQ (absM31 fee_amount))
    (rows : absM31 (I2.bankWord9 c 0 1014)-absM31 (I2.bankWord9 c 1 1014)-absM31 (I2.bankWord9 c 2 1014)=0 ∧
      absM31 (I2.bankWord9 c 0 1015)-absM31 (I2.bankWord9 c 1 1015)-absM31 fee_amount=0) :
    (valueConservationPolynomial fee (pointHighPolynomial point) (pointLowPolynomial point) z succ j).eval x=0 := by
  apply value_conservation_summand_zero platform fee point z succ x r0 hr0 hp j
  intro h
  subst h
  apply value_rows_to_eval c fee_amount fee x hfee z succ _ _ rows
  · intro i hi
    rw [hz i hi,claimAt_eval23 columns point x 1014 hr0 hp 0 i (by omega) (by omega),statementRow23_zero]
    exact hag i 1014 (Or.inr (Or.inl ⟨rfl,by omega⟩))
  · intro i hi
    rw [hs i hi,claimAt_eval23 columns point x 1014 hr0 hp 1 i (by omega) (by omega),statementRow23_one]
    exact hag i 1015 (Or.inr (Or.inr ⟨rfl,by omega⟩))

theorem value_range_summand_zero23 (c : I1.Compilation) (columns : QColumns)
    (hag : ColumnsAgree23 columns c) (point z succ xor : Nat → Polynomial QM31Exact)
    (x : QM31Exact) (r0 : Nat) (hr0 : r0<1024)
    (hp : ∀ i, i<10 → (point i).eval x=if (r0/2^(9-i))%2=0 then 0 else 1) (j : Nat)
    (hz : ∀ i, i<11 → z i=claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hs : ∀ i, i<11 → succ i=claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i)
    (hx : ∀ i, i<11 → xor i=claimAtPolynomial columns (fun k : Fin 10 => point k.val) 2 i)
    (rows : ∀ j, j<3 → I2.ValueRangeRows22 c j) :
    (valueRangeSelectorPolynomial (pointHighPolynomial point) (pointLowPolynomial point)*
      valueRawPolynomial z succ xor j).eval x=0 := by
  apply value_range_summand_zero22 point z succ xor x r0 hr0 hp j
  intro hr
  have key : ∃ j', j'<3 ∧ r0=1008+2*j' := by
    rcases hr with h | h | h
    · exact ⟨0,by omega,by omega⟩
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨2,by omega,by omega⟩
  obtain ⟨j',hj',rfl⟩ := key
  obtain ⟨a1,a2,a3,a4⟩ := value_rows_arith23 j' hj'
  apply value_range_rows_to_eval22 c x z succ xor j' _ _ _ (rows j' hj')
  · intro i hi
    rw [hz i (by omega),claimAt_eval23 columns point x _ hr0 hp 0 i (by omega) (by omega),statementRow23_zero]
    exact hag i _ (Or.inl ⟨hi,Or.inl ⟨by omega,by omega⟩⟩)
  · intro i hi
    rw [hs i (by omega),claimAt_eval23 columns point x _ hr0 hp 1 i (by omega) (by omega),statementRow23_one,a2]
    exact hag i _ (Or.inl ⟨hi,Or.inl ⟨by omega,by omega⟩⟩)
  · intro i hi
    rw [hx i (by omega),claimAt_eval23 columns point x _ hr0 hp 2 i (by omega) (by omega),statementRow23_two,a3]
    exact hag i _ (Or.inl ⟨hi,xor_row_used23 j' hj'⟩)

#print axioms value_conservation_summand_zero23
#print axioms value_range_summand_zero23
end I3
