import CompilerRowValueRangeTerminal22
import CompilerRowValueForestEntryS7
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
set_option backward.isDefEq.respectTransparency false

/-- Branch 2, value range rows (33 lanes of the value packed lane), transfer entry. -/
theorem value_range_rows_transfer22 (std : I1.StdOptionEqU32) (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ∀ j, j<3 → ValueRangeRows22 c j := by
  obtain ⟨pub,anchor,hf⟩ := I1.transfer_forest_returnS7 p w ctx s c h
  obtain ⟨hin,hout,hchg⟩ := I1.transfer_value_lt30_22 p w ctx s c h
  exact value_range_forest22 platform _ _ _ _ _ _ _ c hf hin hout hchg

theorem value_range_rows_withdrawal22 (std : I1.StdOptionEqU32) (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ∀ j, j<3 → ValueRangeRows22 c j := by
  obtain ⟨pub,anchor,hf⟩ := I1.withdrawal_forest_returnS7 p w ctx s c h
  obtain ⟨hin,hout,hchg⟩ := I1.withdrawal_value_lt30_22 p w ctx s c h
  exact value_range_forest22 platform _ _ _ _ _ _ _ c hf hin hout hchg

#print axioms value_range_rows_transfer22
#print axioms value_range_rows_withdrawal22
end I2

noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem valueRowIndices_val (k : Nat) (hk : k<3) :
    valueRowIndices[k]!.val=1008+2*k := by
  have : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases this with rfl | rfl | rfl <;>
  simp [valueRowIndices,Array.getElem!_Nat_eq,Array.make]

/-- Terminal-side corollary for the 33 value range lanes: at every Boolean row the lane summand
vanishes, given the emitted range rows (through `hrows`) and the Boolean-point readbacks. -/
theorem value_range_summand_zero22 (point z succ xor : Nat → Polynomial QM31Exact)
    (x : QM31Exact) (r0 : Nat) (hr0 : r0<1024)
    (hp : ∀ i, i<10 → (point i).eval x=if (r0/2^(9-i))%2=0 then 0 else 1) (j : Nat)
    (hrows : (r0=1008 ∨ r0=1010 ∨ r0=1012) →
      (∀ i, i<10 → (z i).eval x*(z i).eval x-(z i).eval x=0) ∧
      (∀ i, i<10 → (succ i).eval x*(succ i).eval x-(succ i).eval x=0) ∧
      (∀ i, i<10 → (xor i).eval x*(xor i).eval x-(xor i).eval x=0) ∧
      ((z 10).eval x-((∑ i ∈ Finset.range 10, (z i).eval x*2^i)+
        (∑ i ∈ Finset.range 10, (succ i).eval x*2^i)*2^10+
        (∑ i ∈ Finset.range 10, (xor i).eval x*2^i)*2^20)=0) ∧
      (succ 10).eval x=0 ∧ (xor 10).eval x=0) :
    (valueRangeSelectorPolynomial (pointHighPolynomial point) (pointLowPolynomial point)*
      valueRawPolynomial z succ xor j).eval x=0 := by
  rw [Polynomial.eval_mul]
  by_cases hr : r0=1008 ∨ r0=1010 ∨ r0=1012
  · obtain ⟨a,b,c,d,e,f⟩ := hrows hr
    rw [valueRaw_lanes_zero22 z succ xor x a b c d e f j,mul_zero]
  · have e0 := rowSelector_boolean point x r0 hr0 hp valueRowIndices[0]!
    have e1 := rowSelector_boolean point x r0 hr0 hp valueRowIndices[1]!
    have e2 := rowSelector_boolean point x r0 hr0 hp valueRowIndices[2]!
    rw [valueRowIndices_val 0 (by omega)] at e0
    rw [valueRowIndices_val 1 (by omega)] at e1
    rw [valueRowIndices_val 2 (by omega)] at e2
    have n0 : ¬ 1008+2*0=r0 := by omega
    have n1 : ¬ 1008+2*1=r0 := by omega
    have n2 : ¬ 1008+2*2=r0 := by omega
    unfold valueRangeSelectorPolynomial valueSelectorPolynomial
    simp only [Polynomial.eval_add,Polynomial.eval_zero,e0,e1,e2,n0,n1,n2,ite_false]
    simp

#print axioms valueRowIndices_val
#print axioms value_range_summand_zero22
end I3
