import CompilerRowBoolean22
import CompilerRowValueRows22
import I3ValuePackedModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem value_conservation_row_val (platform : I1.PlatformWord64) :
    (Usize.wrapping_add (Usize.wrapping_mul 16#usize
      aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK) 6#usize).val=1014 := by
  have hm : (Usize.wrapping_mul 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK).val=1008 := by
    rw [I2.wrap_mul_small platform _ _ (by
      simp [aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK])]
    simp [aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK]
  rw [I2.wrap_add_small platform _ _ (by rw [hm]; simp),hm]
  simp

/-- Terminal-side corollary for the value-conservation lanes: at every Boolean row the lane summand
vanishes, given (i) the emitted conservation rows (`hrows`, from `I2.value_rows_*22`) and (ii) the
Boolean-point readbacks of the opening polynomials `z`, `succ` (`hz`, `hs`, retained antecedents). -/
theorem value_conservation_summand_zero (platform : I1.PlatformWord64) (fee : Polynomial QM31Exact) (point z succ : Nat → Polynomial QM31Exact)
    (x : QM31Exact) (r0 : Nat) (hr0 : r0<1024)
    (hp : ∀ i, i<10 → (point i).eval x=if (r0/2^(9-i))%2=0 then 0 else 1) (j : Nat)
    (hrows : r0=1014 → (z 0).eval x-(z 1).eval x-(z 2).eval x=0 ∧ (succ 0).eval x-(succ 1).eval x-fee.eval x=0) :
    (valueConservationPolynomial fee (pointHighPolynomial point) (pointLowPolynomial point) z succ j).eval x=0 := by
  unfold valueConservationPolynomial valueConservationSelector
  rw [Polynomial.eval_mul,rowSelector_boolean point x r0 hr0 hp,value_conservation_row_val platform]
  by_cases h : r0=1014
  · subst h
    obtain ⟨h0,h1⟩ := hrows rfl
    by_cases hj : j=0
    · simp [hj,Polynomial.eval_sub,h0]
    · simp [hj,Polynomial.eval_sub,h1]
  · have : ¬ (1014=r0) := fun e => h e.symm
    simp [this]

theorem value_rows_to_eval (c : I1.Compilation) (fee_amount : U32) (fee : Polynomial QM31Exact) (x : QM31Exact)
    (hfee : fee.eval x = baseToQ (absM31 fee_amount)) (z succ : Nat → Polynomial QM31Exact)
    (hz : ∀ i, i<3 → (z i).eval x=baseToQ (absM31 (I2.bankWord9 c i 1014)))
    (hs : ∀ i, i<2 → (succ i).eval x=baseToQ (absM31 (I2.bankWord9 c i 1015)))
    (rows : absM31 (I2.bankWord9 c 0 1014)-absM31 (I2.bankWord9 c 1 1014)-absM31 (I2.bankWord9 c 2 1014)=0 ∧
      absM31 (I2.bankWord9 c 0 1015)-absM31 (I2.bankWord9 c 1 1015)-absM31 fee_amount=0) :
    (z 0).eval x-(z 1).eval x-(z 2).eval x=0 ∧ (succ 0).eval x-(succ 1).eval x-fee.eval x=0 := by
  rw [hz 0 (by omega),hz 1 (by omega),hz 2 (by omega),hs 0 (by omega),hs 1 (by omega),hfee]
  constructor
  · rw [← map_sub,← map_sub,rows.1,map_zero]
  · rw [← map_sub,← map_sub,rows.2,map_zero]

#print axioms value_conservation_summand_zero
#print axioms value_rows_to_eval
end I3
