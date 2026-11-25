import CompilerRowValueRangeEntry22
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem value_range_rows_to_eval22 (c : I1.Compilation) (x : QM31Exact) (z succ xor : Nat → Polynomial QM31Exact) (j : Nat)
    (hz : ∀ i, i≤10 → (z i).eval x=baseToQ (absM31 (I2.bankWord9 c i (1008+2*j))))
    (hs : ∀ i, i≤10 → (succ i).eval x=baseToQ (absM31 (I2.bankWord9 c i (1008+(2*j+1)))))
    (hx : ∀ i, i≤10 → (xor i).eval x=baseToQ (absM31 (I2.bankWord9 c i (1008+((2*j) ^^^ 12)))))
    (rows : I2.ValueRangeRows22 c j) :
    (∀ i, i<10 → (z i).eval x*(z i).eval x-(z i).eval x=0) ∧
    (∀ i, i<10 → (succ i).eval x*(succ i).eval x-(succ i).eval x=0) ∧
    (∀ i, i<10 → (xor i).eval x*(xor i).eval x-(xor i).eval x=0) ∧
    ((z 10).eval x-((∑ i ∈ Finset.range 10, (z i).eval x*2^i)+
      (∑ i ∈ Finset.range 10, (succ i).eval x*2^i)*2^10+
      (∑ i ∈ Finset.range 10, (xor i).eval x*2^i)*2^20)=0) ∧
    (succ 10).eval x=0 ∧ (xor 10).eval x=0 := by
  obtain ⟨b1,b2,b3,b4,b5,b6⟩ := rows
  have bool : ∀ a : aspis_core.field.M31, absM31 a*absM31 a-absM31 a=0 →
      baseToQ (absM31 a)*baseToQ (absM31 a)-baseToQ (absM31 a)=0 := by
    intro a h
    rw [← map_mul,← map_sub,h,map_zero]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi; rw [hz i (by omega)]; exact bool _ (b1 i hi)
  · intro i hi; rw [hs i (by omega)]; exact bool _ (b2 i hi)
  · intro i hi; rw [hx i (by omega)]; exact bool _ (b3 i hi)
  · have key := congrArg baseToQ b4
    simp only [map_sub,map_add,map_mul,map_sum,map_pow,map_ofNat,map_zero] at key
    have S1 : ∑ i ∈ Finset.range 10, (z i).eval x*2^i=
        ∑ i ∈ Finset.range 10, baseToQ (absM31 (I2.bankWord9 c i (1008+2*j)))*2^i :=
      Finset.sum_congr rfl (fun i hi => by rw [hz i (by have := Finset.mem_range.mp hi; omega)])
    have S2 : ∑ i ∈ Finset.range 10, (succ i).eval x*2^i=
        ∑ i ∈ Finset.range 10, baseToQ (absM31 (I2.bankWord9 c i (1008+(2*j+1))))*2^i :=
      Finset.sum_congr rfl (fun i hi => by rw [hs i (by have := Finset.mem_range.mp hi; omega)])
    have S3 : ∑ i ∈ Finset.range 10, (xor i).eval x*2^i=
        ∑ i ∈ Finset.range 10, baseToQ (absM31 (I2.bankWord9 c i (1008+((2*j) ^^^ 12))))*2^i :=
      Finset.sum_congr rfl (fun i hi => by rw [hx i (by have := Finset.mem_range.mp hi; omega)])
    rw [S1,S2,S3,hz 10 le_rfl]
    linear_combination key
  · rw [hs 10 le_rfl,b5,map_zero]
  · rw [hx 10 le_rfl,b6,map_zero]

#print axioms value_range_rows_to_eval22
end I3
