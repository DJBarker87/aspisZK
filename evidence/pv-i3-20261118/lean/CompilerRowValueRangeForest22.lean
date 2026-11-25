import CompilerRowValueBounds22
import CompilerRowValueRows22
import StorageAttachment
import ReadbackJoin7
noncomputable section
open scoped BigOperators
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_builder aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The three value-range row groups of the value auxiliary block, as bank-cell statements. -/
def ValueRangeRows22 (c : I1.Compilation) (j : Nat) : Prop :=
  (∀ i, i<10 → absM31 (bankWord9 c i (1008+2*j))*absM31 (bankWord9 c i (1008+2*j))-absM31 (bankWord9 c i (1008+2*j))=0) ∧
  (∀ i, i<10 → absM31 (bankWord9 c i (1008+(2*j+1)))*absM31 (bankWord9 c i (1008+(2*j+1)))-absM31 (bankWord9 c i (1008+(2*j+1)))=0) ∧
  (∀ i, i<10 → absM31 (bankWord9 c i (1008+((2*j) ^^^ 12)))*absM31 (bankWord9 c i (1008+((2*j) ^^^ 12)))-absM31 (bankWord9 c i (1008+((2*j) ^^^ 12)))=0) ∧
  absM31 (bankWord9 c 10 (1008+2*j))-((∑ i ∈ Finset.range 10, absM31 (bankWord9 c i (1008+2*j))*2^i)+
    (∑ i ∈ Finset.range 10, absM31 (bankWord9 c i (1008+(2*j+1)))*2^i)*2^10+
    (∑ i ∈ Finset.range 10, absM31 (bankWord9 c i (1008+((2*j) ^^^ 12)))*2^i)*2^20)=0 ∧
  absM31 (bankWord9 c 10 (1008+(2*j+1)))=0 ∧ absM31 (bankWord9 c 10 (1008+((2*j) ^^^ 12)))=0

theorem value_range_forest22 (platform : I1.PlatformWord64) input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (hin : input.pair.value.val<1073741824) (hout : out.val<1073741824) (hchg : chg.value.val<1073741824) :
    ∀ j, j<3 → ValueRangeRows22 c j := by
  obtain ⟨records,hr,storage⟩ := compile_storage input out rec chg pub anchor snapshot c h
  obtain ⟨vin,vout,vchg⟩ := copy_records_values22 input out rec chg snapshot pub.asset records hr
  obtain ⟨pt,cur,left,right,hpt,_⟩ := native_readback_join platform records.w records.p _ _ _ storage
  obtain ⟨R1,R2,R3⟩ := aux_value_range22 platform c records.w records.p pt storage hpt
  intro j hj
  have hx : ((Aeneas.Std.Array.make 3#usize [records.w.input_value,records.w.output_value,records.w.change_value])[j]!).val<2^30 := by
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl | rfl | rfl
    · simpa [Array.getElem!_Nat_eq,Aeneas.Std.Array.make,vin] using hin
    · simpa [Array.getElem!_Nat_eq,Aeneas.Std.Array.make,vout] using hout
    · simpa [Array.getElem!_Nat_eq,Aeneas.Std.Array.make,vchg] using hchg
  have hxor : (2*j) ^^^ 12<16 := by
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  obtain ⟨b1,b2,b3,b4⟩ := value_lanes22 _ hx (bankWord9 c 10 (1008+2*j))
    (fun i => bankWord9 c i (1008+2*j)) (fun i => bankWord9 c i (1008+(2*j+1)))
    (fun i => bankWord9 c i (1008+((2*j) ^^^ 12)))
    (by rw [R2 j hj])
    (fun i hi => by
      have := R1 j i hj (by omega)
      have e : valueBitRow22 j i=2*j := by simp [valueBitRow22,hi]
      rwa [e,Nat.mod_eq_of_lt hi] at this)
    (fun i hi => by
      have := R1 j (10+i) hj (by omega)
      have e : valueBitRow22 j (10+i)=2*j+1 := by simp [valueBitRow22]; omega
      have e2 : (10+i)%10=i := by omega
      rwa [e,e2] at this)
    (fun i hi => by
      have := R1 j (20+i) hj (by omega)
      have e : valueBitRow22 j (20+i)=(2*j) ^^^ 12 := by simp [valueBitRow22]; omega
      have e2 : (20+i)%10=i := by omega
      rwa [e,e2] at this)
  obtain ⟨z1,z2⟩ := R3 j hj
  refine ⟨b1,b2,b3,b4,?_,?_⟩
  · rw [z1]; simp [absM31]
  · rw [z2]; simp [absM31]

#print axioms value_range_forest22
end I2
