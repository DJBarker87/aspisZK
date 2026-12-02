import CompilerRowValueAuxFrame22
import CompilerRowValueAux22
import ValueAuxProtectedS7Core
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def valueBitRow22 (j k : Nat) : Nat := if k<10 then 2*j else if k<20 then 2*j+1 else (2*j) ^^^ 12

set_option maxRecDepth 16384 in
theorem value_pos_frame22 : (∀ j, j<3 → ∀ k, k<30 → valueBitPos22 (2*j) k<144 ∨ 176 ≤ valueBitPos22 (2*j) k) ∧
    (∀ j, j<3 → 32*j+10<144 ∨ 176 ≤ 32*j+10) ∧
    (∀ j, j<3 → (16*(2*j+1)+10<144 ∨ 176 ≤ 16*(2*j+1)+10) ∧
      (16*((2*j) ^^^ 12)+10<144 ∨ 176 ≤ 16*((2*j) ^^^ 12)+10)) := by decide

theorem valueBitPos22_row (j k : Nat) : valueBitPos22 (2*j) k=16*valueBitRow22 j k+k%10 := by
  unfold valueBitPos22 valueBitRow22
  rfl

set_option maxRecDepth 16384 in
theorem valueBitRow22_lt : ∀ j, j<3 → ∀ k, k<30 → valueBitRow22 j k<16 := by decide

/-- Bank-level contents of the value block of a successful compile (storage + parts return):
the 30 bits of each of the three values sit in rows `2j`, `2j+1`, `2j xor 12` of the auxiliary block,
the raw value in column 10 of row `2j`, and column 10 of the other two rows is zero. -/
theorem aux_value_range22 (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) :
    (∀ j k, j<3 → k<30 → (bankWord9 c (k%10) (1008+valueBitRow22 j k)).val=
      ((Aeneas.Std.Array.make 3#usize [w.input_value,w.output_value,w.change_value])[j]!.val >>> k) &&& 1) ∧
    (∀ j, j<3 → bankWord9 c 10 (1008+2*j)=(Aeneas.Std.Array.make 3#usize [w.input_value,w.output_value,w.change_value])[j]!) ∧
    (∀ j, j<3 → bankWord9 c 10 (1008+(2*j+1))=0#u32 ∧ bankWord9 c 10 (1008+((2*j) ^^^ 12))=0#u32) := by
  have bank := fun col row hc hr ha hp =>
    aux_bank_word12 platform c w p pt hs hpt col row hc hr ha hp
  unfold parts at hpt
  obtain ⟨blocks,hb,hpt⟩ := I1.bind_returns _ _ _ hpt
  obtain ⟨⟨cur,left,right⟩,hp,hpt⟩ := I1.bind_returns _ _ _ hpt
  obtain ⟨path,hw,hpt⟩ := I1.bind_returns _ _ _ hpt
  obtain ⟨input,hi,hpt⟩ := I1.bind_returns _ _ _ hpt
  obtain ⟨output,ho,hpt⟩ := I1.bind_returns _ _ _ hpt
  obtain ⟨aux,ha,hpt⟩ := I1.bind_returns _ _ _ hpt
  have hauxe : pt.aux=aux := by
    have := Result.ok_injective hpt
    rw [← this]
  obtain ⟨block,hbl,fr1⟩ := aux_value_frame12 platform _ input output aux ha
  obtain ⟨block',hbl',fr2⟩ := aux_value_frame_hi22 platform _ input output aux ha
  have hbb : block'=block := Result.ok_injective (hbl'.symm.trans hbl)
  subst hbb
  obtain ⟨R1,R2,R3⟩ := value_block_range22 platform _ block' hbl
  obtain ⟨F1,F2,F3⟩ := value_pos_frame22
  have fr (idx : Nat) (h : idx<144 ∨ 176 ≤ idx) : aux[idx]! = block'[idx]! := by
    rcases h with h | h
    · exact fr1 idx h
    · exact fr2 idx h
  refine ⟨?_,?_,?_⟩
  · intro j k hj hk
    have hr := valueBitRow22_lt j hj k hk
    rw [bank (k%10) (1008+valueBitRow22 j k) (by omega) (by omega) (by omega)
      (ValueAuxProtectedS7Core.bit_read j k hj)]
    have e : (1008+valueBitRow22 j k-1008)*16+k%10=valueBitPos22 (2*j) k := by
      rw [valueBitPos22_row]; omega
    rw [e,hauxe,fr _ (F1 j hj k hk)]
    exact R1 j k hj hk
  · intro j hj
    rw [bank 10 (1008+2*j) (by omega) (by omega) (by omega)
      (by unfold PartialWriterCellsS7Core.Protected; omega)]
    have e : (1008+2*j-1008)*16+10=32*j+10 := by omega
    rw [e,hauxe,fr _ (F2 j hj)]
    exact R2 j hj
  · intro j hj
    obtain ⟨a1,a2⟩ := F3 j hj
    obtain ⟨z1,z2⟩ := R3 j hj
    have hxor : (2*j) ^^^ 12<16 := by
      have : (j=0 ∨ j=1 ∨ j=2) := by omega
      rcases this with rfl | rfl | rfl <;> decide
    refine ⟨?_,?_⟩
    · rw [bank 10 (1008+(2*j+1)) (by omega) (by omega) (by omega)
      (by unfold PartialWriterCellsS7Core.Protected; omega)]
      have e : (1008+(2*j+1)-1008)*16+10=16*(2*j+1)+10 := by omega
      rw [e,hauxe,fr _ a1]
      exact z1
    · rw [bank 10 (1008+((2*j) ^^^ 12)) (by omega) (by omega) (by omega)
        (ValueAuxProtectedS7Core.xor_read 10 j hj)]
      have e : (1008+((2*j) ^^^ 12)-1008)*16+10=16*((2*j) ^^^ 12)+10 := by omega
      rw [e,hauxe,fr _ a2]
      exact z2

#print axioms aux_value_range22
end I2
