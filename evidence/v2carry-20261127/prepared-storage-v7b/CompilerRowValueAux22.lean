import CompilerRowValuePartial22
import PartsValue12
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem parts_value_partial22 (platform : I1.PlatformWord64) w p pt
    (h : parts w p = ok pt) :
    ∃ part, aspis_r0_writer_copies.m31_sub w.input_value w.output_value = ok part ∧
      pt.aux[98]! = part ∧ pt.aux[112]! = part := by
  unfold parts at h
  obtain ⟨blocks,hb,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨cur,left,right⟩,hp,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨path,hw,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨input,hi,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨output,ho,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨aux,ha,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  obtain ⟨block,hb,frame⟩ := aux_value_frame12 platform _ input output aux ha
  obtain ⟨part,hpart,h98,h112⟩ := value_block_partial22 platform _ block hb
  refine ⟨part,?_,?_,?_⟩
  · simpa [Array.getElem!_Nat_eq,Array.make] using hpart
  · exact (frame 98 (by decide)).trans h98
  · exact (frame 112 (by decide)).trans h112

theorem aux_value_partial22 (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) :
    ∃ part, aspis_r0_writer_copies.m31_sub w.input_value w.output_value = ok part ∧
      bankWord9 c 2 1014 = part ∧ bankWord9 c 0 1015 = part := by
  obtain ⟨part,hpart,h98,h112⟩ := parts_value_partial22 platform w p pt hpt
  have bank := fun col row hc hr ha hp =>
    aux_bank_word12 platform c w p pt hs hpt col row hc hr ha hp
  refine ⟨part,hpart,?_,?_⟩
  · rw [bank 2 1014 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega)]; exact h98
  · rw [bank 0 1015 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega)]; exact h112

#print axioms parts_value_partial22
#print axioms aux_value_partial22
end I2
