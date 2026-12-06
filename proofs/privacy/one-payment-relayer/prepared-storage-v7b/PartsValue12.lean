import ValueBlock12
import OccupancyFrame12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem value_block_frame12 values block out
    (reads : ValueBlockReads12 values block)
    (frame : ∀ j, j < 144 → out[j]! = block[j]!) : ValueBlockReads12 values out := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k hk
    exact (frame _ (by omega)).trans (reads.1 k hk)
  · exact (frame 96 (by decide)).trans reads.2.1
  · exact (frame 97 (by decide)).trans reads.2.2.1
  · exact (frame 113 (by decide)).trans reads.2.2.2.1
  · exact (frame 98 (by decide)).trans (reads.2.2.2.2.trans (frame 112 (by decide)).symm)

theorem parts_value_reads12 (platform : I1.PlatformWord64) w p pt
    (h : parts w p = ok pt) :
    ValueBlockReads12 (Aeneas.Std.Array.make 3#usize [w.input_value,w.output_value,w.change_value]) pt.aux := by
  unfold parts at h
  obtain ⟨blocks,hb,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨cur,left,right⟩,hp,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨path,hw,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨input,hi,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨output,ho,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨aux,ha,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  obtain ⟨block,hb,frame⟩ := aux_value_frame12 platform _ input output aux ha
  exact value_block_frame12 _ block aux (value_block_reads12 platform _ block hb) frame

theorem aux_value_words12 (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) :
    bankWord9 c 10 1008 = w.input_value ∧ bankWord9 c 10 1010 = w.output_value ∧
    bankWord9 c 10 1012 = w.change_value ∧
    bankWord9 c 10 1008 = bankWord9 c 0 1014 ∧
    bankWord9 c 10 1010 = bankWord9 c 1 1014 ∧
    bankWord9 c 10 1012 = bankWord9 c 1 1015 ∧
    bankWord9 c 2 1014 = bankWord9 c 0 1015 := by
  have reads := parts_value_reads12 platform w p pt hpt
  have bank := fun col row hc hr ha hp =>
    aux_bank_word12 platform c w p pt hs hpt col row hc hr ha hp
  have input : pt.aux[10]! = w.input_value := by
    simpa [Array.getElem!_Nat_eq,Array.make] using reads.1 0 (by decide)
  have output : pt.aux[42]! = w.output_value := by
    simpa [Array.getElem!_Nat_eq,Array.make] using reads.1 1 (by decide)
  have change : pt.aux[74]! = w.change_value := by
    simpa [Array.getElem!_Nat_eq,Array.make] using reads.1 2 (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [bank 10 1008 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega)]; exact input
  · rw [bank 10 1010 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega)]; exact output
  · rw [bank 10 1012 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega)]; exact change
  · rw [bank 10 1008 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega),bank 0 1014 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega)]
    exact input.trans (by simpa [Array.getElem!_Nat_eq,Array.make] using reads.2.1.symm)
  · rw [bank 10 1010 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega),bank 1 1014 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega)]
    exact output.trans (by simpa [Array.getElem!_Nat_eq,Array.make] using reads.2.2.1.symm)
  · rw [bank 10 1012 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega),bank 1 1015 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega)]
    exact change.trans (by simpa [Array.getElem!_Nat_eq,Array.make] using reads.2.2.2.1.symm)
  · rw [bank 2 1014 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega),bank 0 1015 (by decide) (by decide) (by decide)
      (by unfold PartialWriterCellsS7Core.Protected; omega)]
    exact reads.2.2.2.2

#print axioms parts_value_reads12
#print axioms aux_value_words12
end I2
