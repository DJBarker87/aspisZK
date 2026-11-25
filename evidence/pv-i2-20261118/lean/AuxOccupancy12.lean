import OccupancyRead12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def AuxOccupancyReads12 (input output : OccRecord) (out : Aeneas.Std.Array U32 256#usize) : Prop :=
  (∀ k, k < 8 → out[146+k]! = input.commitment[k]!) ∧
  (input.has_selected=true → out[154]! = input.selected) ∧
  (∀ k, k < 8 → out[162+k]! = output.commitment[k]!)

theorem aux_occupancy_read12 (platform : I1.PlatformWord64) values input output out
    (h : write_aux_block values input output = ok out) : AuxOccupancyReads12 input output out := by
  unfold write_aux_block at h
  obtain ⟨block,hb,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b1,h1,h⟩ := I1.bind_returns _ _ _ h
  have ri := occupancy_row_read12 platform block 9#usize input b1 (by decide) h1
  have ro := occupancy_row_read12 platform b1 10#usize output out (by decide) h
  refine ⟨?_,?_,?_⟩
  · intro k hk
    have frame := occupancy_row_frame12 platform b1 10#usize output out (146+k) (by decide) (by change 146+k<160; omega) h
    exact frame.trans (ri.1 k hk)
  · intro selected
    exact (occupancy_row_frame12 platform b1 10#usize output out 154 (by decide) (by decide) h).trans (ri.2 selected)
  · exact ro.1

theorem parts_occupancy_read12 (platform : I1.PlatformWord64) w p pt
    (h : parts w p = ok pt) :
    ∃ input output, in_rec w = ok input ∧ out_rec w p = ok output ∧ AuxOccupancyReads12 input output pt.aux := by
  unfold parts at h
  obtain ⟨blocks,hb,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨cur,left,right⟩,hp,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨path,hw,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨input,hi,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨output,ho,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨aux,ha,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact ⟨input,output,hi,ho,aux_occupancy_read12 platform _ input output aux ha⟩

#print axioms aux_occupancy_read12
#print axioms parts_occupancy_read12
end I2
