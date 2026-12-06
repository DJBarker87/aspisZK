import AspisChannelReconstructRefine

set_option linter.unusedSimpArgs false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def matrix3 {α : Type} (a b c d e f g h i : α) : Array (Array α 3#usize) 3#usize :=
  Array.make 3#usize [Array.make 3#usize [a,b,c],Array.make 3#usize [d,e,f],Array.make 3#usize [g,h,i]]

/-- Source-only wrapping channel update; no claim of no-wrap is made here. -/
def channelAddProduct (s : U64) (x y : aspis_core.field.M31) : U64 :=
  U64.wrapping_add s (U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y))

theorem range_three_next0 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 0#usize, «end» := 3#usize} =
      Result.ok (some 0#usize, {start := 1#usize, «end» := 3#usize}) := by
  obtain ⟨t,ht,he⟩ := usize_range_next_lt 0#usize 3#usize (by decide)
  have ht' : t = 1#usize := by apply UScalar.val_eq_imp; exact ht
  simpa only [ht'] using he

theorem range_three_next1 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 1#usize, «end» := 3#usize} =
      Result.ok (some 1#usize, {start := 2#usize, «end» := 3#usize}) := by
  obtain ⟨t,ht,he⟩ := usize_range_next_lt 1#usize 3#usize (by decide)
  have ht' : t = 2#usize := by apply UScalar.val_eq_imp; exact ht
  simpa only [ht'] using he

theorem range_three_next2 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 2#usize, «end» := 3#usize} =
      Result.ok (some 2#usize, {start := 3#usize, «end» := 3#usize}) := by
  obtain ⟨t,ht,he⟩ := usize_range_next_lt 2#usize 3#usize (by decide)
  have ht' : t = 3#usize := by apply UScalar.val_eq_imp; exact ht
  simpa only [ht'] using he

theorem range_three_next3 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 3#usize, «end» := 3#usize} =
      Result.ok (none, {start := 3#usize, «end» := 3#usize}) :=
  usize_range_next_ge _ _ (by omega)

theorem channel_row0_exec (s0 s1 s2 s3 s4 s5 s6 s7 s8 : U64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 y0 y1 y2 y3 y4 y5 y6 y7 y8 : aspis_core.field.M31) :
    aspis_core.field.qm31_accumulate_product_channels_loop0_loop0
      {start := 0#usize, «end» := 3#usize} (matrix3 s0 s1 s2 s3 s4 s5 s6 s7 s8)
      (matrix3 x0 x1 x2 x3 x4 x5 x6 x7 x8) (matrix3 y0 y1 y2 y3 y4 y5 y6 y7 y8) 0#usize =
      Result.ok (matrix3 (channelAddProduct s0 x0 y0) (channelAddProduct s1 x1 y1) (channelAddProduct s2 x2 y2) s3 s4 s5 s6 s7 s8) := by
  unfold aspis_core.field.qm31_accumulate_product_channels_loop0_loop0

  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    bind_lift, matrix3, Array.index_usize, Array.index_mut_usize, Array.update, Array.set, channelAddProduct]

  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    bind_lift, matrix3, Array.index_usize, Array.index_mut_usize, Array.update, Array.set, channelAddProduct]

  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    bind_lift, matrix3, Array.index_usize, Array.index_mut_usize, Array.update, Array.set, channelAddProduct]

  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    bind_lift, matrix3, Array.index_usize, Array.index_mut_usize, Array.update, Array.set, channelAddProduct]
  apply (Array.eq_iff _ _).mpr
  simp [Array.make]

theorem channel_row1_exec (s0 s1 s2 s3 s4 s5 s6 s7 s8 : U64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 y0 y1 y2 y3 y4 y5 y6 y7 y8 : aspis_core.field.M31) :
    aspis_core.field.qm31_accumulate_product_channels_loop0_loop0
      {start := 0#usize, «end» := 3#usize} (matrix3 s0 s1 s2 s3 s4 s5 s6 s7 s8)
      (matrix3 x0 x1 x2 x3 x4 x5 x6 x7 x8) (matrix3 y0 y1 y2 y3 y4 y5 y6 y7 y8) 1#usize =
      Result.ok (matrix3 s0 s1 s2 (channelAddProduct s3 x3 y3) (channelAddProduct s4 x4 y4) (channelAddProduct s5 x5 y5) s6 s7 s8) := by
  unfold aspis_core.field.qm31_accumulate_product_channels_loop0_loop0

  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    bind_lift, matrix3, Array.index_usize, Array.index_mut_usize, Array.update, Array.set, channelAddProduct]

  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    bind_lift, matrix3, Array.index_usize, Array.index_mut_usize, Array.update, Array.set, channelAddProduct]

  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    bind_lift, matrix3, Array.index_usize, Array.index_mut_usize, Array.update, Array.set, channelAddProduct]

  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    bind_lift, matrix3, Array.index_usize, Array.index_mut_usize, Array.update, Array.set, channelAddProduct]
  apply (Array.eq_iff _ _).mpr
  simp [Array.make]

theorem channel_row2_exec (s0 s1 s2 s3 s4 s5 s6 s7 s8 : U64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 y0 y1 y2 y3 y4 y5 y6 y7 y8 : aspis_core.field.M31) :
    aspis_core.field.qm31_accumulate_product_channels_loop0_loop0
      {start := 0#usize, «end» := 3#usize} (matrix3 s0 s1 s2 s3 s4 s5 s6 s7 s8)
      (matrix3 x0 x1 x2 x3 x4 x5 x6 x7 x8) (matrix3 y0 y1 y2 y3 y4 y5 y6 y7 y8) 2#usize =
      Result.ok (matrix3 s0 s1 s2 s3 s4 s5 (channelAddProduct s6 x6 y6) (channelAddProduct s7 x7 y7) (channelAddProduct s8 x8 y8)) := by
  unfold aspis_core.field.qm31_accumulate_product_channels_loop0_loop0

  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    bind_lift, matrix3, Array.index_usize, Array.index_mut_usize, Array.update, Array.set, channelAddProduct]

  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    bind_lift, matrix3, Array.index_usize, Array.index_mut_usize, Array.update, Array.set, channelAddProduct]

  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    bind_lift, matrix3, Array.index_usize, Array.index_mut_usize, Array.update, Array.set, channelAddProduct]

  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    bind_lift, matrix3, Array.index_usize, Array.index_mut_usize, Array.update, Array.set, channelAddProduct]
  apply (Array.eq_iff _ _).mpr
  simp [Array.make]

theorem channel_sweep_exec (s0 s1 s2 s3 s4 s5 s6 s7 s8 : U64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 y0 y1 y2 y3 y4 y5 y6 y7 y8 : aspis_core.field.M31) :
    aspis_core.field.qm31_accumulate_product_channels_loop0
      {start := 0#usize, «end» := 3#usize} (matrix3 s0 s1 s2 s3 s4 s5 s6 s7 s8)
      (matrix3 x0 x1 x2 x3 x4 x5 x6 x7 x8) (matrix3 y0 y1 y2 y3 y4 y5 y6 y7 y8) = Result.ok (matrix3 (channelAddProduct s0 x0 y0) (channelAddProduct s1 x1 y1) (channelAddProduct s2 x2 y2) (channelAddProduct s3 x3 y3) (channelAddProduct s4 x4 y4) (channelAddProduct s5 x5 y5) (channelAddProduct s6 x6 y6) (channelAddProduct s7 x7 y7) (channelAddProduct s8 x8 y8)) := by
  unfold aspis_core.field.qm31_accumulate_product_channels_loop0
  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    channel_row0_exec,channel_row1_exec,channel_row2_exec,bind_ok,bind_tc_ok]
  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    channel_row0_exec,channel_row1_exec,channel_row2_exec,bind_ok,bind_tc_ok]
  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    channel_row0_exec,channel_row1_exec,channel_row2_exec,bind_ok,bind_tc_ok]
  rw [loop]
  simp [aspis_core.field.qm31_accumulate_product_channels_loop0.body,
    range_three_next0,range_three_next1,range_three_next2,range_three_next3,
    channel_row0_exec,channel_row1_exec,channel_row2_exec,bind_ok,bind_tc_ok]

#print axioms range_three_next0
#print axioms range_three_next1
#print axioms range_three_next2
#print axioms range_three_next3
#print axioms channel_row0_exec
#print axioms channel_row1_exec
#print axioms channel_row2_exec
#print axioms channel_sweep_exec
end AspisRefine
