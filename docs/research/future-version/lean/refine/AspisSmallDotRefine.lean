import AspisChannelAccumulateRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

theorem usize_small_add_one (x : Usize) (h : x.val < 4) :
    (Usize.wrapping_add x 1#usize).val = x.val + 1 := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def]
  apply Nat.mod_eq_of_lt
  have hb := (4#usize).hBounds
  change 4 < 2^UScalarTy.Usize.numBits at hb
  change x.val + 1 < 2^UScalarTy.Usize.numBits
  omega

theorem qm31_sum_products2_refines (x0 x1 y0 y1 : aspis_core.field.QM31)
    (hx : ∀ x ∈ [x0,x1], CanonQM31 x) (hy : ∀ y ∈ [y0,y1], CanonQM31 y) :
    ∃ z, aspis_core.field.qm31_sum_products2 (Array.make 2#usize [x0,x1])
      (Array.make 2#usize [y0,y1]) = Result.ok z ∧ CanonQM31 z ∧
      absQM31 z = absQM31 x0 * absQM31 y0 + absQM31 x1 * absQM31 y1 := by
  obtain ⟨s0_0,s0_1,s0_2,s0_3,s0_4,s0_5,s0_6,s0_7,s0_8,h0,b0,e0⟩ := qm31_accumulate_channels_refines 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0 (by decide) (by simp) x0 y0 (hx x0 (by simp)) (hy y0 (by simp))
  have inc0 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  obtain ⟨s1_0,s1_1,s1_2,s1_3,s1_4,s1_5,s1_6,s1_7,s1_8,h1,b1,e1⟩ := qm31_accumulate_channels_refines s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 s0_7 s0_8 1 (by decide) b0 x1 y1 (hx x1 (by simp)) (hy y1 (by simp))
  have inc1 : Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  have done2 : aspis_core.field.qm31_sum_products_small_loop (Array.make 2#usize [x0,x1]) (Array.make 2#usize [y0,y1]) (matrix3 s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8) 2#usize = Result.ok (matrix3 s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8) := by
    unfold aspis_core.field.qm31_sum_products_small_loop
    rw [loop]
    simp [aspis_core.field.qm31_sum_products_small_loop.body]
  have done1 : aspis_core.field.qm31_sum_products_small_loop (Array.make 2#usize [x0,x1]) (Array.make 2#usize [y0,y1]) (matrix3 s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 s0_7 s0_8) 1#usize = Result.ok (matrix3 s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8) := by
    unfold aspis_core.field.qm31_sum_products_small_loop at done2 ⊢
    rw [loop]
    simpa [aspis_core.field.qm31_sum_products_small_loop.body,Array.index_usize,bind_lift,h1,inc1] using done2
  have done0 : aspis_core.field.qm31_sum_products_small_loop (Array.make 2#usize [x0,x1]) (Array.make 2#usize [y0,y1]) (matrix3 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64) 0#usize = Result.ok (matrix3 s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8) := by
    unfold aspis_core.field.qm31_sum_products_small_loop at done1 ⊢
    rw [loop]
    simpa [aspis_core.field.qm31_sum_products_small_loop.body,Array.index_usize,bind_lift,h0,inc0] using done1
  obtain ⟨z,hz,cz,ez⟩ := channel_qm_reconstruct_refines s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [aspis_core.field.qm31_sum_products2, aspis_core.field.qm31_sum_products_small]
    change (do
      let s ← aspis_core.field.qm31_sum_products_small_loop (Array.make 2#usize [x0,x1]) (Array.make 2#usize [y0,y1])
        (matrix3 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64) 0#usize
      aspis_core.field.qm31_from_karatsuba_channel_sums s) = _
    rw [done0]
    simpa only [bind_tc_ok, matrix3] using hz
  · change absQM31 z = channelQM s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8 at ez
    rw [e1, e0] at ez
    simpa [channelQM,channelCM] using ez
#print axioms qm31_sum_products2_refines

theorem qm31_sum_products3_refines (x0 x1 x2 y0 y1 y2 : aspis_core.field.QM31)
    (hx : ∀ x ∈ [x0,x1,x2], CanonQM31 x) (hy : ∀ y ∈ [y0,y1,y2], CanonQM31 y) :
    ∃ z, aspis_core.field.qm31_sum_products3 (Array.make 3#usize [x0,x1,x2])
      (Array.make 3#usize [y0,y1,y2]) = Result.ok z ∧ CanonQM31 z ∧
      absQM31 z = absQM31 x0 * absQM31 y0 + absQM31 x1 * absQM31 y1 + absQM31 x2 * absQM31 y2 := by
  obtain ⟨s0_0,s0_1,s0_2,s0_3,s0_4,s0_5,s0_6,s0_7,s0_8,h0,b0,e0⟩ := qm31_accumulate_channels_refines 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0 (by decide) (by simp) x0 y0 (hx x0 (by simp)) (hy y0 (by simp))
  have inc0 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  obtain ⟨s1_0,s1_1,s1_2,s1_3,s1_4,s1_5,s1_6,s1_7,s1_8,h1,b1,e1⟩ := qm31_accumulate_channels_refines s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 s0_7 s0_8 1 (by decide) b0 x1 y1 (hx x1 (by simp)) (hy y1 (by simp))
  have inc1 : Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  obtain ⟨s2_0,s2_1,s2_2,s2_3,s2_4,s2_5,s2_6,s2_7,s2_8,h2,b2,e2⟩ := qm31_accumulate_channels_refines s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8 2 (by decide) b1 x2 y2 (hx x2 (by simp)) (hy y2 (by simp))
  have inc2 : Usize.wrapping_add 2#usize 1#usize = 3#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  have done3 : aspis_core.field.qm31_sum_products_small_loop (Array.make 3#usize [x0,x1,x2]) (Array.make 3#usize [y0,y1,y2]) (matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8) 3#usize = Result.ok (matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8) := by
    unfold aspis_core.field.qm31_sum_products_small_loop
    rw [loop]
    simp [aspis_core.field.qm31_sum_products_small_loop.body]
  have done2 : aspis_core.field.qm31_sum_products_small_loop (Array.make 3#usize [x0,x1,x2]) (Array.make 3#usize [y0,y1,y2]) (matrix3 s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8) 2#usize = Result.ok (matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8) := by
    unfold aspis_core.field.qm31_sum_products_small_loop at done3 ⊢
    rw [loop]
    simpa [aspis_core.field.qm31_sum_products_small_loop.body,Array.index_usize,bind_lift,h2,inc2] using done3
  have done1 : aspis_core.field.qm31_sum_products_small_loop (Array.make 3#usize [x0,x1,x2]) (Array.make 3#usize [y0,y1,y2]) (matrix3 s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 s0_7 s0_8) 1#usize = Result.ok (matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8) := by
    unfold aspis_core.field.qm31_sum_products_small_loop at done2 ⊢
    rw [loop]
    simpa [aspis_core.field.qm31_sum_products_small_loop.body,Array.index_usize,bind_lift,h1,inc1] using done2
  have done0 : aspis_core.field.qm31_sum_products_small_loop (Array.make 3#usize [x0,x1,x2]) (Array.make 3#usize [y0,y1,y2]) (matrix3 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64) 0#usize = Result.ok (matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8) := by
    unfold aspis_core.field.qm31_sum_products_small_loop at done1 ⊢
    rw [loop]
    simpa [aspis_core.field.qm31_sum_products_small_loop.body,Array.index_usize,bind_lift,h0,inc0] using done1
  obtain ⟨z,hz,cz,ez⟩ := channel_qm_reconstruct_refines s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [aspis_core.field.qm31_sum_products3, aspis_core.field.qm31_sum_products_small]
    change (do
      let s ← aspis_core.field.qm31_sum_products_small_loop (Array.make 3#usize [x0,x1,x2]) (Array.make 3#usize [y0,y1,y2])
        (matrix3 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64) 0#usize
      aspis_core.field.qm31_from_karatsuba_channel_sums s) = _
    rw [done0]
    simpa only [bind_tc_ok, matrix3] using hz
  · change absQM31 z = channelQM s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8 at ez
    rw [e2, e1, e0] at ez
    simpa [channelQM,channelCM] using ez
#print axioms qm31_sum_products3_refines

theorem qm31_sum_products4_refines (x0 x1 x2 x3 y0 y1 y2 y3 : aspis_core.field.QM31)
    (hx : ∀ x ∈ [x0,x1,x2,x3], CanonQM31 x) (hy : ∀ y ∈ [y0,y1,y2,y3], CanonQM31 y) :
    ∃ z, aspis_core.field.qm31_sum_products4 (Array.make 4#usize [x0,x1,x2,x3])
      (Array.make 4#usize [y0,y1,y2,y3]) = Result.ok z ∧ CanonQM31 z ∧
      absQM31 z = absQM31 x0 * absQM31 y0 + absQM31 x1 * absQM31 y1 + absQM31 x2 * absQM31 y2 + absQM31 x3 * absQM31 y3 := by
  obtain ⟨s0_0,s0_1,s0_2,s0_3,s0_4,s0_5,s0_6,s0_7,s0_8,h0,b0,e0⟩ := qm31_accumulate_channels_refines 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0 (by decide) (by simp) x0 y0 (hx x0 (by simp)) (hy y0 (by simp))
  have inc0 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  obtain ⟨s1_0,s1_1,s1_2,s1_3,s1_4,s1_5,s1_6,s1_7,s1_8,h1,b1,e1⟩ := qm31_accumulate_channels_refines s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 s0_7 s0_8 1 (by decide) b0 x1 y1 (hx x1 (by simp)) (hy y1 (by simp))
  have inc1 : Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  obtain ⟨s2_0,s2_1,s2_2,s2_3,s2_4,s2_5,s2_6,s2_7,s2_8,h2,b2,e2⟩ := qm31_accumulate_channels_refines s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8 2 (by decide) b1 x2 y2 (hx x2 (by simp)) (hy y2 (by simp))
  have inc2 : Usize.wrapping_add 2#usize 1#usize = 3#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  obtain ⟨s3_0,s3_1,s3_2,s3_3,s3_4,s3_5,s3_6,s3_7,s3_8,h3,b3,e3⟩ := qm31_accumulate_channels_refines s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8 3 (by decide) b2 x3 y3 (hx x3 (by simp)) (hy y3 (by simp))
  have inc3 : Usize.wrapping_add 3#usize 1#usize = 4#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  have done4 : aspis_core.field.qm31_sum_products_small_loop (Array.make 4#usize [x0,x1,x2,x3]) (Array.make 4#usize [y0,y1,y2,y3]) (matrix3 s3_0 s3_1 s3_2 s3_3 s3_4 s3_5 s3_6 s3_7 s3_8) 4#usize = Result.ok (matrix3 s3_0 s3_1 s3_2 s3_3 s3_4 s3_5 s3_6 s3_7 s3_8) := by
    unfold aspis_core.field.qm31_sum_products_small_loop
    rw [loop]
    simp [aspis_core.field.qm31_sum_products_small_loop.body]
  have done3 : aspis_core.field.qm31_sum_products_small_loop (Array.make 4#usize [x0,x1,x2,x3]) (Array.make 4#usize [y0,y1,y2,y3]) (matrix3 s2_0 s2_1 s2_2 s2_3 s2_4 s2_5 s2_6 s2_7 s2_8) 3#usize = Result.ok (matrix3 s3_0 s3_1 s3_2 s3_3 s3_4 s3_5 s3_6 s3_7 s3_8) := by
    unfold aspis_core.field.qm31_sum_products_small_loop at done4 ⊢
    rw [loop]
    simpa [aspis_core.field.qm31_sum_products_small_loop.body,Array.index_usize,bind_lift,h3,inc3] using done4
  have done2 : aspis_core.field.qm31_sum_products_small_loop (Array.make 4#usize [x0,x1,x2,x3]) (Array.make 4#usize [y0,y1,y2,y3]) (matrix3 s1_0 s1_1 s1_2 s1_3 s1_4 s1_5 s1_6 s1_7 s1_8) 2#usize = Result.ok (matrix3 s3_0 s3_1 s3_2 s3_3 s3_4 s3_5 s3_6 s3_7 s3_8) := by
    unfold aspis_core.field.qm31_sum_products_small_loop at done3 ⊢
    rw [loop]
    simpa [aspis_core.field.qm31_sum_products_small_loop.body,Array.index_usize,bind_lift,h2,inc2] using done3
  have done1 : aspis_core.field.qm31_sum_products_small_loop (Array.make 4#usize [x0,x1,x2,x3]) (Array.make 4#usize [y0,y1,y2,y3]) (matrix3 s0_0 s0_1 s0_2 s0_3 s0_4 s0_5 s0_6 s0_7 s0_8) 1#usize = Result.ok (matrix3 s3_0 s3_1 s3_2 s3_3 s3_4 s3_5 s3_6 s3_7 s3_8) := by
    unfold aspis_core.field.qm31_sum_products_small_loop at done2 ⊢
    rw [loop]
    simpa [aspis_core.field.qm31_sum_products_small_loop.body,Array.index_usize,bind_lift,h1,inc1] using done2
  have done0 : aspis_core.field.qm31_sum_products_small_loop (Array.make 4#usize [x0,x1,x2,x3]) (Array.make 4#usize [y0,y1,y2,y3]) (matrix3 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64) 0#usize = Result.ok (matrix3 s3_0 s3_1 s3_2 s3_3 s3_4 s3_5 s3_6 s3_7 s3_8) := by
    unfold aspis_core.field.qm31_sum_products_small_loop at done1 ⊢
    rw [loop]
    simpa [aspis_core.field.qm31_sum_products_small_loop.body,Array.index_usize,bind_lift,h0,inc0] using done1
  obtain ⟨z,hz,cz,ez⟩ := channel_qm_reconstruct_refines s3_0 s3_1 s3_2 s3_3 s3_4 s3_5 s3_6 s3_7 s3_8
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [aspis_core.field.qm31_sum_products4, aspis_core.field.qm31_sum_products_small]
    change (do
      let s ← aspis_core.field.qm31_sum_products_small_loop (Array.make 4#usize [x0,x1,x2,x3]) (Array.make 4#usize [y0,y1,y2,y3])
        (matrix3 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64) 0#usize
      aspis_core.field.qm31_from_karatsuba_channel_sums s) = _
    rw [done0]
    simpa only [bind_tc_ok, matrix3] using hz
  · change absQM31 z = channelQM s3_0 s3_1 s3_2 s3_3 s3_4 s3_5 s3_6 s3_7 s3_8 at ez
    rw [e3, e2, e1, e0] at ez
    simpa [channelQM,channelCM] using ez
#print axioms qm31_sum_products4_refines

#print axioms usize_small_add_one
end AspisRefine
