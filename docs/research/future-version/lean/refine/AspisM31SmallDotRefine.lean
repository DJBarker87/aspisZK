import AspisM31DotStepRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Exact 0-term scalar dot shape, with only canonical input hypotheses. -/
theorem qm31_m31_dot0_refines
    (hw : ∀ w ∈ [], CanonQM31 w) (hv : ∀ v ∈ [], CanonM31 v) :
    ∃ z, aspis_core.field.qm31_m31_dot (Array.make 0#usize []).to_slice (Array.make 0#usize []).to_slice = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = 0 := by
  have done0 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 0#usize []).to_slice (Array.make 0#usize []).to_slice
    (Array.make 4#usize [0#u64,0#u64,0#u64,0#u64]) 0#usize = Result.ok (Array.make 4#usize [0#u64,0#u64,0#u64,0#u64]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0
    rw [loop]
    simp [aspis_core.field.qm31_m31_dot_loop0.body,Array.to_slice,Slice.len]
  obtain ⟨z,hz,cz,ez⟩ := qm31_dot_finish 0#u64 0#u64 0#u64 0#u64
  refine ⟨z, ?_, cz, ?_⟩
  · have hwlen : Slice.len (Array.make (α := aspis_core.field.QM31) 0#usize []).to_slice = 0#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    have hvlen : Slice.len (Array.make (α := aspis_core.field.M31) 0#usize []).to_slice = 0#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    have hsmall : 0#usize ≤ 4#usize := by decide
    simp only [aspis_core.field.qm31_m31_dot,hwlen,hvlen,massert,hsmall,decide_true,ite_true,bind_ok]
    have hd0 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 0#usize []).to_slice (Array.make 0#usize []).to_slice
      (Array.repeat 4#usize 0#u64) 0#usize = Result.ok (Array.make 4#usize [0#u64,0#u64,0#u64,0#u64]) := by
      simpa [Array.repeat,Array.make] using done0
    rw [hd0]
    simpa [Array.index_usize] using hz
  · simpa [rawQ] using ez
#print axioms qm31_m31_dot0_refines
/-- Exact 1-term scalar dot shape, with only canonical input hypotheses. -/
theorem qm31_m31_dot1_refines (w0 : aspis_core.field.QM31) (v0 : aspis_core.field.M31)
    (hw : ∀ w ∈ [w0], CanonQM31 w) (hv : ∀ v ∈ [v0], CanonM31 v) :
    ∃ z, aspis_core.field.qm31_m31_dot (Array.make 1#usize [w0]).to_slice (Array.make 1#usize [v0]).to_slice = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 w0 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v0))) := by
  obtain ⟨s0_0,s0_1,s0_2,s0_3,h0,b0,e0⟩ := qm31_dot_raw_step (Array.make 1#usize [w0]).to_slice (Array.make 1#usize [v0]).to_slice 0#usize w0 v0
    (by simp [Array.to_slice,Slice.index_usize]) (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.len]) 0#u64 0#u64 0#u64 0#u64 0 (by decide) (by simp) (hw w0 (by simp)) (hv v0 (by simp))
  have inc0 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  have done1 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 1#usize [w0]).to_slice (Array.make 1#usize [v0]).to_slice
    (Array.make 4#usize [s0_0,s0_1,s0_2,s0_3]) 1#usize = Result.ok (Array.make 4#usize [s0_0,s0_1,s0_2,s0_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0
    rw [loop]
    simp [aspis_core.field.qm31_m31_dot_loop0.body,Array.to_slice,Slice.len]
  have done0 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 1#usize [w0]).to_slice (Array.make 1#usize [v0]).to_slice
    (Array.make 4#usize [0#u64,0#u64,0#u64,0#u64]) 0#usize = Result.ok (Array.make 4#usize [s0_0,s0_1,s0_2,s0_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0 at done1 ⊢
    rw [loop]
    simpa only [h0,inc0,bind_ok,bind_tc_ok] using done1
  obtain ⟨z,hz,cz,ez⟩ := qm31_dot_finish s0_0 s0_1 s0_2 s0_3
  refine ⟨z, ?_, cz, ?_⟩
  · have hwlen : Slice.len (Array.make 1#usize [w0]).to_slice = 1#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    have hvlen : Slice.len (Array.make 1#usize [v0]).to_slice = 1#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    have hsmall : 1#usize ≤ 4#usize := by decide
    simp only [aspis_core.field.qm31_m31_dot,hwlen,hvlen,massert,hsmall,decide_true,ite_true,bind_ok]
    have hd0 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 1#usize [w0]).to_slice (Array.make 1#usize [v0]).to_slice
      (Array.repeat 4#usize 0#u64) 0#usize = Result.ok (Array.make 4#usize [s0_0,s0_1,s0_2,s0_3]) := by
      simpa [Array.repeat,Array.make] using done0
    rw [hd0]
    simpa [Array.index_usize] using hz
  · rw [e0] at ez
    simpa [rawQ] using ez
#print axioms qm31_m31_dot1_refines
/-- Exact 2-term scalar dot shape, with only canonical input hypotheses. -/
theorem qm31_m31_dot2_refines (w0 w1 : aspis_core.field.QM31) (v0 v1 : aspis_core.field.M31)
    (hw : ∀ w ∈ [w0,w1], CanonQM31 w) (hv : ∀ v ∈ [v0,v1], CanonM31 v) :
    ∃ z, aspis_core.field.qm31_m31_dot (Array.make 2#usize [w0,w1]).to_slice (Array.make 2#usize [v0,v1]).to_slice = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 w0 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v0))) + absQM31 w1 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v1))) := by
  obtain ⟨s0_0,s0_1,s0_2,s0_3,h0,b0,e0⟩ := qm31_dot_raw_step (Array.make 2#usize [w0,w1]).to_slice (Array.make 2#usize [v0,v1]).to_slice 0#usize w0 v0
    (by simp [Array.to_slice,Slice.index_usize]) (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.len]) 0#u64 0#u64 0#u64 0#u64 0 (by decide) (by simp) (hw w0 (by simp)) (hv v0 (by simp))
  have inc0 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  obtain ⟨s1_0,s1_1,s1_2,s1_3,h1,b1,e1⟩ := qm31_dot_raw_step (Array.make 2#usize [w0,w1]).to_slice (Array.make 2#usize [v0,v1]).to_slice 1#usize w1 v1
    (by simp [Array.to_slice,Slice.index_usize]) (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.len]) s0_0 s0_1 s0_2 s0_3 1 (by decide) b0 (hw w1 (by simp)) (hv v1 (by simp))
  have inc1 : Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  have done2 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 2#usize [w0,w1]).to_slice (Array.make 2#usize [v0,v1]).to_slice
    (Array.make 4#usize [s1_0,s1_1,s1_2,s1_3]) 2#usize = Result.ok (Array.make 4#usize [s1_0,s1_1,s1_2,s1_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0
    rw [loop]
    simp [aspis_core.field.qm31_m31_dot_loop0.body,Array.to_slice,Slice.len]
  have done1 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 2#usize [w0,w1]).to_slice (Array.make 2#usize [v0,v1]).to_slice
    (Array.make 4#usize [s0_0,s0_1,s0_2,s0_3]) 1#usize = Result.ok (Array.make 4#usize [s1_0,s1_1,s1_2,s1_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0 at done2 ⊢
    rw [loop]
    simpa only [h1,inc1,bind_ok,bind_tc_ok] using done2
  have done0 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 2#usize [w0,w1]).to_slice (Array.make 2#usize [v0,v1]).to_slice
    (Array.make 4#usize [0#u64,0#u64,0#u64,0#u64]) 0#usize = Result.ok (Array.make 4#usize [s1_0,s1_1,s1_2,s1_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0 at done1 ⊢
    rw [loop]
    simpa only [h0,inc0,bind_ok,bind_tc_ok] using done1
  obtain ⟨z,hz,cz,ez⟩ := qm31_dot_finish s1_0 s1_1 s1_2 s1_3
  refine ⟨z, ?_, cz, ?_⟩
  · have hwlen : Slice.len (Array.make 2#usize [w0,w1]).to_slice = 2#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    have hvlen : Slice.len (Array.make 2#usize [v0,v1]).to_slice = 2#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    have hsmall : 2#usize ≤ 4#usize := by decide
    simp only [aspis_core.field.qm31_m31_dot,hwlen,hvlen,massert,hsmall,decide_true,ite_true,bind_ok]
    have hd0 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 2#usize [w0,w1]).to_slice (Array.make 2#usize [v0,v1]).to_slice
      (Array.repeat 4#usize 0#u64) 0#usize = Result.ok (Array.make 4#usize [s1_0,s1_1,s1_2,s1_3]) := by
      simpa [Array.repeat,Array.make] using done0
    rw [hd0]
    simpa [Array.index_usize] using hz
  · rw [e1,e0] at ez
    simpa [rawQ] using ez
#print axioms qm31_m31_dot2_refines
/-- Exact 3-term scalar dot shape, with only canonical input hypotheses. -/
theorem qm31_m31_dot3_refines (w0 w1 w2 : aspis_core.field.QM31) (v0 v1 v2 : aspis_core.field.M31)
    (hw : ∀ w ∈ [w0,w1,w2], CanonQM31 w) (hv : ∀ v ∈ [v0,v1,v2], CanonM31 v) :
    ∃ z, aspis_core.field.qm31_m31_dot (Array.make 3#usize [w0,w1,w2]).to_slice (Array.make 3#usize [v0,v1,v2]).to_slice = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 w0 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v0))) + absQM31 w1 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v1))) + absQM31 w2 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v2))) := by
  obtain ⟨s0_0,s0_1,s0_2,s0_3,h0,b0,e0⟩ := qm31_dot_raw_step (Array.make 3#usize [w0,w1,w2]).to_slice (Array.make 3#usize [v0,v1,v2]).to_slice 0#usize w0 v0
    (by simp [Array.to_slice,Slice.index_usize]) (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.len]) 0#u64 0#u64 0#u64 0#u64 0 (by decide) (by simp) (hw w0 (by simp)) (hv v0 (by simp))
  have inc0 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  obtain ⟨s1_0,s1_1,s1_2,s1_3,h1,b1,e1⟩ := qm31_dot_raw_step (Array.make 3#usize [w0,w1,w2]).to_slice (Array.make 3#usize [v0,v1,v2]).to_slice 1#usize w1 v1
    (by simp [Array.to_slice,Slice.index_usize]) (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.len]) s0_0 s0_1 s0_2 s0_3 1 (by decide) b0 (hw w1 (by simp)) (hv v1 (by simp))
  have inc1 : Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  obtain ⟨s2_0,s2_1,s2_2,s2_3,h2,b2,e2⟩ := qm31_dot_raw_step (Array.make 3#usize [w0,w1,w2]).to_slice (Array.make 3#usize [v0,v1,v2]).to_slice 2#usize w2 v2
    (by simp [Array.to_slice,Slice.index_usize]) (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.len]) s1_0 s1_1 s1_2 s1_3 2 (by decide) b1 (hw w2 (by simp)) (hv v2 (by simp))
  have inc2 : Usize.wrapping_add 2#usize 1#usize = 3#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  have done3 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 3#usize [w0,w1,w2]).to_slice (Array.make 3#usize [v0,v1,v2]).to_slice
    (Array.make 4#usize [s2_0,s2_1,s2_2,s2_3]) 3#usize = Result.ok (Array.make 4#usize [s2_0,s2_1,s2_2,s2_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0
    rw [loop]
    simp [aspis_core.field.qm31_m31_dot_loop0.body,Array.to_slice,Slice.len]
  have done2 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 3#usize [w0,w1,w2]).to_slice (Array.make 3#usize [v0,v1,v2]).to_slice
    (Array.make 4#usize [s1_0,s1_1,s1_2,s1_3]) 2#usize = Result.ok (Array.make 4#usize [s2_0,s2_1,s2_2,s2_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0 at done3 ⊢
    rw [loop]
    simpa only [h2,inc2,bind_ok,bind_tc_ok] using done3
  have done1 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 3#usize [w0,w1,w2]).to_slice (Array.make 3#usize [v0,v1,v2]).to_slice
    (Array.make 4#usize [s0_0,s0_1,s0_2,s0_3]) 1#usize = Result.ok (Array.make 4#usize [s2_0,s2_1,s2_2,s2_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0 at done2 ⊢
    rw [loop]
    simpa only [h1,inc1,bind_ok,bind_tc_ok] using done2
  have done0 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 3#usize [w0,w1,w2]).to_slice (Array.make 3#usize [v0,v1,v2]).to_slice
    (Array.make 4#usize [0#u64,0#u64,0#u64,0#u64]) 0#usize = Result.ok (Array.make 4#usize [s2_0,s2_1,s2_2,s2_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0 at done1 ⊢
    rw [loop]
    simpa only [h0,inc0,bind_ok,bind_tc_ok] using done1
  obtain ⟨z,hz,cz,ez⟩ := qm31_dot_finish s2_0 s2_1 s2_2 s2_3
  refine ⟨z, ?_, cz, ?_⟩
  · have hwlen : Slice.len (Array.make 3#usize [w0,w1,w2]).to_slice = 3#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    have hvlen : Slice.len (Array.make 3#usize [v0,v1,v2]).to_slice = 3#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    have hsmall : 3#usize ≤ 4#usize := by decide
    simp only [aspis_core.field.qm31_m31_dot,hwlen,hvlen,massert,hsmall,decide_true,ite_true,bind_ok]
    have hd0 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 3#usize [w0,w1,w2]).to_slice (Array.make 3#usize [v0,v1,v2]).to_slice
      (Array.repeat 4#usize 0#u64) 0#usize = Result.ok (Array.make 4#usize [s2_0,s2_1,s2_2,s2_3]) := by
      simpa [Array.repeat,Array.make] using done0
    rw [hd0]
    simpa [Array.index_usize] using hz
  · rw [e2,e1,e0] at ez
    simpa [rawQ] using ez
#print axioms qm31_m31_dot3_refines
/-- Exact 4-term scalar dot shape, with only canonical input hypotheses. -/
theorem qm31_m31_dot4_refines (w0 w1 w2 w3 : aspis_core.field.QM31) (v0 v1 v2 v3 : aspis_core.field.M31)
    (hw : ∀ w ∈ [w0,w1,w2,w3], CanonQM31 w) (hv : ∀ v ∈ [v0,v1,v2,v3], CanonM31 v) :
    ∃ z, aspis_core.field.qm31_m31_dot (Array.make 4#usize [w0,w1,w2,w3]).to_slice (Array.make 4#usize [v0,v1,v2,v3]).to_slice = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 w0 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v0))) + absQM31 w1 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v1))) + absQM31 w2 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v2))) + absQM31 w3 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v3))) := by
  obtain ⟨s0_0,s0_1,s0_2,s0_3,h0,b0,e0⟩ := qm31_dot_raw_step (Array.make 4#usize [w0,w1,w2,w3]).to_slice (Array.make 4#usize [v0,v1,v2,v3]).to_slice 0#usize w0 v0
    (by simp [Array.to_slice,Slice.index_usize]) (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.len]) 0#u64 0#u64 0#u64 0#u64 0 (by decide) (by simp) (hw w0 (by simp)) (hv v0 (by simp))
  have inc0 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  obtain ⟨s1_0,s1_1,s1_2,s1_3,h1,b1,e1⟩ := qm31_dot_raw_step (Array.make 4#usize [w0,w1,w2,w3]).to_slice (Array.make 4#usize [v0,v1,v2,v3]).to_slice 1#usize w1 v1
    (by simp [Array.to_slice,Slice.index_usize]) (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.len]) s0_0 s0_1 s0_2 s0_3 1 (by decide) b0 (hw w1 (by simp)) (hv v1 (by simp))
  have inc1 : Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  obtain ⟨s2_0,s2_1,s2_2,s2_3,h2,b2,e2⟩ := qm31_dot_raw_step (Array.make 4#usize [w0,w1,w2,w3]).to_slice (Array.make 4#usize [v0,v1,v2,v3]).to_slice 2#usize w2 v2
    (by simp [Array.to_slice,Slice.index_usize]) (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.len]) s1_0 s1_1 s1_2 s1_3 2 (by decide) b1 (hw w2 (by simp)) (hv v2 (by simp))
  have inc2 : Usize.wrapping_add 2#usize 1#usize = 3#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  obtain ⟨s3_0,s3_1,s3_2,s3_3,h3,b3,e3⟩ := qm31_dot_raw_step (Array.make 4#usize [w0,w1,w2,w3]).to_slice (Array.make 4#usize [v0,v1,v2,v3]).to_slice 3#usize w3 v3
    (by simp [Array.to_slice,Slice.index_usize]) (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.len]) s2_0 s2_1 s2_2 s2_3 3 (by decide) b2 (hw w3 (by simp)) (hv v3 (by simp))
  have inc3 : Usize.wrapping_add 3#usize 1#usize = 4#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  have done4 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 4#usize [w0,w1,w2,w3]).to_slice (Array.make 4#usize [v0,v1,v2,v3]).to_slice
    (Array.make 4#usize [s3_0,s3_1,s3_2,s3_3]) 4#usize = Result.ok (Array.make 4#usize [s3_0,s3_1,s3_2,s3_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0
    rw [loop]
    simp [aspis_core.field.qm31_m31_dot_loop0.body,Array.to_slice,Slice.len]
  have done3 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 4#usize [w0,w1,w2,w3]).to_slice (Array.make 4#usize [v0,v1,v2,v3]).to_slice
    (Array.make 4#usize [s2_0,s2_1,s2_2,s2_3]) 3#usize = Result.ok (Array.make 4#usize [s3_0,s3_1,s3_2,s3_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0 at done4 ⊢
    rw [loop]
    simpa only [h3,inc3,bind_ok,bind_tc_ok] using done4
  have done2 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 4#usize [w0,w1,w2,w3]).to_slice (Array.make 4#usize [v0,v1,v2,v3]).to_slice
    (Array.make 4#usize [s1_0,s1_1,s1_2,s1_3]) 2#usize = Result.ok (Array.make 4#usize [s3_0,s3_1,s3_2,s3_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0 at done3 ⊢
    rw [loop]
    simpa only [h2,inc2,bind_ok,bind_tc_ok] using done3
  have done1 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 4#usize [w0,w1,w2,w3]).to_slice (Array.make 4#usize [v0,v1,v2,v3]).to_slice
    (Array.make 4#usize [s0_0,s0_1,s0_2,s0_3]) 1#usize = Result.ok (Array.make 4#usize [s3_0,s3_1,s3_2,s3_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0 at done2 ⊢
    rw [loop]
    simpa only [h1,inc1,bind_ok,bind_tc_ok] using done2
  have done0 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 4#usize [w0,w1,w2,w3]).to_slice (Array.make 4#usize [v0,v1,v2,v3]).to_slice
    (Array.make 4#usize [0#u64,0#u64,0#u64,0#u64]) 0#usize = Result.ok (Array.make 4#usize [s3_0,s3_1,s3_2,s3_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop0 at done1 ⊢
    rw [loop]
    simpa only [h0,inc0,bind_ok,bind_tc_ok] using done1
  obtain ⟨z,hz,cz,ez⟩ := qm31_dot_finish s3_0 s3_1 s3_2 s3_3
  refine ⟨z, ?_, cz, ?_⟩
  · have hwlen : Slice.len (Array.make 4#usize [w0,w1,w2,w3]).to_slice = 4#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    have hvlen : Slice.len (Array.make 4#usize [v0,v1,v2,v3]).to_slice = 4#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    have hsmall : 4#usize ≤ 4#usize := by decide
    simp only [aspis_core.field.qm31_m31_dot,hwlen,hvlen,massert,hsmall,decide_true,ite_true,bind_ok]
    have hd0 : aspis_core.field.qm31_m31_dot_loop0 (Array.make 4#usize [w0,w1,w2,w3]).to_slice (Array.make 4#usize [v0,v1,v2,v3]).to_slice
      (Array.repeat 4#usize 0#u64) 0#usize = Result.ok (Array.make 4#usize [s3_0,s3_1,s3_2,s3_3]) := by
      simpa [Array.repeat,Array.make] using done0
    rw [hd0]
    simpa [Array.index_usize] using hz
  · rw [e3,e2,e1,e0] at ez
    simpa [rawQ] using ez
#print axioms qm31_m31_dot4_refines
end AspisRefine
