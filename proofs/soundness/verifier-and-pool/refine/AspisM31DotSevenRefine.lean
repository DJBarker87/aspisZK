import AspisM31DotGroupsRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- The seven-term shape used by the only two emitted qm31_m31_dot callers.
Canonicality remains a hypothesis for the later caller lane to discharge. -/
theorem qm31_m31_dot7_refines (w0 w1 w2 w3 w4 w5 w6 : aspis_core.field.QM31)
    (v0 v1 v2 v3 v4 v5 v6 : aspis_core.field.M31)
    (hw : ∀ w ∈ [w0,w1,w2,w3,w4,w5,w6], CanonQM31 w)
    (hv : ∀ v ∈ [v0,v1,v2,v3,v4,v5,v6], CanonM31 v) :
    ∃ z, aspis_core.field.qm31_m31_dot (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 w0 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v0))) + absQM31 w1 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v1))) + absQM31 w2 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v2))) + absQM31 w3 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v3))) + absQM31 w4 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v4))) + absQM31 w5 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v5))) + absQM31 w6 * (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v6))) := by
  have hsize : 8 < Usize.size := by
    rw [← UScalar.size_UScalarTyUsize,UScalar.size_def]
    exact (8#usize).hBounds
  have mod4 : 4 % Usize.size = 4 := Nat.mod_eq_of_lt (by omega)
  have mod8 : 8 % Usize.size = 8 := Nat.mod_eq_of_lt hsize
  obtain ⟨r0_0,r0_1,r0_2,r0_3,h0,b0,e0⟩ := qm31_dot_range_raw_step (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice 0#usize
    {start := 0#usize, «end» := 4#usize} {start := 1#usize, «end» := 4#usize}
    range_4_next0 w0 v0 (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.index_usize]) 0#u64 0#u64 0#u64 0#u64 0 (by decide) (by simp) (hw w0 (by simp)) (hv v0 (by simp))
  obtain ⟨r1_0,r1_1,r1_2,r1_3,h1,b1,e1⟩ := qm31_dot_range_raw_step (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice 1#usize
    {start := 1#usize, «end» := 4#usize} {start := 2#usize, «end» := 4#usize}
    range_4_next1 w1 v1 (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.index_usize]) r0_0 r0_1 r0_2 r0_3 1 (by decide) b0 (hw w1 (by simp)) (hv v1 (by simp))
  obtain ⟨r2_0,r2_1,r2_2,r2_3,h2,b2,e2⟩ := qm31_dot_range_raw_step (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice 2#usize
    {start := 2#usize, «end» := 4#usize} {start := 3#usize, «end» := 4#usize}
    range_4_next2 w2 v2 (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.index_usize]) r1_0 r1_1 r1_2 r1_3 2 (by decide) b1 (hw w2 (by simp)) (hv v2 (by simp))
  obtain ⟨r3_0,r3_1,r3_2,r3_3,h3,b3,e3⟩ := qm31_dot_range_raw_step (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice 3#usize
    {start := 3#usize, «end» := 4#usize} {start := 4#usize, «end» := 4#usize}
    range_4_next3 w3 v3 (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.index_usize]) r2_0 r2_1 r2_2 r2_3 3 (by decide) b2 (hw w3 (by simp)) (hv v3 (by simp))
  have rawDone4 : aspis_core.field.qm31_m31_dot_loop1_loop0
    {start := 4#usize, «end» := 4#usize} (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice (Array.make 4#usize [r3_0,r3_1,r3_2,r3_3]) = Result.ok (Array.make 4#usize [r3_0,r3_1,r3_2,r3_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop0
    rw [loop]
    simp [aspis_core.field.qm31_m31_dot_loop1_loop0.body,range_4_next4]
  have rawDone3 : aspis_core.field.qm31_m31_dot_loop1_loop0
    {start := 3#usize, «end» := 4#usize} (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice (Array.make 4#usize [r2_0,r2_1,r2_2,r2_3]) = Result.ok (Array.make 4#usize [r3_0,r3_1,r3_2,r3_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop0 at rawDone4 ⊢
    rw [loop]
    simpa only [h3,bind_ok,bind_tc_ok] using rawDone4
  have rawDone2 : aspis_core.field.qm31_m31_dot_loop1_loop0
    {start := 2#usize, «end» := 4#usize} (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice (Array.make 4#usize [r1_0,r1_1,r1_2,r1_3]) = Result.ok (Array.make 4#usize [r3_0,r3_1,r3_2,r3_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop0 at rawDone3 ⊢
    rw [loop]
    simpa only [h2,bind_ok,bind_tc_ok] using rawDone3
  have rawDone1 : aspis_core.field.qm31_m31_dot_loop1_loop0
    {start := 1#usize, «end» := 4#usize} (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice (Array.make 4#usize [r0_0,r0_1,r0_2,r0_3]) = Result.ok (Array.make 4#usize [r3_0,r3_1,r3_2,r3_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop0 at rawDone2 ⊢
    rw [loop]
    simpa only [h1,bind_ok,bind_tc_ok] using rawDone2
  have rawDone0 : aspis_core.field.qm31_m31_dot_loop1_loop0
    {start := 0#usize, «end» := 4#usize} (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice (Array.make 4#usize [0#u64,0#u64,0#u64,0#u64]) = Result.ok (Array.make 4#usize [r3_0,r3_1,r3_2,r3_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop0 at rawDone1 ⊢
    rw [loop]
    simpa only [h0,bind_ok,bind_tc_ok] using rawDone1
  have block0 : aspis_core.field.qm31_m31_dot_loop1_loop0
    {start := 0#usize, «end» := 4#usize} (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice
    (Array.repeat 4#usize 0#u64) = Result.ok (Array.make 4#usize [r3_0,r3_1,r3_2,r3_3]) := by
    simpa [Array.repeat,Array.make] using rawDone0
  clear rawDone0
  clear rawDone1
  clear rawDone2
  clear rawDone3
  clear rawDone4
  obtain ⟨r4_0,r4_1,r4_2,r4_3,h4,b4,e4⟩ := qm31_dot_range_raw_step (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice 4#usize
    {start := 4#usize, «end» := 7#usize} {start := 5#usize, «end» := 7#usize}
    range_7_next4 w4 v4 (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.index_usize]) 0#u64 0#u64 0#u64 0#u64 0 (by decide) (by simp) (hw w4 (by simp)) (hv v4 (by simp))
  obtain ⟨r5_0,r5_1,r5_2,r5_3,h5,b5,e5⟩ := qm31_dot_range_raw_step (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice 5#usize
    {start := 5#usize, «end» := 7#usize} {start := 6#usize, «end» := 7#usize}
    range_7_next5 w5 v5 (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.index_usize]) r4_0 r4_1 r4_2 r4_3 1 (by decide) b4 (hw w5 (by simp)) (hv v5 (by simp))
  obtain ⟨r6_0,r6_1,r6_2,r6_3,h6,b6,e6⟩ := qm31_dot_range_raw_step (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice 6#usize
    {start := 6#usize, «end» := 7#usize} {start := 7#usize, «end» := 7#usize}
    range_7_next6 w6 v6 (by simp [Array.to_slice,Slice.index_usize])
    (by simp [Array.to_slice,Slice.index_usize]) r5_0 r5_1 r5_2 r5_3 2 (by decide) b5 (hw w6 (by simp)) (hv v6 (by simp))
  have rawDone7 : aspis_core.field.qm31_m31_dot_loop1_loop0
    {start := 7#usize, «end» := 7#usize} (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice (Array.make 4#usize [r6_0,r6_1,r6_2,r6_3]) = Result.ok (Array.make 4#usize [r6_0,r6_1,r6_2,r6_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop0
    rw [loop]
    simp [aspis_core.field.qm31_m31_dot_loop1_loop0.body,range_7_next7]
  have rawDone6 : aspis_core.field.qm31_m31_dot_loop1_loop0
    {start := 6#usize, «end» := 7#usize} (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice (Array.make 4#usize [r5_0,r5_1,r5_2,r5_3]) = Result.ok (Array.make 4#usize [r6_0,r6_1,r6_2,r6_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop0 at rawDone7 ⊢
    rw [loop]
    simpa only [h6,bind_ok,bind_tc_ok] using rawDone7
  have rawDone5 : aspis_core.field.qm31_m31_dot_loop1_loop0
    {start := 5#usize, «end» := 7#usize} (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice (Array.make 4#usize [r4_0,r4_1,r4_2,r4_3]) = Result.ok (Array.make 4#usize [r6_0,r6_1,r6_2,r6_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop0 at rawDone6 ⊢
    rw [loop]
    simpa only [h5,bind_ok,bind_tc_ok] using rawDone6
  have rawDone4 : aspis_core.field.qm31_m31_dot_loop1_loop0
    {start := 4#usize, «end» := 7#usize} (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice (Array.make 4#usize [0#u64,0#u64,0#u64,0#u64]) = Result.ok (Array.make 4#usize [r6_0,r6_1,r6_2,r6_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop0 at rawDone5 ⊢
    rw [loop]
    simpa only [h4,bind_ok,bind_tc_ok] using rawDone5
  have block4 : aspis_core.field.qm31_m31_dot_loop1_loop0
    {start := 4#usize, «end» := 7#usize} (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice
    (Array.repeat 4#usize 0#u64) = Result.ok (Array.make 4#usize [r6_0,r6_1,r6_2,r6_3]) := by
    simpa [Array.repeat,Array.make] using rawDone4
  clear rawDone4
  clear rawDone5
  clear rawDone6
  clear rawDone7
  obtain ⟨g0_0,g0_1,g0_2,g0_3,gh0,gb0,ge0⟩ := qm31_dot_reduce_group r3_0 r3_1 r3_2 r3_3 0#u64 0#u64 0#u64 0#u64 0 (by decide) (by simp)
  obtain ⟨g1_0,g1_1,g1_2,g1_3,gh1,gb1,ge1⟩ := qm31_dot_reduce_group r6_0 r6_1 r6_2 r6_3 g0_0 g0_1 g0_2 g0_3 1 (by decide) gb0
  have inc0 : Usize.wrapping_add 0#usize 4#usize = 4#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,UScalar.size_def]
    apply Nat.mod_eq_of_lt
    have hb := (8#usize).hBounds
    change 8 < 2^UScalarTy.Usize.numBits at hb
    change 4 < 2^UScalarTy.Usize.numBits
    omega
  have min0 : core.cmp.min core.cmp.OrdUsize 4#usize 7#usize = Result.ok 4#usize := by rfl
  have body0 : aspis_core.field.qm31_m31_dot_loop1.body (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice
    (dot7Iter 0#usize) (Array.make 4#usize [0#u64,0#u64,0#u64,0#u64]) =
    Result.ok (ControlFlow.cont (dot7Iter 4#usize,
      Array.make 4#usize [g0_0,g0_1,g0_2,g0_3])) := by
    have hlen : Slice.len (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice = 7#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    simp [aspis_core.field.qm31_m31_dot_loop1.body,dot7_iter_next0,bind_lift,core.cmp.impls.OrdUsize.min,mod4,mod8,
      inc0,min0,hlen,block0,gh0]
  have inc4 : Usize.wrapping_add 4#usize 4#usize = 8#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,UScalar.size_def]
    apply Nat.mod_eq_of_lt
    have hb := (8#usize).hBounds
    change 8 < 2^UScalarTy.Usize.numBits at hb
    change 8 < 2^UScalarTy.Usize.numBits
    omega
  have min4 : core.cmp.min core.cmp.OrdUsize 8#usize 7#usize = Result.ok 7#usize := by rfl
  have body4 : aspis_core.field.qm31_m31_dot_loop1.body (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice
    (dot7Iter 4#usize) (Array.make 4#usize [g0_0,g0_1,g0_2,g0_3]) =
    Result.ok (ControlFlow.cont (dot7Iter 7#usize,
      Array.make 4#usize [g1_0,g1_1,g1_2,g1_3])) := by
    have hlen : Slice.len (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice = 7#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    simp [aspis_core.field.qm31_m31_dot_loop1.body,dot7_iter_next4,bind_lift,core.cmp.impls.OrdUsize.min,mod4,mod8,
      inc4,min4,hlen,block4,gh1]
  have longDone7 : aspis_core.field.qm31_m31_dot_loop1 (dot7Iter 7#usize) (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice
    (Array.make 4#usize [g1_0,g1_1,g1_2,g1_3]) = Result.ok (Array.make 4#usize [g1_0,g1_1,g1_2,g1_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1
    rw [loop]
    simp [aspis_core.field.qm31_m31_dot_loop1.body,dot7_iter_next7]
  have longDone4 : aspis_core.field.qm31_m31_dot_loop1 (dot7Iter 4#usize) (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice
    (Array.make 4#usize [g0_0,g0_1,g0_2,g0_3]) = Result.ok (Array.make 4#usize [g1_0,g1_1,g1_2,g1_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1 at longDone7 ⊢
    rw [loop]
    simpa only [body4,bind_ok,bind_tc_ok] using longDone7
  have longDone0 : aspis_core.field.qm31_m31_dot_loop1 (dot7Iter 0#usize) (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice
    (Array.make 4#usize [0#u64,0#u64,0#u64,0#u64]) = Result.ok (Array.make 4#usize [g1_0,g1_1,g1_2,g1_3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1 at longDone4 ⊢
    rw [loop]
    simpa only [body0,bind_ok,bind_tc_ok] using longDone4
  obtain ⟨z,hz,cz,ez⟩ := qm31_dot_finish g1_0 g1_1 g1_2 g1_3
  refine ⟨z,?_,cz,?_⟩
  · have hwlen : Slice.len (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice = 7#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    have hvlen : Slice.len (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice = 7#usize := by
      apply UScalar.val_eq_imp
      simp [Array.to_slice,Slice.len]
    have hsmall : ¬ (7#usize ≤ 4#usize) := by decide
    have hiter : core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      {start := 0#usize, «end» := 7#usize} 4#usize = Result.ok (dot7Iter 0#usize) := by
      simp [core.iter.traits.iterator.Iterator.step_by.trait_default,
        core.iter.traits.iterator.Iterator.step_by.default,dot7Iter]
    have hd0 : aspis_core.field.qm31_m31_dot_loop1 (dot7Iter 0#usize) (Array.make 7#usize [w0,w1,w2,w3,w4,w5,w6]).to_slice (Array.make 7#usize [v0,v1,v2,v3,v4,v5,v6]).to_slice
      (Array.repeat 4#usize 0#u64) = Result.ok (Array.make 4#usize [g1_0,g1_1,g1_2,g1_3]) := by
      simpa [Array.repeat,Array.make] using longDone0
    simp only [aspis_core.field.qm31_m31_dot,hwlen,hvlen,massert,hsmall,decide_true,ite_false,ite_true,
      hiter,bind_ok,hd0]
    simpa [Array.index_usize] using hz
  · rw [ge1,ge0,e6,e5,e4,e3,e2,e1,e0] at ez
    simpa [rawQ,add_assoc] using ez

#print axioms qm31_m31_dot7_refines
end AspisRefine
