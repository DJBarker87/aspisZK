import AspisM31DotRangeRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def dotOuterAdd (s : U64) (m : aspis_core.field.M31) : U64 :=
  U64.wrapping_add s (UScalar.cast .U64 m)

/-- S1 :2458 on the two-block deployed shape. The raw product reduction
is total; only the accumulated block count controls this addition. -/
theorem dot_outer_add_value (s : U64) (m : aspis_core.field.M31) (k : Nat)
    (hk : k < 2) (hs : s.val ≤ k*2147483646) (hm : CanonM31 m) :
    (dotOuterAdd s m).val = s.val + m.val ∧
    (dotOuterAdd s m).val ≤ (k+1)*2147483646 ∧
    ((dotOuterAdd s m).val : M31Exact) = (s.val : M31Exact) + absM31 m := by
  have hmv : m.val ≤ 2147483646 := by unfold CanonM31 P at hm; omega
  have hv : (dotOuterAdd s m).val = s.val + m.val := by
    unfold dotOuterAdd
    rw [u64_add_no_wrap,U32.cast_U64_val_eq]
    rw [U32.cast_U64_val_eq]
    have hbound : k*2147483646 ≤ 2147483646 := by omega
    omega
  refine ⟨hv, ?_, ?_⟩
  · rw [hv,Nat.add_mul]; omega
  · rw [hv,Nat.cast_add]; rfl

/-- The four-output-limb reduction loop, with exact accumulation and bound. -/
theorem qm31_dot_reduce_group (a b c d s0 s1 s2 s3 : U64) (k : Nat)
    (hk : k < 2) (hs : ∀ s ∈ [s0,s1,s2,s3], s.val ≤ k*2147483646) :
    ∃ t0 t1 t2 t3 : U64,
      aspis_core.field.qm31_m31_dot_loop1_loop1 {start := 0#usize, «end» := 4#usize}
        (Array.make 4#usize [s0,s1,s2,s3]) (Array.make 4#usize [a,b,c,d]) =
        Result.ok (Array.make 4#usize [t0,t1,t2,t3]) ∧
      (∀ t ∈ [t0,t1,t2,t3], t.val ≤ (k+1)*2147483646) ∧
      rawQ t0 t1 t2 t3 = rawQ s0 s1 s2 s3 + rawQ a b c d := by
  obtain ⟨m0,hm0,cm0,em0⟩ := m31_reduce_u64_refines a
  let t0 := dotOuterAdd s0 m0
  obtain ⟨v0,b0,e0⟩ := dot_outer_add_value s0 m0 k hk (hs s0 (by simp)) cm0
  have body0 : aspis_core.field.qm31_m31_dot_loop1_loop1.body
    (Array.make 4#usize [a,b,c,d]) {start := 0#usize, «end» := 4#usize}
    (Array.make 4#usize [s0,s1,s2,s3]) = Result.ok (ControlFlow.cont ({start := 1#usize, «end» := 4#usize}, Array.make 4#usize [t0,s1,s2,s3])) := by
    simp [aspis_core.field.qm31_m31_dot_loop1_loop1.body,range_4_next0,
      Array.index_usize,Array.update,bind_lift,hm0,t0,dotOuterAdd]
    rfl
  obtain ⟨m1,hm1,cm1,em1⟩ := m31_reduce_u64_refines b
  let t1 := dotOuterAdd s1 m1
  obtain ⟨v1,b1,e1⟩ := dot_outer_add_value s1 m1 k hk (hs s1 (by simp)) cm1
  have body1 : aspis_core.field.qm31_m31_dot_loop1_loop1.body
    (Array.make 4#usize [a,b,c,d]) {start := 1#usize, «end» := 4#usize}
    (Array.make 4#usize [t0,s1,s2,s3]) = Result.ok (ControlFlow.cont ({start := 2#usize, «end» := 4#usize}, Array.make 4#usize [t0,t1,s2,s3])) := by
    simp [aspis_core.field.qm31_m31_dot_loop1_loop1.body,range_4_next1,
      Array.index_usize,Array.update,bind_lift,hm1,t1,dotOuterAdd]
    rfl
  obtain ⟨m2,hm2,cm2,em2⟩ := m31_reduce_u64_refines c
  let t2 := dotOuterAdd s2 m2
  obtain ⟨v2,b2,e2⟩ := dot_outer_add_value s2 m2 k hk (hs s2 (by simp)) cm2
  have body2 : aspis_core.field.qm31_m31_dot_loop1_loop1.body
    (Array.make 4#usize [a,b,c,d]) {start := 2#usize, «end» := 4#usize}
    (Array.make 4#usize [t0,t1,s2,s3]) = Result.ok (ControlFlow.cont ({start := 3#usize, «end» := 4#usize}, Array.make 4#usize [t0,t1,t2,s3])) := by
    simp [aspis_core.field.qm31_m31_dot_loop1_loop1.body,range_4_next2,
      Array.index_usize,Array.update,bind_lift,hm2,t2,dotOuterAdd]
    rfl
  obtain ⟨m3,hm3,cm3,em3⟩ := m31_reduce_u64_refines d
  let t3 := dotOuterAdd s3 m3
  obtain ⟨v3,b3,e3⟩ := dot_outer_add_value s3 m3 k hk (hs s3 (by simp)) cm3
  have body3 : aspis_core.field.qm31_m31_dot_loop1_loop1.body
    (Array.make 4#usize [a,b,c,d]) {start := 3#usize, «end» := 4#usize}
    (Array.make 4#usize [t0,t1,t2,s3]) = Result.ok (ControlFlow.cont ({start := 4#usize, «end» := 4#usize}, Array.make 4#usize [t0,t1,t2,t3])) := by
    simp [aspis_core.field.qm31_m31_dot_loop1_loop1.body,range_4_next3,
      Array.index_usize,Array.update,bind_lift,hm3,t3,dotOuterAdd]
    rfl
  have done4 : aspis_core.field.qm31_m31_dot_loop1_loop1
    {start := 4#usize, «end» := 4#usize} (Array.make 4#usize [t0,t1,t2,t3]) (Array.make 4#usize [a,b,c,d]) = Result.ok (Array.make 4#usize [t0,t1,t2,t3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop1
    rw [loop]
    simp [aspis_core.field.qm31_m31_dot_loop1_loop1.body,range_4_next4]
  have done3 : aspis_core.field.qm31_m31_dot_loop1_loop1
    {start := 3#usize, «end» := 4#usize} (Array.make 4#usize [t0,t1,t2,s3]) (Array.make 4#usize [a,b,c,d]) = Result.ok (Array.make 4#usize [t0,t1,t2,t3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop1 at done4 ⊢
    rw [loop]
    simpa only [body3,bind_ok,bind_tc_ok] using done4
  have done2 : aspis_core.field.qm31_m31_dot_loop1_loop1
    {start := 2#usize, «end» := 4#usize} (Array.make 4#usize [t0,t1,s2,s3]) (Array.make 4#usize [a,b,c,d]) = Result.ok (Array.make 4#usize [t0,t1,t2,t3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop1 at done3 ⊢
    rw [loop]
    simpa only [body2,bind_ok,bind_tc_ok] using done3
  have done1 : aspis_core.field.qm31_m31_dot_loop1_loop1
    {start := 1#usize, «end» := 4#usize} (Array.make 4#usize [t0,s1,s2,s3]) (Array.make 4#usize [a,b,c,d]) = Result.ok (Array.make 4#usize [t0,t1,t2,t3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop1 at done2 ⊢
    rw [loop]
    simpa only [body1,bind_ok,bind_tc_ok] using done2
  have done0 : aspis_core.field.qm31_m31_dot_loop1_loop1
    {start := 0#usize, «end» := 4#usize} (Array.make 4#usize [s0,s1,s2,s3]) (Array.make 4#usize [a,b,c,d]) = Result.ok (Array.make 4#usize [t0,t1,t2,t3]) := by
    unfold aspis_core.field.qm31_m31_dot_loop1_loop1 at done1 ⊢
    rw [loop]
    simpa only [body0,bind_ok,bind_tc_ok] using done1
  refine ⟨t0,t1,t2,t3,done0,?_,?_⟩
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  · simp only [absM31] at em0 em1 em2 em3 e0 e1 e2 e3
    ext <;> simp [rawQ,t0,t1,t2,t3,e0,e1,e2,e3,em0,em1,em2,em3]

/-- The three step_by states actually reached by the seven-term shape. -/
def dot7Iter (start : Usize) : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize) :=
  ⟨{start := start, «end» := 7#usize},4#usize⟩
theorem dot7_iter_next0 :
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) (dot7Iter 0#usize) =
      Result.ok (some 0#usize,dot7Iter 4#usize) := by
  simp [dot7Iter,core.iter.adapters.step_by.IteratorStepBy.next,
    core.iter.traits.iterator.IteratorRange,core.iter.adapters.step_by.skipN,
    range_7_next0,range_7_next1,range_7_next2,range_7_next3,
    range_7_next4,range_7_next5,range_7_next6,range_7_next7]
theorem dot7_iter_next4 :
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) (dot7Iter 4#usize) =
      Result.ok (some 4#usize,dot7Iter 7#usize) := by
  simp [dot7Iter,core.iter.adapters.step_by.IteratorStepBy.next,
    core.iter.traits.iterator.IteratorRange,core.iter.adapters.step_by.skipN,
    range_7_next0,range_7_next1,range_7_next2,range_7_next3,
    range_7_next4,range_7_next5,range_7_next6,range_7_next7]
theorem dot7_iter_next7 :
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) (dot7Iter 7#usize) =
      Result.ok (none,dot7Iter 7#usize) := by
  simp [dot7Iter,core.iter.adapters.step_by.IteratorStepBy.next,
    core.iter.traits.iterator.IteratorRange,core.iter.adapters.step_by.skipN,
    range_7_next0,range_7_next1,range_7_next2,range_7_next3,
    range_7_next4,range_7_next5,range_7_next6,range_7_next7]
#print axioms dot_outer_add_value
#print axioms qm31_dot_reduce_group
#print axioms dot7_iter_next0
#print axioms dot7_iter_next4
#print axioms dot7_iter_next7
end AspisRefine
