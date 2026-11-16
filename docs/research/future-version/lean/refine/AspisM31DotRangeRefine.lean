import AspisM31SmallDotRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Width-generic fixed-successor equation for the library range iterator. -/
theorem range_next_successor (s t e : Usize) (hg : s.val < e.val) (ht : t.val = s.val+1) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize {start := s, «end» := e} =
      Result.ok (some s,{start := t, «end» := e}) := by
  obtain ⟨u,hu,he⟩ := usize_range_next_lt s e hg
  have heq : u = t := by apply UScalar.val_eq_imp; exact hu.trans ht.symm
  simpa only [heq] using he
theorem range_4_next0 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 0#usize, «end» := 4#usize} =
      Result.ok (some 0#usize,{start := 1#usize, «end» := 4#usize}) :=
  range_next_successor _ _ _ (by decide) rfl
theorem range_4_next1 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 1#usize, «end» := 4#usize} =
      Result.ok (some 1#usize,{start := 2#usize, «end» := 4#usize}) :=
  range_next_successor _ _ _ (by decide) rfl
theorem range_4_next2 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 2#usize, «end» := 4#usize} =
      Result.ok (some 2#usize,{start := 3#usize, «end» := 4#usize}) :=
  range_next_successor _ _ _ (by decide) rfl
theorem range_4_next3 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 3#usize, «end» := 4#usize} =
      Result.ok (some 3#usize,{start := 4#usize, «end» := 4#usize}) :=
  range_next_successor _ _ _ (by decide) rfl
theorem range_4_next4 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 4#usize, «end» := 4#usize} =
      Result.ok (none,{start := 4#usize, «end» := 4#usize}) :=
  usize_range_next_ge _ _ (by omega)
theorem range_7_next0 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 0#usize, «end» := 7#usize} =
      Result.ok (some 0#usize,{start := 1#usize, «end» := 7#usize}) :=
  range_next_successor _ _ _ (by decide) rfl
theorem range_7_next1 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 1#usize, «end» := 7#usize} =
      Result.ok (some 1#usize,{start := 2#usize, «end» := 7#usize}) :=
  range_next_successor _ _ _ (by decide) rfl
theorem range_7_next2 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 2#usize, «end» := 7#usize} =
      Result.ok (some 2#usize,{start := 3#usize, «end» := 7#usize}) :=
  range_next_successor _ _ _ (by decide) rfl
theorem range_7_next3 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 3#usize, «end» := 7#usize} =
      Result.ok (some 3#usize,{start := 4#usize, «end» := 7#usize}) :=
  range_next_successor _ _ _ (by decide) rfl
theorem range_7_next4 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 4#usize, «end» := 7#usize} =
      Result.ok (some 4#usize,{start := 5#usize, «end» := 7#usize}) :=
  range_next_successor _ _ _ (by decide) rfl
theorem range_7_next5 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 5#usize, «end» := 7#usize} =
      Result.ok (some 5#usize,{start := 6#usize, «end» := 7#usize}) :=
  range_next_successor _ _ _ (by decide) rfl
theorem range_7_next6 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 6#usize, «end» := 7#usize} =
      Result.ok (some 6#usize,{start := 7#usize, «end» := 7#usize}) :=
  range_next_successor _ _ _ (by decide) rfl
theorem range_7_next7 :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start := 7#usize, «end» := 7#usize} =
      Result.ok (none,{start := 7#usize, «end» := 7#usize}) :=
  usize_range_next_ge _ _ (by omega)
theorem qm31_dot_range_raw_step (weights : Slice aspis_core.field.QM31)
    (values : Slice aspis_core.field.M31) (index : Usize)
    (iter iter1 : core.ops.range.Range Usize)
    (he : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = Result.ok (some index,iter1))
    (w : aspis_core.field.QM31) (v : aspis_core.field.M31)
    (hw : Slice.index_usize weights index = Result.ok w)
    (hv : Slice.index_usize values index = Result.ok v)
    (a b c d : U64) (k : Nat) (hk : k < 4)
    (hb : ∀ s ∈ [a,b,c,d], s.val ≤ k*4611686009837453316)
    (cw : CanonQM31 w) (cv : CanonM31 v) :
    ∃ aa bb cc dd : U64,
      aspis_core.field.qm31_m31_dot_loop1_loop0.body weights values
        iter (Array.make 4#usize [a,b,c,d]) = Result.ok
        (ControlFlow.cont (iter1,Array.make 4#usize [aa,bb,cc,dd])) ∧
      (∀ s ∈ [aa,bb,cc,dd], s.val ≤ (k+1)*4611686009837453316) ∧
      rawQ aa bb cc dd = rawQ a b c d + absQM31 w *
        (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 v))) := by
  obtain ⟨va,ba,ea⟩ := channel_add_product_value a w.c0.a v k hk (hb a (by simp)) cw.1.1 cv
  obtain ⟨vb,bb,eb⟩ := channel_add_product_value b w.c0.b v k hk (hb b (by simp)) cw.1.2 cv
  obtain ⟨vc,bc,ec⟩ := channel_add_product_value c w.c1.a v k hk (hb c (by simp)) cw.2.1 cv
  obtain ⟨vd,bd,ed⟩ := channel_add_product_value d w.c1.b v k hk (hb d (by simp)) cw.2.2 cv
  refine ⟨channelAddProduct a w.c0.a v, channelAddProduct b w.c0.b v,
    channelAddProduct c w.c1.a v, channelAddProduct d w.c1.b v, ?_, ?_, ?_⟩
  · simp [aspis_core.field.qm31_m31_dot_loop1_loop0.body,he,hw,hv,bind_lift,
      Array.index_usize,Array.update,channelAddProduct,Array.set]
    rfl
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> assumption
  · simp only [absM31] at ea eb ec ed
    ext <;> simp [rawQ,ea,eb,ec,ed,absQM31,absCM31,absM31]


#print axioms range_next_successor
#print axioms range_4_next0
#print axioms range_4_next1
#print axioms range_4_next2
#print axioms range_4_next3
#print axioms range_4_next4
#print axioms range_7_next0
#print axioms range_7_next1
#print axioms range_7_next2
#print axioms range_7_next3
#print axioms range_7_next4
#print axioms range_7_next5
#print axioms range_7_next6
#print axioms range_7_next7
#print axioms qm31_dot_range_raw_step
end AspisRefine
