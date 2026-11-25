import CompilerRowDigestCells27
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- The two arrays of `records` that the digest walk reads: `frontier` is the snapshot's frontier and `empty` is the
`pair_empty_roots` table, both through the identity `raw`. -/
theorem records_walk28 input out rec chg snapshot asset w p
    (h : records input out rec chg snapshot asset = ok (w, p)) :
    p.next_pair_index = snapshot.next_pair_index ∧
    (∀ j, j < 20 → p.frontier[j]! = snapshot.frontier[j]!) ∧
    ∃ empty, pair_trace.pair_empty_roots = ok empty ∧ ∀ j, j < 20 → p.empty[j]! = empty[j]! := by
  unfold records at h
  obtain ⟨other, hother, h⟩ := I1.bind_returns _ _ _ h
  simp only [bind_ok] at h
  obtain ⟨⟨bits1, sibs1⟩, hloop, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨empty, hempty, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1, ha1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a2, ha2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a3, ha3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a4, ha4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o, ho, h⟩ := I1.bind_returns _ _ _ h
  try simp only [lift, bind_ok] at h
  obtain ⟨o1, ho1, h⟩ := I1.bind_returns _ _ _ h
  try simp only [lift, bind_ok] at h
  obtain ⟨a7, ha7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a8, ha8, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a9, ha9, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a10, ha10, h⟩ := I1.bind_returns _ _ _ h
  have fin := Result.ok_injective h
  have hp : p = _ := (congrArg Prod.snd fin).symm
  subst hp
  refine ⟨rfl, ?_, empty, hempty, ?_⟩
  · intro j hj
    show a9[j]! = _
    apply from_fn_indexed 20#usize
      records.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328
      (fun j d => d = snapshot.frontier[j]!) (fun c => c = snapshot) snapshot a9 rfl ?_ ha9 j hj
    intro c i x c' hc hi hh
    subst c
    simp only [records.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
      records.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut] at hh
    obtain ⟨a, ha, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b, hb, hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    refine ⟨?_, rfl⟩
    rw [raw_identity12 _ _ hb, index_read _ _ _ ha]
  · intro j hj
    show a10[j]! = _
    apply from_fn_indexed 20#usize
      records.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328
      (fun j d => d = empty[j]!) (fun c => c = empty) empty a10 rfl ?_ ha10 j hj
    intro c i x c' hc hi hh
    subst c
    simp only [records.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
      records.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut] at hh
    obtain ⟨a, ha, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b, hb, hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    refine ⟨?_, rfl⟩
    rw [raw_identity12 _ _ hb, index_read _ _ _ ha]

#print axioms records_walk28
end I2
