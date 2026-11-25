import CellTransportStatement
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

private theorem vector_indexed {α C : Type} (n : Nat)
    (fm : Fin n → StateT C Result α) (P : Nat → α → Prop) (Inv : C → Prop)
    (step : ∀ i c x c', Inv c → (fm i).run c = ok (x,c') → P i.val x ∧ Inv c')
    c (v : Vector α n) c' (hc : Inv c)
    (h : (Vector.ofFnM fm).run c = ok (v,c')) :
    (∀ j (hj : j < n), P j v[j]) ∧ Inv c' := by
  induction n generalizing c c' with
  | zero =>
    simp only [Vector.ofFnM_zero, StateT.run_pure, pure_tc_eq] at h
    cases Result.ok_injective h
    exact ⟨by intro j hj; omega, hc⟩
  | succ n ih =>
    simp only [Vector.ofFnM_succ, StateT.run_bind, bind_tc_eq] at h
    obtain ⟨⟨vs,c1⟩, hv, h⟩ := I1.bind_returns _ _ _ h
    have hv' := ih (fun i => fm i.castSucc)
      (fun i c x c' hc he => step i.castSucc c x c' hc he) c vs c1 hc hv
    obtain ⟨⟨x,c2⟩, hx, h⟩ := I1.bind_returns _ _ _ h
    have hx' := step (Fin.last n) c1 x c2 hv'.2 hx
    simp only [StateT.run_pure, pure_tc_eq] at h
    cases Result.ok_injective h
    refine ⟨?_, hx'.2⟩
    intro j hj
    rw [Vector.getElem_push]
    split
    · exact hv'.1 j _
    · have ej : j = n := by omega
      subst j
      exact hx'.1

/-- Indexed successful-return specification, without a total callback contract. -/
theorem from_fn_indexed {α C : Type} [Inhabited α] (n : Usize)
    (inst : core.ops.function.FnMut C Usize α) (P : Nat → α → Prop) (Inv : C → Prop)
    c out (hc : Inv c)
    (step : ∀ c i x c', Inv c → i.val < n.val →
      inst.call_mut c i = ok (x,c') → P i.val x ∧ Inv c')
    (h : core.array.from_fn n inst c = ok out) :
    ∀ j, j < n.val → P j out[j]! := by
  unfold core.array.from_fn at h
  obtain ⟨⟨v,c'⟩, hv, h⟩ := I1.bind_returns _ _ _ h
  have hh := vector_indexed n.val
    (fun i g => inst.call_mut g (UScalar.ofNatCore i.val (by scalar_tac))) P Inv
    (fun i c x c' hc he => step c _ x c' hc (by simpa using i.isLt) he) c v c' hc hv
  cases Result.ok_injective h
  intro j hj
  simpa [Array.from_val, Array.getElem!_Nat_eq, getElem!_pos, hj] using hh.1 j hj

theorem vec_push_eq {α : Type} v out (x : α)
    (h : alloc.vec.Vec.push v x = ok out) : out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp only [alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at h

theorem slice_index_read (s : Slice U32) i x
    (h : Slice.index_usize s i = ok x) : x = s.val[i.val]! := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    cases Result.ok_injective h
    exact (List.getElem!_of_getElem? hy).symm

/-- The native column loop copies the entire input slice in order. -/
theorem column_loop_read (s : Slice U32) v out r
    (hlen : s.val.length ≤ 1024) (hr : r.val ≤ s.val.length)
    (hv : v.val = s.val.take r.val)
    (h : columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop s v r = ok out) :
    out.val = s.val := by
  apply I1.loop_return_invariant
    (fun p => columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop.body s p.1 p.2)
    (fun p => p.2.val ≤ s.val.length ∧ p.1.val = s.val.take p.2.val)
    (fun out => out.val = s.val) ?_ (v,r) ⟨hr,hv⟩ out h
  rintro ⟨v,r⟩ ⟨hr,hv⟩ res hh
  dsimp only at hr hv
  unfold columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop.body at hh
  dsimp only at hh
  split at hh
  · rename_i hl
    have hl' : r.val < s.val.length := by simpa [UScalar.lt_equiv] using hl
    obtain ⟨x,hx,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v',hp,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    cases Result.ok_injective hh
    have hn := I1.usize_small_succ r (by omega)
    refine ⟨by rw [hn]; omega, ?_⟩
    rw [vec_push_eq v v' x hp, hv, hn, List.take_succ_eq_append_getElem hl']
    rw [slice_index_read s r x hx, getElem!_pos s.val r.val hl']
  · rename_i hl
    have hl' : ¬r.val < s.val.length := by simpa [UScalar.lt_equiv] using hl
    cases Result.ok_injective hh
    have he : r.val = s.val.length := by omega
    simpa [he] using hv

#print axioms from_fn_indexed
#print axioms column_loop_read
end I2
