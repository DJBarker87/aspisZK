import CompilerRowFrameAddLoop24
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Every recorded dependent row of a column is the row of a mask-eligible cell of that column. -/
def Dep24 (deps : Array (Option Usize) 16#usize) : Prop :=
  ∀ (col : Nat) (d : Usize), deps[col]! = some d → Elig24 col d.val

theorem update_bound24 {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α) (b : Array α n)
    (h : Array.update a i x = ok b) : i.val < a.val.length := by
  unfold Array.update at h
  split at h
  · simp at h
  · rename_i y he
    have hi : a.val[i.val]? = some y := by simpa only [Array.getElem?_Usize_eq] using he
    exact (List.getElem?_eq_some_iff.mp hi).1

theorem dep_step24 (deps deps' : Array (Option Usize) 16#usize)
    (cell : aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (hcell : Elig24 cell.column.val cell.row.val) (hd : Dep24 deps)
    (h : aspis_prover.state_only_hiding.inactive_dependent_rows_step deps cell active = ok deps') :
    Dep24 deps' := by
  unfold aspis_prover.state_only_hiding.inactive_dependent_rows_step at h
  simp only [lift, bind_ok] at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  cases b
  · simp only [Bool.false_eq_true, ite_false] at h
    have hset := I2.update_return_eq_set _ _ _ _ h
    have hbound := update_bound24 _ _ _ _ h
    have hcol := core.convert.num.FromUsizeU8.from_val_eq cell.column
    have hrow := core.convert.num.FromUsizeU16.from_val_eq cell.row
    obtain ⟨ru, cu, hru, hcu, hfree⟩ := hcell
    intro col d hcd
    by_cases hc : (core.convert.num.FromUsizeU8.from cell.column).val = col
    · rw [hset, Array.getElem!_Nat_set_eq _ _ _ _ ⟨hc, by rw [← hc]; exact hbound⟩] at hcd
      have hdd : core.convert.num.FromUsizeU16.from cell.row = d := Option.some.inj hcd
      refine ⟨ru, cu, ?_, ?_, hfree⟩
      · rw [hru, ← hrow, hdd]
      · rw [hcu, ← hcol, hc]
    · rw [hset, Array.getElem!_Nat_set_ne _ _ _ _ hc] at hcd
      exact hd col d hcd
  · simp only [ite_true] at h
    cases Result.ok_injective h
    exact hd

open aspis_prover.state_only_hiding in
theorem dep_body24 (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (hcells : ∀ c ∈ cells.val, Elig24 c.column.val c.row.val)
    (deps : Array (Option Usize) 16#usize) (index : Usize) (hd : Dep24 deps) :
    I1.Returns (fun r => match r with
      | .cont p => Dep24 p.1
      | .done t => Dep24 t) (inactive_dependent_rows_loop.body cells active deps index) := by
  intro r hr
  unfold inactive_dependent_rows_loop.body at hr
  by_cases hlt : index < Slice.len cells
  · simp only [hlt, ↓reduceIte] at hr
    obtain ⟨tc, htc, hr⟩ := I1.bind_returns _ _ _ hr
    obtain ⟨d1, hd1, hr⟩ := I1.bind_returns _ _ _ hr
    have hel := I1.slice_index_preserves (fun c => Elig24 c.column.val c.row.val) cells index tc hcells htc
    have hs1 := dep_step24 deps d1 tc active hel hd hd1
    simp only [lift, bind_ok] at hr
    cases Result.ok_injective hr
    exact hs1
  · simp only [hlt, ↓reduceIte] at hr
    cases Result.ok_injective hr
    exact hd

open aspis_prover.state_only_hiding in
theorem dep_rows24 (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (hcells : ∀ c ∈ cells.val, Elig24 c.column.val c.row.val)
    (out : Array (Option Usize) 16#usize)
    (h : inactive_dependent_rows cells active = ok out) : Dep24 out := by
  unfold inactive_dependent_rows at h
  simp only [bind_ok] at h
  unfold inactive_dependent_rows_loop at h
  refine I1.loop_return_invariant (fun s => inactive_dependent_rows_loop.body cells active s.1 s.2)
    (fun s => Dep24 s.1) (fun t => Dep24 t)
    (by
      rintro ⟨t, i⟩ hs r hr
      have key := dep_body24 cells active hcells t i hs r hr
      cases r <;> exact key)
    (Array.repeat 16#usize none, 0#usize) ?_ out h
  intro col d hcd
  have hn : (Array.repeat 16#usize (none : Option Usize))[col]! = none := by
    rw [Array.getElem!_Nat_eq, Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  rw [hn] at hcd
  simp at hcd

#print axioms dep_rows24
end I2
