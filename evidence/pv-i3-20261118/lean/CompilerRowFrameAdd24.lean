import CompilerRowFrameInventory24
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The masking frame: every column keeps its length and every cell outside the mask-eligible set is
unchanged. -/
def Same24 (a b : aspis_statement.state_only_trace.StateOnlyTraceFoundation) : Prop :=
  (∀ i : Nat, (b.c1[i]!).val.length = (a.c1[i]!).val.length) ∧
  ∀ i r : Nat, ¬ Elig24 i r → (b.c1[i]!).val[r]! = (a.c1[i]!).val[r]!

theorem same24_refl (a : aspis_statement.state_only_trace.StateOnlyTraceFoundation) : Same24 a a :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

theorem same24_trans {a b c : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    (h1 : Same24 a b) (h2 : Same24 b c) : Same24 a c :=
  ⟨fun i => (h2.1 i).trans (h1.1 i), fun i r hn => (h2.2 i r hn).trans (h1.2 i r hn)⟩

theorem list_set_get_ne24 {α : Type} [Inhabited α] (l : List α) (k r : Nat) (x : α) (h : k ≠ r) :
    (l.set k x)[r]! = l[r]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]

theorem array_index_bound24 {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (h : Array.index_usize a i = ok x) : i.val < a.val.length := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y he
    have hi : a.val[i.val]? = some y := by simpa only [Array.getElem?_Usize_eq] using he
    exact (List.getElem?_eq_some_iff.mp hi).1

theorem array_index_mut24 {α : Type} {n : Usize} [Inhabited α] (a : Array α n) (i : Usize) (x : α)
    (back : α → Array α n) (h : Array.index_mut_usize a i = ok (x, back)) :
    x = a[i.val]! ∧ back = a.set i ∧ i.val < a.val.length := by
  unfold Array.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  subst e1; subst e2
  exact ⟨I2.index_read a i _ hy, rfl, array_index_bound24 a i _ hy⟩

theorem vec_index_mut24 {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize) (x : α)
    (back : α → alloc.vec.Vec α) (h : alloc.vec.Vec.index_mut_usize v i = ok (x, back)) :
    back = alloc.vec.Vec.set v i ∧ i.val < v.val.length := by
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  subst e2
  refine ⟨rfl, ?_⟩
  have hh := I2.vec_index_read v i y (by simpa using hy)
  exact hh.1

theorem add_cell_mask_same24 (trace : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (cell : aspis_statement.trace_v4.TraceCell) (mask : aspis_core.field.M31)
    (t' : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (hcell : Elig24 cell.column.val cell.row.val)
    (h : aspis_prover.state_only_hiding.add_cell_mask trace cell mask = ok t') : Same24 trace t' := by
  unfold aspis_prover.state_only_hiding.add_cell_mask at h
  simp only [lift, bind_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index] at h
  obtain ⟨v, hv, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m, hm, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m1, hm1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨v1, back⟩, hb, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨x, back1⟩, hb1, h⟩ := I1.bind_returns _ _ _ h
  have hcol := core.convert.num.FromUsizeU8.from_val_eq cell.column
  have hrow := core.convert.num.FromUsizeU16.from_val_eq cell.row
  obtain ⟨_, hback, hbound⟩ := array_index_mut24 _ _ _ _ hb
  obtain ⟨hback1, hbound1⟩ := vec_index_mut24 _ _ _ _ hb1
  have hv' := I2.index_read _ _ _ hv
  have hv1 := (array_index_mut24 _ _ _ _ hb).1
  cases Result.ok_injective h
  subst hback
  subst hback1
  obtain ⟨ru, cu, hru, hcu, hfree⟩ := hcell
  refine ⟨?_, ?_⟩
  · intro i
    by_cases hi : (core.convert.num.FromUsizeU8.from cell.column).val = i
    · dsimp only
      rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨hi, by rw [← hi]; exact hbound⟩]
      rw [alloc.vec.Vec.set_val_eq, List.length_set, hv1, ← hi]
    · dsimp only
      rw [Array.getElem!_Nat_set_ne _ _ _ _ hi]
  · intro i r hn
    by_cases hi : (core.convert.num.FromUsizeU8.from cell.column).val = i
    · dsimp only
      rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨hi, by rw [← hi]; exact hbound⟩]
      rw [alloc.vec.Vec.set_val_eq]
      have hr : (core.convert.num.FromUsizeU16.from cell.row).val ≠ r := by
        intro hr
        apply hn
        exact ⟨ru, cu, by rw [hru, ← hrow]; exact hr, by rw [hcu, ← hcol]; exact hi, hfree⟩
      rw [list_set_get_ne24 _ _ _ _ hr, hv1, ← hi]
    · dsimp only
      rw [Array.getElem!_Nat_set_ne _ _ _ _ hi]

#print axioms add_cell_mask_same24
end I2
