import CompilerRowFrameDeps24
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem slice_update24 {α : Type} (v b : Slice α) (i : Usize) (x : α)
    (h : Slice.update v i x = ok b) : b.val = v.val.set i.val x := by
  have hbd : i.val < v.length := by
    unfold Slice.update at h
    split at h
    · simp at h
    · rename_i y he
      exact (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨out, hout, hv⟩ := I2.spec_return7 _ _ (Slice.update_spec v i x hbd)
  have e : out = b := Result.ok_injective (hout.symm.trans h)
  subst e
  rw [hv, Slice.set_val_eq]

/-- A table write changes only the dependent row. -/
def Tab24 (t t' : Slice aspis_core.field.M31) (d : Nat) : Prop :=
  t'.val.length = t.val.length ∧ ∀ k : Nat, k ≠ d → t'.val[k]! = t.val[k]!

theorem balance_tab24 (table table' : Slice aspis_core.field.M31) (dep : Usize) (active : Array Bool 1024#usize)
    (r : core.result.Result Unit aspis_prover.state_only_hiding.StateOnlyMaskBuildError)
    (h : aspis_prover.state_only_hiding.balance_m31_copy_inactive table dep active = ok (r, table')) :
    Tab24 table table' dep.val := by
  unfold aspis_prover.state_only_hiding.balance_m31_copy_inactive at h
  obtain ⟨i1, hi1, h⟩ := I1.bind_returns _ _ _ h
  by_cases hne : Slice.len table != i1
  · simp only [hne, ite_true] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2]
    exact ⟨rfl, fun _ _ => rfl⟩
  · simp only [hne, ite_false] at h
    obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨sum, hsum, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨m, hm, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨t1, ht1, h⟩ := I1.bind_returns _ _ _ h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      rw [← e.2]
      have hu := slice_update24 _ _ _ _ ht1
      unfold Tab24
      rw [hu]
      refine ⟨by simp, ?_⟩
      intro k hk
      exact list_set_get_ne24 _ _ _ _ (Ne.symm hk)
    · simp only [ite_true] at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      rw [← e.2]
      exact ⟨rfl, fun _ _ => rfl⟩

/-- Replacing one column by a vector that differs only at a mask-eligible dependent row keeps the frame. -/
theorem set_col_same24 (trace : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (col : Usize)
    (hb : col.val < trace.c1.val.length) (w : alloc.vec.Vec aspis_core.field.M31) (d : Nat)
    (hel : Elig24 col.val d)
    (hlen : w.val.length = (trace.c1[col.val]!).val.length)
    (hag : ∀ k : Nat, k ≠ d → w.val[k]! = (trace.c1[col.val]!).val[k]!) :
    Same24 trace { c1 := trace.c1.set col w } := by
  obtain ⟨ru, cu, hru, hcu, hfree⟩ := hel
  refine ⟨?_, ?_⟩
  · intro i
    by_cases hi : col.val = i
    · dsimp only
      rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨hi, by rw [← hi]; exact hb⟩, hlen, hi]
    · dsimp only
      rw [Array.getElem!_Nat_set_ne _ _ _ _ hi]
  · intro i r hn
    by_cases hi : col.val = i
    · dsimp only
      rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨hi, by rw [← hi]; exact hb⟩]
      have hr : r ≠ d := by
        intro hr
        apply hn
        exact ⟨ru, cu, by rw [hru, hr], by rw [hcu, hi], hfree⟩
      rw [hag r hr, hi]
    · dsimp only
      rw [Array.getElem!_Nat_set_ne _ _ _ _ hi]

open aspis_prover.state_only_hiding in
theorem balance_body24 (deps : Array (Option Usize) 16#usize) (active : Array Bool 1024#usize)
    (hd : Dep24 deps)
    (t0 trace : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (column : Usize)
    (hsame : Same24 t0 trace) :
    I1.Returns (fun r => match r with
      | .cont p => Same24 t0 p.1
      | .done p => Same24 t0 p.2) (balance_trace_columns_loop.body deps active trace column) := by
  intro r hr
  unfold balance_trace_columns_loop.body at hr
  by_cases hlt : column < aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS
  · simp only [hlt, ↓reduceIte] at hr
    obtain ⟨⟨v, back⟩, hb, hr⟩ := I1.bind_returns _ _ _ hr
    obtain ⟨⟨s, dback⟩, hdm, hr⟩ := I1.bind_returns _ _ _ hr
    obtain ⟨o, ho, hr⟩ := I1.bind_returns _ _ _ hr
    obtain ⟨i, hi, hr⟩ := I1.bind_returns _ _ _ hr
    obtain ⟨⟨r1, s1⟩, hbal, hr⟩ := I1.bind_returns _ _ _ hr
    obtain ⟨cf, hcf, hr⟩ := I1.bind_returns _ _ _ hr
    obtain ⟨hv, hback, hbound⟩ := array_index_mut24 _ _ _ _ hb
    have hdm' : (alloc.vec.Vec.deref_mut v) = (s, dback) := by simpa [lift] using hdm
    simp only [alloc.vec.Vec.deref_mut, Prod.mk.injEq] at hdm'
    obtain ⟨hs, hdback⟩ := hdm'
    have ho' := I2.index_read _ _ _ ho
    have hi' : o = some i := by
      unfold core.option.Option.unwrap at hi
      cases o with
      | none => simp [Result.ofOption] at hi
      | some y => simp [Result.ofOption] at hi; rw [hi]
    have hel : Elig24 column.val i.val := hd column.val i (by rw [← ho']; exact hi')
    have htab := balance_tab24 _ _ _ _ _ hbal
    have key : Same24 trace { c1 := trace.c1.set column (dback s1) } := by
      apply set_col_same24 trace column hbound _ i.val hel
      · rw [← hdback]; simp only []
        show s1.val.length = _
        rw [htab.1, ← hs, hv]; rfl
      · intro k hk
        rw [← hdback]
        show s1.val[k]! = _
        rw [htab.2 k hk, ← hs, hv]; rfl
    have fin := same24_trans hsame key
    cases cf with
    | Continue u =>
      simp only [lift, bind_ok] at hr
      cases Result.ok_injective hr
      show Same24 t0 { c1 := back (dback s1) }
      rw [hback]
      exact fin
    | Break res =>
      obtain ⟨r2, hr2, hr⟩ := I1.bind_returns _ _ _ hr
      cases Result.ok_injective hr
      show Same24 t0 { c1 := back (dback s1) }
      rw [hback]
      exact fin
  · simp only [hlt, ↓reduceIte] at hr
    cases Result.ok_injective hr
    exact hsame

#print axioms balance_body24
end I2
