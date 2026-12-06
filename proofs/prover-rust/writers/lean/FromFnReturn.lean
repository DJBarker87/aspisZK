import RecordArrays
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

private theorem vector_ofFnM_return {α C : Type} (n : Nat)
    (fm : Fin n → StateT C Result α) (P : α → Prop) (Inv : C → Prop)
    (step : ∀ i c x c', Inv c → (fm i).run c = ok (x, c') → P x ∧ Inv c')
    (c : C) (v : Vector α n) (c' : C) (hc : Inv c)
    (h : (Vector.ofFnM fm).run c = ok (v, c')) :
    (∀ x ∈ v.toList, P x) ∧ Inv c' := by
  induction n generalizing c c' with
  | zero =>
    simp only [Vector.ofFnM_zero, StateT.run_pure, pure_tc_eq] at h
    have he := Result.ok_injective h
    cases he
    exact ⟨by simp, hc⟩
  | succ n ih =>
    simp only [Vector.ofFnM_succ, StateT.run_bind, bind_tc_eq] at h
    obtain ⟨⟨vs, c1⟩, hv, h⟩ := bind_returns _ _ _ h
    have hv' := ih (fun i => fm i.castSucc)
      (fun i c x c' hc he => step i.castSucc c x c' hc he) c vs c1 hc hv
    obtain ⟨⟨x, c2⟩, hx, h⟩ := bind_returns _ _ _ h
    have hx' := step (Fin.last n) c1 x c2 hv'.2 hx
    simp only [StateT.run_pure, pure_tc_eq] at h
    have he := Result.ok_injective h
    cases he
    refine ⟨?_, hx'.2⟩
    intro y hy
    simp only [Vector.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | hy
    · exact hv'.1 y hy
    · rw [hy]
      exact hx'.1

theorem std_from_fn_preserves : StdFromFnPreserves := by
  intro α C n inst P Inv c out hc step h
  unfold core.array.from_fn at h
  obtain ⟨⟨v, c'⟩, hv, h⟩ := bind_returns _ _ _ h
  have hvec := vector_ofFnM_return n.val
    (fun i g => inst.call_mut g (UScalar.ofNatCore i.val (by scalar_tac))) P Inv
    (fun i c x c' hc he => step c _ x c' hc he) c v c' hc hv
  have he := Result.ok_injective h
  rw [← he]
  simpa only [Array.from_val] using hvec.1

#print axioms std_from_fn_preserves
end I1
