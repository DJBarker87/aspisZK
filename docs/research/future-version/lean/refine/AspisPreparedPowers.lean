import AspisRelationFieldRefine

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisWideTower

def arrayAt {α : Type} {N : Usize} (a : Array α N) (j : Fin N.val) : α :=
  a.val[j.val]'(by simpa only [Array.property] using j.isLt)

theorem array_index_at {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = .ok (arrayAt a ⟨i.val,hi⟩) := by
  simp [Array.index_usize,arrayAt,List.getElem?_eq_getElem,hi]

theorem array_mut_at {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Array.index_mut_usize a i = .ok (arrayAt a ⟨i.val,hi⟩,Aeneas.Std.Array.set a i) := by
  change Aeneas.Std.bind (Array.index_usize a i) (fun x => .ok (x,Aeneas.Std.Array.set a i)) = _
  rw [array_index_at a i hi,bind_ok]

theorem arrayAt_set {α : Type} {N : Usize} (a : Array α N) (i : Usize) (x : α) (j : Fin N.val) :
    arrayAt (Aeneas.Std.Array.set a i x) j = if j.val = i.val then x else arrayAt a j := by
  simp [arrayAt,Aeneas.Std.Array.set,List.getElem_set,eq_comm]

/-- No-wrap bound for every counter used by powers(7) and powers(29). -/
theorem small_increment (i : Usize) (hi : i.val < 29) :
    (Usize.wrapping_add i 1#usize).val = i.val+1 := by
  have hs : 1024 < UScalar.size .Usize := by
    simp only [UScalar.size_def,UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp_all
  rw [Usize.wrapping_add_val_eq]
  simp only [show (1#usize).val = 1 from by scalar_tac]
  exact Nat.mod_eq_of_lt (by omega)

/-- Source array loop invariant: canonical powers in the initialized prefix. -/
theorem powers_loop_refines (N : Usize) (hN : N.val ≤ 29)
    (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x)
    (n : Nat) (i : Usize) (hi : i.val+n = N.val)
    (out : Array aspis_core.field.wide_exact.WideExact N)
    (p : aspis_core.field.wide_exact.WideExact) (hp : CanonE p)
    (ep : absE p = absE x ^ i.val)
    (hprefix : ∀ j : Fin N.val, j.val < i.val →
      CanonE (arrayAt out j) ∧ absE (arrayAt out j) = absE x ^ j.val) :
    ∃ z, weights.powers_loop x out p i = .ok z ∧
      ∀ j : Fin N.val, CanonE (arrayAt z j) ∧ absE (arrayAt z j) = absE x ^ j.val := by
  induction n generalizing i out p with
  | zero =>
    have hge : ¬ i < N := by scalar_tac
    refine ⟨out,?_,fun j => hprefix j (by omega)⟩
    unfold weights.powers_loop
    rw [loop]
    simp [weights.powers_loop.body,hge]
  | succ n ih =>
    have hil : i.val < N.val := by omega
    have hilt : i < N := by scalar_tac
    have hin := small_increment i (by omega)
    let out1 := Aeneas.Std.Array.set out i p
    have hprefix1 : ∀ j : Fin N.val, j.val < (Usize.wrapping_add i 1#usize).val →
        CanonE (arrayAt out1 j) ∧ absE (arrayAt out1 j) = absE x ^ j.val := by
      intro j hj
      dsimp [out1]
      rw [arrayAt_set]
      split
      · rename_i h; simpa [h] using And.intro hp ep
      · apply hprefix; rw [hin] at hj; omega
    by_cases hlast : Usize.wrapping_add i 1#usize = N
    · refine ⟨out1,?_,fun j => hprefix1 j (by rw [hlast]; exact j.isLt)⟩
      unfold weights.powers_loop
      rw [loop]
      simp only [weights.powers_loop.body,hilt,ite_true,array_mut_at out i hil,
        Bind.bind,bind_ok,lift,uncurry,hlast]
      rfl
    · obtain ⟨p1,hp1,cp1,ep1⟩ := wide_mul_refines p x hp hx
      obtain ⟨z,hz,ez⟩ := ih (Usize.wrapping_add i 1#usize) (by omega) out1 p1 cp1
        (by rw [ep1,ep,hin,pow_succ]) hprefix1
      refine ⟨z,?_,ez⟩
      unfold weights.powers_loop at hz ⊢
      rw [loop]
      simp only [weights.powers_loop.body,hilt,ite_true,array_mut_at out i hil,
        Bind.bind,bind_ok,lift,uncurry,hlast,ite_false,hp1]
      simpa only [weights.powers_loop.body,lift,Bind.bind,bind_ok,uncurry] using hz

/-- Both concrete calls are covered, with no counter or canonicality obligations left
inside the caller. Gamma/kappa canonicality is supplied by the sampler lane. -/
theorem powers_refines (N : Usize) (hN : N.val ≤ 29)
    (x : aspis_core.field.wide_exact.WideExact) (SamplerFact_x : CanonE x) :
    ∃ z, weights.powers N x = .ok z ∧
      ∀ j : Fin N.val, CanonE (arrayAt z j) ∧ absE (arrayAt z j) = absE x ^ j.val := by
  apply powers_loop_refines N hN x SamplerFact_x N.val 0#usize (by scalar_tac)
    (Array.repeat N aspis_core.field.wide_exact.WideExact.ZERO)
    aspis_core.field.wide_exact.WideExact.ONE e_one_canon
    (by simp [absE_one])
  intro j hj
  have : ¬ j.val < (0#usize).val := by scalar_tac
  contradiction

#print axioms array_index_at
#print axioms array_mut_at
#print axioms arrayAt_set
#print axioms small_increment
#print axioms powers_loop_refines
#print axioms powers_refines
end AspisRefine.Relation
