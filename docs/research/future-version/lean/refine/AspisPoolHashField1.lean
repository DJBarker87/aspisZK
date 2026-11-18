import AspisM31MulRefine
import AspisDepositLoadFrontier11

/-! Pool field success, reusing the shared-crate verifier refinements by
symbolic equality of the emitted scalar definitions. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash1
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11

abbrev Canon (x : U32) : Prop := x.val < 2147483647

/-- Total correctness implies an actual successful Result equation. -/
theorem spec_result {α : Type} {m : Result α} {p : α → Prop}
    (h : m ⦃ p ⦄) : ∃ out, m = .ok out ∧ p out := by
  exact Aeneas.Data.Coinductive.DWP.induction
    (P := fun t _ => ∃ out, t = Aeneas.Data.Coinductive.ITree.ret out ∧ p out)
    (fun value _ hp => ⟨value, rfl, hp⟩)
    (fun _ _ _ hf => False.elim hf) h

@[step] theorem add_spec (x y : U32) (hx : Canon x) (hy : Canon y) :
    aspis_core.field.M31.add x y ⦃ Canon ⦄ := by
  obtain ⟨z,he,hz,_⟩ := AspisRefine.m31_add_refines x y hx hy
  have same : aspis_core.field.M31.add x y = AspisX1.aspis_core.field.M31.add x y := by
    unfold aspis_core.field.M31.add AspisX1.aspis_core.field.M31.add
    rw [show aspis_core.field.P = AspisX1.aspis_core.field.P from by
      unfold aspis_core.field.P AspisX1.aspis_core.field.P
      rfl]
  rw [same,he,spec_ok]
  exact hz

@[step] theorem reduce_spec (x : U64) :
    aspis_core.field.M31.reduce_u62 x ⦃ Canon ⦄ := by
  obtain ⟨z,he,hz,_⟩ := AspisRefine.reduce_u64_refines x
  have same : aspis_core.field.reduce_u64 x = AspisX1.aspis_core.field.reduce_u64 x := by
    unfold aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
    rw [show aspis_core.field.P = AspisX1.aspis_core.field.P from by
      unfold aspis_core.field.P AspisX1.aspis_core.field.P
      rfl]
  simp only [aspis_core.field.M31.reduce_u62, same, he, bind_ok, spec_ok]
  exact hz

@[step] theorem mul_spec (x y : U32) (hx : Canon x) (hy : Canon y) :
    aspis_core.field.M31.mul x y ⦃ Canon ⦄ := by
  obtain ⟨z,he,hz,_⟩ := AspisRefine.m31_mul_refines x y hx hy
  have same : aspis_core.field.M31.mul x y = AspisX1.aspis_core.field.M31.mul x y := by
    unfold aspis_core.field.M31.mul AspisX1.aspis_core.field.M31.mul
    have red : aspis_core.field.reduce_u64 = AspisX1.aspis_core.field.reduce_u64 := by
      funext a
      unfold aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
      rw [show aspis_core.field.P = AspisX1.aspis_core.field.P from by
        unfold aspis_core.field.P AspisX1.aspis_core.field.P
        rfl]
    rw [red]
  rw [same,he,spec_ok]
  exact hz

@[step] theorem pow5_spec (x : U32) (hx : Canon x) :
    aspis_statement.poseidon2.pow5 x ⦃ Canon ⦄ := by
  unfold aspis_statement.poseidon2.pow5
  step
  step
  step
  assumption

/-- A canonical array read preserves the word bound. -/
@[step] theorem index_spec {N : Usize} (xs : Array U32 N) (i : Usize)
    (hx : CanonicalWords11 xs) (hi : i.val < N.val) :
    Array.index_usize xs i ⦃ Canon ⦄ := by
  apply spec_mono (Array.index_usize_spec xs i (by simpa using hi))
  intro x he
  apply hx x
  rw [he]
  exact List.getElem_mem _

/-- A canonical write preserves the whole-array invariant. -/
@[step] theorem update_spec {N : Usize} (xs : Array U32 N) (i : Usize) (x : U32)
    (hx : CanonicalWords11 xs) (hi : i.val < N.val) (hc : Canon x) :
    Array.update xs i x ⦃ CanonicalWords11 ⦄ := by
  apply spec_mono (Array.update_spec xs i x (by simpa using hi))
  intro out he
  rw [he]
  intro y hy
  simp only [Array.set_val_eq] at hy
  rcases List.mem_set.mp hy with h | h
  · exact hx y h
  · subst y; exact hc

#print axioms spec_result
#print axioms add_spec
#print axioms reduce_spec
#print axioms mul_spec
#print axioms pow5_spec
#print axioms index_spec
#print axioms update_spec
end AspisRefine.PoolHash1
end
