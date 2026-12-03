import R2LCompileDigest

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable

/-- Canonicality of the unvisited suffix of a digest array. -/
def DigestsTail {n : Usize} (a : Array (Array aspis_core.field.M31 8#usize) n)
    (k : Nat) : Prop :=
  ∀ j, k ≤ j → j < n.val → DigestTail a[j]! 0

theorem digests_tail_step {n : Usize}
    (a : Array (Array aspis_core.field.M31 8#usize) n) (k : Nat) (hk : k < n.val) :
    DigestsTail a k ↔ DigestTail a[k]! 0 ∧ DigestsTail a (k+1) := by
  constructor
  · intro h
    exact ⟨h k (Nat.le_refl _) hk, fun j hj hn => h j (by omega) hn⟩
  · rintro ⟨h, ht⟩ j hj hn
    by_cases he : j = k
    · subst j; exact h
    · exact ht j (by omega) hn

theorem digests_tail_done {n : Usize}
    (a : Array (Array aspis_core.field.M31 8#usize) n) (k : Nat)
    (hk : n.val ≤ k) : DigestsTail a k := by
  intro j hj hn
  omega

/-- Symbolic step shared by the three exact emitted witness loops. -/
def digestsStep {n : Usize} (a : Array (Array aspis_core.field.M31 8#usize) n)
    (valid : Bool) (node : Usize) : Result (ControlFlow (Bool × Usize) Bool) :=
  if node.val < n.val then
    ok (ControlFlow.cont (valid && decide (DigestTail a[node.val]! 0),
      Usize.wrapping_add node 1#usize))
  else ok (ControlFlow.done valid)

/-- Total loop invariant, with a small symbolic length bound to use the existing
platform successor supplier. No digest contents are evaluated. -/
theorem digests_loop_spec (platform : I1.PlatformWord64) {n : Usize}
    (hn : n.val ≤ 1000) (a : Array (Array aspis_core.field.M31 8#usize) n)
    (body : Bool × Usize → Result (ControlFlow (Bool × Usize) Bool))
    (hbody : ∀ v k, body (v,k) = digestsStep a v k) (valid : Bool) (node : Usize) :
    loop body (valid,node) = ok (decide (valid = true ∧ DigestsTail a node.val)) := by
  let target := valid = true ∧ DigestsTail a node.val
  obtain ⟨b, hb, ht⟩ := I2.loop_ok_inv30 body
    (fun st : Bool × Usize => n.val - st.2.val)
    (fun st => (st.1 = true ∧ DigestsTail a st.2.val) ↔ target)
    (fun b => b = true ↔ target) (valid,node) Iff.rfl (by
      rintro ⟨v,k⟩ hinv
      dsimp only at hinv
      rw [hbody, digestsStep]
      by_cases hk : k.val < n.val
      · rw [ite_eq_left hk]
        refine ⟨_, rfl, ?_⟩
        have hs := I2.usize_succ30 platform k (by omega)
        dsimp only
        rw [hs]
        refine ⟨?_, by omega⟩
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact (and_assoc.trans (and_congr_right
          (fun _ => (digests_tail_step a k.val hk).symm))).trans hinv
      · rw [ite_eq_right hk]
        refine ⟨ControlFlow.done v, rfl, ?_⟩
        dsimp only
        have hd := digests_tail_done a k.val (by omega)
        simpa only [hd, and_true] using hinv)
  have he : b = decide target := by
    cases b <;> by_cases h : target <;> simp_all
  rw [hb, he]

#print axioms digests_tail_step
#print axioms digests_tail_done
#print axioms digests_loop_spec
end PTOP.R2L.Compile
end
