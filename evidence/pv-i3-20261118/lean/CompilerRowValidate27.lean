import CompilerRowM31Val27
import CompilerRowOccFree27
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_profile
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

theorem ne_trait27 (x y : aspis_core.field.M31) (b : Bool)
    (h : core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 x y = ok b) :
    b = true ↔ x ≠ y := by
  revert h
  cases b <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31, aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_ok] <;> intro h <;> rw [h]

theorem eq_m31_27 (x y : aspis_core.field.M31) (b : Bool)
    (h : aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq x y = ok b) : b = true ↔ x = y := by
  simp only [aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq] at h
  have := Result.ok_injective h
  subst this
  simp

theorem canon_loop27 (platform : I1.PlatformWord64) (value : Array aspis_core.field.M31 8#usize) :
    ∀ i : Usize, i.val ≤ 8 → (∀ k, k < i.val → (value[k]!).val < 2147483647) →
      I1.Returns (fun b : Bool => b = true → ∀ k, k < 8 → (value[k]!).val < 2147483647)
        (digest_is_canonical_loop value i) := by
  intro i hi hinv
  unfold digest_is_canonical_loop
  refine I1.loop_return_invariant (fun i1 => digest_is_canonical_loop.body value i1)
    (fun i => i.val ≤ 8 ∧ ∀ k, k < i.val → (value[k]!).val < 2147483647)
    (fun b : Bool => b = true → ∀ k, k < 8 → (value[k]!).val < 2147483647) ?_ i ⟨hi, hinv⟩
  intro i hi r hr
  unfold digest_is_canonical_loop.body at hr
  simp only [lift, bind_ok] at hr
  have hlen : (Slice.len (Array.to_slice value)).val = 8 := by
    simp [Slice.len, Array.to_slice]
  by_cases hl : i < Slice.len (Array.to_slice value)
  · have hl' : i.val < 8 := by
      have := (UScalar.lt_equiv i (Slice.len (Array.to_slice value))).1 hl
      omega
    simp only [hl, ↓reduceIte] at hr
    obtain ⟨m, hm, hr⟩ := I1.bind_returns _ _ _ hr
    have em := index_read _ _ _ hm
    split at hr
    · rename_i hg
      cases Result.ok_injective hr
      intro hf; simp at hf
    · rename_i hg
      have hg' : m.val < 2147483647 := by
        simpa [aspis_core.field.P, UScalar.le_equiv] using hg
      cases Result.ok_injective hr
      have hw : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        have := wrap_add_small platform i 1#usize (by simp; omega)
        simpa using this
      refine ⟨by rw [hw]; omega, ?_⟩
      intro k hk
      rw [hw] at hk
      by_cases hke : k = i.val
      · subst hke; rw [← em]; exact hg'
      · exact hi.2 k (by omega)
  · simp only [hl, ↓reduceIte] at hr
    cases Result.ok_injective hr
    intro _ k hk
    apply hi.2
    have : ¬ i.val < 8 := fun h8 => hl ((UScalar.lt_equiv _ _).2 (by omega))
    omega

end I2
