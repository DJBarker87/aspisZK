import I3RootStep
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem rootCoeff_prefix (b old : Array aspis_core.field.M31 28#usize)
    (root : aspis_core.field.M31) (k j : Nat) (hj : j<k)
    (he : ∀ t, t<k → b[t]! = old[t]!) : rootCoeff b root j = rootCoeff old root j := by
  unfold rootCoeff shiftedCoeff
  rw [he j hj]
  by_cases hz : j=0
  · simp only [hz, ↓reduceIte]
  · rw [he (j-1) (by omega)]

/-- Completed native descending multiplication: every address below K has its
X-root coefficient; all other addresses are unchanged. No numeral recurrence. -/
theorem multiply_root_loop_refines (platform : I1.PlatformWord64)
    (old out : Array aspis_core.field.M31 28#usize) (root : aspis_core.field.M31)
    (K : Usize) (hK : K.val ≤ 28)
    (hb : ∀ x ∈ old.val, CanonM31 x) (hr : CanonM31 root)
    (success : host_sumcheck.multiply_by_root_loop old root K = ok out) :
    (∀ x ∈ out.val, CanonM31 x) ∧
    (∀ j, j < K.val → absM31 out[j]! = rootCoeff old root j) ∧
    (∀ j, K.val ≤ j → out[j]! = old[j]!) := by
  apply I1.loop_return_invariant
    (fun p => host_sumcheck.multiply_by_root_loop.body root p.1 p.2)
    (fun p => p.2.val ≤ K.val ∧ (∀ x ∈ p.1.val, CanonM31 x) ∧
      (∀ j, j<p.2.val → p.1[j]! = old[j]!) ∧
      (∀ j, p.2.val ≤ j → j<K.val → absM31 p.1[j]! = rootCoeff old root j) ∧
      (∀ j, K.val ≤ j → p.1[j]! = old[j]!))
    (fun out => (∀ x ∈ out.val, CanonM31 x) ∧
      (∀ j, j<K.val → absM31 out[j]! = rootCoeff old root j) ∧
      (∀ j, K.val ≤ j → out[j]! = old[j]!)) ?_
    (old,K) (by dsimp only; exact ⟨le_rfl,hb,by intros; rfl,by intros; omega,by intros; rfl⟩) out success
  rintro ⟨b,k⟩ ⟨hk,hb,hprefix,hchanged,hframe⟩ cf hh
  dsimp only at hk hb hprefix hchanged hframe
  have original := hh
  unfold host_sumcheck.multiply_by_root_loop.body at hh
  split at hh
  · rename_i hgt
    simp only [lift, bind_ok] at hh
    obtain ⟨z,hz,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    dsimp only
    have hp : 0<k.val := by exact hgt
    obtain ⟨hv,hbc,hwrite,hfr⟩ := multiply_root_step platform b b' root k _
      ⟨hp,by omega⟩ hb hr original
    refine ⟨by omega,hbc,?_,?_,?_⟩
    · intro j hj
      exact (hfr j (by omega)).trans (hprefix j (by omega))
    · intro j hj htop
      by_cases he : (Usize.wrapping_sub k 1#usize).val = j
      · rw [←he,hwrite]
        exact rootCoeff_prefix b old root k.val _ (by omega) hprefix
      · rw [hfr j he]
        exact hchanged j (by omega) htop
    · intro j hj
      exact (hfr j (by omega)).trans (hframe j hj)
  · rename_i hng
    cases Result.ok_injective hh
    dsimp only
    have hn : ¬ k.val>0 := hng
    have hz : k.val=0 := by omega
    exact ⟨hb,fun j hj => hchanged j (by omega) hj,hframe⟩

#print axioms rootCoeff_prefix
#print axioms multiply_root_loop_refines
end I3
