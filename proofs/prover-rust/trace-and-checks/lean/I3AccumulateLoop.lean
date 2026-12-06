import I3AccumulateStep
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem accumulate_body_cont (basis : Array aspis_core.field.M31 28#usize)
    (scale : aspis_core.field.QM31) (b : Array aspis_core.field.QM31 28#usize)
    (k : Usize) (cf) (hk : k<28#usize)
    (success : host_sumcheck.accumulate_scaled_loop.body basis scale b k = ok cf) :
    ∃ s, cf=.cont s := by
  unfold host_sumcheck.accumulate_scaled_loop.body at success
  rw [ite_eq_left hk] at success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  simp only [lift,bind_ok] at success
  exact ⟨_,(Result.ok_injective success).symm⟩

theorem accumulate_loop_refines (platform : I1.PlatformWord64)
    (basis : Array aspis_core.field.M31 28#usize) (scale : aspis_core.field.QM31)
    (old out : Array aspis_core.field.QM31 28#usize)
    (hb : ∀ x ∈ basis.val, CanonM31 x) (hs : CanonQM31 scale)
    (ho : ∀ x ∈ old.val, CanonQM31 x)
    (success : host_sumcheck.accumulate_scaled old basis scale = ok out) :
    (∀ x ∈ out.val, CanonQM31 x) ∧ ∀ j, j<28 →
      absQM31 out[j]! = absQM31 old[j]! + absQM31 scale*baseToQ (absM31 basis[j]!) := by
  apply I1.loop_return_invariant
    (fun p => host_sumcheck.accumulate_scaled_loop.body basis scale p.1 p.2)
    (fun p => p.2.val≤28 ∧ (∀ x ∈ p.1.val, CanonQM31 x) ∧
      ∀ j, j<28 → absQM31 p.1[j]! = absQM31 old[j]! +
        if j<p.2.val then absQM31 scale*baseToQ (absM31 basis[j]!) else 0)
    (fun b => (∀ x ∈ b.val, CanonQM31 x) ∧ ∀ j, j<28 →
      absQM31 b[j]! = absQM31 old[j]! + absQM31 scale*baseToQ (absM31 basis[j]!)) ?_
    (old,0#usize) (by dsimp only; refine ⟨by simp,ho,?_⟩; intro j hj; simp) out success
  rintro ⟨b,k⟩ ⟨hk,hc,hvals⟩ cf hh
  dsimp only at hk hc hvals
  by_cases hlt : k<28#usize
  · have hkv : k.val<28 := hlt
    obtain ⟨⟨b',next⟩,rfl⟩ := accumulate_body_cont basis scale b k cf hlt hh
    dsimp only
    obtain ⟨hc',hv,hw,hframe⟩ := accumulate_step platform basis scale b b' k next hkv hb hs hc hh
    refine ⟨by omega,hc',?_⟩
    intro j hj
    by_cases he : k.val=j
    · subst j
      rw [hw,hvals k.val hkv,ite_eq_right (Nat.lt_irrefl _),add_zero,
        ite_eq_left (by omega : k.val<next.val)]
    · rw [hframe j he,hvals j hj]
      by_cases hjk : j<k.val
      · rw [ite_eq_left hjk,ite_eq_left (by omega : j<next.val)]
      · rw [ite_eq_right hjk,ite_eq_right (by omega : ¬j<next.val)]
  · unfold host_sumcheck.accumulate_scaled_loop.body at hh
    rw [ite_eq_right hlt] at hh
    cases Result.ok_injective hh
    dsimp only
    have hn : ¬k.val<28 := hlt
    have he : k.val=28 := by omega
    refine ⟨hc,?_⟩
    intro j hj
    have hhj := hvals j hj
    simpa only [he,ite_eq_left hj] using hhj

#print axioms accumulate_body_cont
#print axioms accumulate_loop_refines
end I3
