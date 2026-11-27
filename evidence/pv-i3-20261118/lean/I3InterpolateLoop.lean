import I3InterpolateStep
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def interpolationStage (values : Array aspis_core.field.QM31 28#usize) (n : Nat) : Polynomial QM31Exact :=
  ∑ i ∈ Finset.range n, interpolationTerm i (absQM31 values[i]!)

theorem interpolate_body_cont (values b : Array aspis_core.field.QM31 28#usize)
    (i : Usize) (cf) (hi : i<28#usize)
    (success : host_sumcheck.interpolate_loop.body values b i = ok cf) : ∃ s, cf=.cont s := by
  unfold host_sumcheck.interpolate_loop.body at success
  rw [ite_eq_left hi] at success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨_,_⟩,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  simp only [lift,bind_ok] at success
  exact ⟨_,(Result.ok_injective success).symm⟩

theorem interpolate_refines (platform : I1.PlatformWord64)
    (values out : Array aspis_core.field.QM31 28#usize)
    (hv : ∀ x ∈ values.val, CanonQM31 x)
    (success : host_sumcheck.interpolate values = ok out) :
    (∀ x ∈ out.val, CanonQM31 x) ∧ qpoly out=interpolationStage values 28 := by
  apply I1.loop_return_invariant
    (fun p => host_sumcheck.interpolate_loop.body values p.1 p.2)
    (fun p => p.2.val≤28 ∧ (∀ x ∈ p.1.val, CanonQM31 x) ∧
      qpoly p.1=interpolationStage values p.2.val)
    (fun b => (∀ x ∈ b.val, CanonQM31 x) ∧ qpoly b=interpolationStage values 28) ?_
    (Array.repeat 28#usize aspis_core.field.QM31.ZERO,0#usize)
    (by dsimp only; refine ⟨by simp,I1.array_repeat_preserves CanonQM31 28#usize _ qm31_zero_canon,?_⟩
        rw [zero_qpoly]; simp only [show (0#usize).val=0 from rfl,interpolationStage,Finset.range_zero,Finset.sum_empty])
    out success
  rintro ⟨b,i⟩ ⟨hi,hc,hpoly⟩ cf hh
  dsimp only at hi hc hpoly
  by_cases hlt : i<28#usize
  · have hiv : i.val<28 := hlt
    obtain ⟨⟨b',next⟩,rfl⟩ := interpolate_body_cont values b i cf hlt hh
    dsimp only
    obtain ⟨hc',hnext,hp'⟩ := interpolate_step platform values b b' i next hiv hv hc hh
    refine ⟨by omega,hc',?_⟩
    rw [hp',hpoly,hnext]
    simp only [interpolationStage,Finset.sum_range_succ]
  · unfold host_sumcheck.interpolate_loop.body at hh
    rw [ite_eq_right hlt] at hh
    cases Result.ok_injective hh
    dsimp only
    have hn : ¬i.val<28 := hlt
    have he : i.val=28 := by omega
    exact ⟨hc,by simpa only [he] using hpoly⟩

#print axioms interpolate_body_cont
#print axioms interpolate_refines
end I3
