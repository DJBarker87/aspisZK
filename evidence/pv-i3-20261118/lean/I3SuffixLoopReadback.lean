import I3SuffixStepReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem suffix_loop_polynomial (platform : I1.PlatformWord64) (round remaining : U32) (assignment : Usize)
    (hr : round.val+remaining.val < 10) (old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (before out : Array aspis_core.field.QM31 10#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (eb : ∀ j, j < 10 → (old j).eval x=absQM31 before[j]!)
    (success : host_sumcheck.set_suffix_loop before round remaining assignment 0#u32=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 10 →
      (suffixUpdatePolynomial old round remaining assignment remaining.val j).eval x=absQM31 out[j]! := by
  apply I1.loop_return_invariant
    (fun state => host_sumcheck.set_suffix_loop.body round remaining assignment state.1 state.2)
    (fun state => state.2.val ≤ remaining.val ∧ (∀ q ∈ state.1.val, CanonQM31 q) ∧
      ∀ j, j < 10 → (suffixUpdatePolynomial old round remaining assignment state.2.val j).eval x=absQM31 state.1[j]!)
    (fun result => (∀ q ∈ result.val, CanonQM31 q) ∧ ∀ j, j < 10 →
      (suffixUpdatePolynomial old round remaining assignment remaining.val j).eval x=absQM31 result[j]!)
    ?_ (before,0#u32) ⟨by change 0 ≤ remaining.val; omega,cb,eb⟩ out success
  rintro ⟨current,offset⟩ ⟨ho,cc,ec⟩ flow hh
  dsimp only at ho cc ec
  by_cases hlt : offset < remaining
  · have hov : offset.val < remaining.val := hlt
    obtain ⟨after,ef,ca,ea⟩ := suffix_step_polynomial platform round remaining offset assignment hr hov old x current cc ec flow hh
    subst flow
    have hn := suffix_offset_next offset (by omega)
    refine ⟨by rw [hn]; omega,ca,?_⟩
    simpa only [hn] using ea
  · have hnv : ¬offset.val < remaining.val := hlt
    have he : offset.val=remaining.val := by omega
    simp only [host_sumcheck.set_suffix_loop.body,hlt,ite_false] at hh
    cases Result.ok_injective hh
    exact ⟨cc,by simpa only [he] using ec⟩

theorem set_suffix_polynomial (platform : I1.PlatformWord64) (round remaining : U32) (assignment : Usize)
    (hr : round.val+remaining.val < 10) (old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (before out : Array aspis_core.field.QM31 10#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (eb : ∀ j, j < 10 → (old j).eval x=absQM31 before[j]!)
    (success : host_sumcheck.set_suffix before round remaining assignment=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 10 →
      (suffixUpdatePolynomial old round remaining assignment remaining.val j).eval x=absQM31 out[j]! := by
  exact suffix_loop_polynomial platform round remaining assignment hr old x before out cb eb success

#print axioms suffix_loop_polynomial
#print axioms set_suffix_polynomial
end I3
