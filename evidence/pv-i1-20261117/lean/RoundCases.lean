import RoundBounds
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem apply_round_return (platform : PlatformWord64) (a b : Array U32 16#usize)
    (round : Usize) (h : aspis_r0_poseidon_copy.apply_round a round = ok b) : CanonArray b := by
  unfold aspis_r0_poseidon_copy.apply_round at h
  split at h
  · obtain ⟨c, _, h⟩ := bind_returns _ _ _ h
    exact full_round_return platform a c b h
  · split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨c, _, h⟩ := bind_returns _ _ _ h
      exact internal_round_return a b c _ h
    · simp only [lift, bind_ok] at h
      obtain ⟨c, _, h⟩ := bind_returns _ _ _ h
      exact full_round_return platform a c b h

theorem leading_pair_return (platform : PlatformWord64)
    (pre absorb c0 c1 b : Array U32 16#usize)
    (h : aspis_r0_poseidon_copy.leading_pair pre absorb c0 c1 = ok b) : CanonArray b := by
  unfold aspis_r0_poseidon_copy.leading_pair at h
  obtain ⟨a, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨s, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨a1, _, h⟩ := bind_returns _ _ _ h
  exact full_round_return platform a1 c1 b h

#print axioms apply_round_return
#print axioms leading_pair_return
end I1
