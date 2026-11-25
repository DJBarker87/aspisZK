import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3PublicDigestDecompose
import I3PublicDigestPrefixReadback
import I3DigestWalkReadback
import I3PublicDigestCompleteModel
import I3DigestWalkReadbackR35
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem public_digest_polynomial_r35 (platform : I1.PlatformWord64) (mapRow : MapRows35)
    (sp : DigestPublic) (cp : DigestPublicCanonical sp)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q)
    (high low z : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!)
    (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (ez : ∀ i, i < 16 → (z i).eval x=absQM31 openings.z[i]!)
    (out : Array aspis_core.field.QM31 8#usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes sp openings selectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ i, i < 8 →
      (publicDigestPolynomial sp high low z i).eval x=absQM31 out[i]! := by
  classical
  rw [public_digest_decompose] at success
  obtain ⟨d4,hp,success⟩ := I1.bind_returns _ _ _ success
  unfold nativePublicDigestTail at success
  obtain ⟨⟨d5,source⟩,hwalk,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,hq3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨d6,hd6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨carry,hcarry,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c4,e4⟩ := public_digest_prefix_polynomial platform openings.z selectors ch cl cz high low z x eh el ez sp cp d4 hp
  obtain ⟨esource,c5,e5⟩ := digest_walk_polynomial_r35 platform mapRow sp.transition.live_snapshot openings.z selectors
    cp.frontier ch cl cz high low z (digestPublicPrefixPolynomial sp high low z) x eh el ez d4 d5 c4 e4 source hwalk
  have hfinal := success
  subst source
  obtain ⟨c6,e6⟩ := digest_selected_binding_polynomial platform selectors openings.z (digestPublicRow 53#usize 11#usize)
    0#usize sp.transition.candidate_afterstate.next_root false ch cl cz cp.next_root (by decide) high low z
    (digestWalkPolynomial sp.transition.live_snapshot high low z (digestPublicPrefixPolynomial sp high low z) 20)
    x eh el ez d5 d6 c5 e5 q3 hq3 hd6
  have ec := digest_carry_word_eq _ carry hcarry
  by_cases hc : carry < 20#usize
  · simp only [hc,ite_true] at hfinal
    obtain ⟨q4,hq4,hf1⟩ := I1.bind_returns _ _ _ hfinal
    obtain ⟨a,ha,hf2⟩ := I1.bind_returns _ _ _ hf1
    have ca := I1.array_index_preserves (fun a => ∀ q ∈ a.val, CanonM31 q)
      sp.transition.candidate_afterstate.next_frontier cp.next_frontier carry a ha
    have ea := I2.index_read sp.transition.candidate_afterstate.next_frontier carry a ha
    obtain ⟨co,eo⟩ := digest_selected_binding_polynomial platform selectors openings.z
      (digestPublicRow (Usize.wrapping_add 33#usize carry) 11#usize) 0#usize a false
      ch cl cz ca (by decide) high low z (digestPublicRootPolynomial sp high low z) x eh el ez d6 out c6 e6 q4 hq4 hf2
    exact ⟨co,by simpa only [publicDigestPolynomial,ec,if_pos hc,digestPublicBindingPolynomial,ea,show (0#usize).val=0 from rfl] using eo⟩
  · simp only [hc,ite_false] at hfinal
    cases Result.ok_injective hfinal
    exact ⟨c6,by simpa only [publicDigestPolynomial,ec,if_neg hc,digestPublicRootPolynomial,digestPublicBindingPolynomial,show (0#usize).val=0 from rfl] using e6⟩

#print axioms public_digest_polynomial_r35
end I3
