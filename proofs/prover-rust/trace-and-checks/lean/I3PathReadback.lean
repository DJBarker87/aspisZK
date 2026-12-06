import I3PathLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem path_lanes_polynomial (platform : I1.PlatformWord64)
    (selector : aspis_core.field.QM31) (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (csel : CanonQM31 selector) (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (cs : ∀ q ∈ openings.succ_z.val, CanonQM31 q)
    (s : Polynomial QM31Exact) (p ps : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (es : absQM31 selector=s.eval x)
    (ez : ∀ j, j < 16 → (p j).eval x=absQM31 openings.z[j]!)
    (et : ∀ j, j < 16 → (ps j).eval x=absQM31 openings.succ_z[j]!)
    (out : Array aspis_core.field.QM31 17#usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal selector openings=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 17 →
      (pathPrefixPolynomial s (p 0) p ps 8 j).eval x=absQM31 out[j]! := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal at success
  obtain ⟨bit,hbit,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨diff,hdiff,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨prod,hprod,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨selected,hselected,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨before,hbefore,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cb,eb⟩ := selector_index_polynomial openings.z cz p x ez 0#usize (by decide) bit hbit
  obtain ⟨cd,ed⟩ := qm31_sub_polynomial bit aspis_core.field.QM31.ONE diff cb qm31_one_canon (p 0) 1 x eb
    (by simp [absQM31_one]) hdiff
  obtain ⟨cp,ep⟩ := qm31_mul_polynomial bit diff prod cb cd (p 0) (p 0-1) x eb ed hprod
  obtain ⟨cselected,eselected⟩ := qm31_mul_polynomial selector prod selected csel cp s (p 0*(p 0-1)) x es ep hselected
  have czero : ∀ q ∈ (Array.repeat 17#usize aspis_core.field.QM31.ZERO).val, CanonQM31 q :=
    I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon
  have ezero : ∀ j, j < (17#usize).val → (0 : Polynomial QM31Exact).eval x=
      absQM31 (Array.repeat 17#usize aspis_core.field.QM31.ZERO)[j]! := by
    intro j hj
    simp only [Array.getElem!_Nat_eq,Array.repeat_val,List.getElem!_replicate,hj,ite_true,absQM31_zero,Polynomial.eval_zero]
  obtain ⟨ci,ei⟩ := array_update_polynomial (Array.repeat 17#usize aspis_core.field.QM31.ZERO) before 0#usize
    (by decide) selected czero cselected (fun _ => 0) (s*(p 0*(p 0-1))) x ezero eselected.symm hbefore
  apply path_loop_polynomial platform selector bit openings.z openings.succ_z csel cb cz cs s (p 0) p ps x es eb ez et before out ci ei
  simpa only [aspis_statement.poseidon2.DIGEST_ELEMS] using success

#print axioms path_lanes_polynomial
end I3
