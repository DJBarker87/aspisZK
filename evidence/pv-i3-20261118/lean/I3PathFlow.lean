import I3PathStep
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false

theorem path_body_cont (selector bit : aspis_core.field.QM31) (z succ : SixteenQ)
    (it it1 : core.ops.range.Range Usize) (lane : Usize) (before : Array aspis_core.field.QM31 17#usize)
    (flow : ControlFlow ((core.ops.range.Range Usize) × Array aspis_core.field.QM31 17#usize)
      (Array aspis_core.field.QM31 17#usize))
    (hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize it=ok (some lane,it1))
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop.body selector z succ bit it before=ok flow) :
    ∃ out, flow=.cont (it1,out) := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop.body at success
  simp only [hn,lift,bind_ok] at success
  obtain ⟨v0,h0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v3,h3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v4,h4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v5,h5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v6,h6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v7,h7,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v8,h8,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v9,h9,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v10,h10,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v11,h11,success⟩ := I1.bind_returns _ _ _ success
  exact ⟨v11,(Result.ok_injective success).symm⟩

#print axioms path_body_cont
end I3
