import I3NativeMLE
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem statement_points_calls (z : Array aspis_core.field.QM31 10#usize)
    (points : Array (Array aspis_core.field.QM31 10#usize) 3#usize)
    (success : r1_wire.statement_points z=ok points) :
    ∃ successor middle absorption a7 b7 a6 b6,
      aspis_core.state_only_prefix.state_only_statement_points_loop z z
        aspis_core.field.QM31.ONE 10#usize=ok successor ∧
      Array.index_usize z 7#usize=ok a7 ∧
      aspis_core.field.QM31.sub aspis_core.field.QM31.ONE a7=ok b7 ∧
      Array.update z 7#usize b7=ok middle ∧
      Array.index_usize middle 6#usize=ok a6 ∧
      aspis_core.field.QM31.sub aspis_core.field.QM31.ONE a6=ok b6 ∧
      Array.update middle 6#usize b6=ok absorption ∧
      points=Array.make 3#usize [z,successor,absorption] := by
  have hlen : Slice.len (Array.to_slice z)=10#usize := by
    apply UScalar.eq_of_val_eq
    simp
  unfold r1_wire.statement_points aspis_core.state_only_prefix.r0.statement_points
    aspis_core.state_only_prefix.state_only_statement_points at success
  simp only [lift,bind_ok,hlen] at success
  obtain ⟨s,hs,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a7,ha7,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b7,hb7,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨middle,hm,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a6,ha6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b6,hb6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨absorption,hab,success⟩ := I1.bind_returns _ _ _ success
  exact ⟨s,middle,absorption,a7,b7,a6,b6,hs,ha7,hb7,hm,ha6,hb6,hab,(Result.ok_injective success).symm⟩

#print axioms statement_points_calls
end I3
