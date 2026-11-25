import I3LiftM31
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem pattern_power_table_canonical
    (lambda power : aspis_core.field.QM31) (initial out : Array aspis_core.field.QM31 16#usize)
    (limb last : Usize) (cl : CanonQM31 lambda) (cp : CanonQM31 power)
    (ci : ∀ q ∈ initial.val, CanonQM31 q)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0 lambda initial power limb=ok (out,last)) :
    ∀ q ∈ out.val, CanonQM31 q := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0 at success
  apply I1.loop_return_invariant
    (fun s => aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0.body lambda s.1 s.2.1 s.2.2)
    (fun s => (∀ q ∈ s.1.val, CanonQM31 q) ∧ CanonQM31 s.2.1)
    (fun pair => ∀ q ∈ pair.1.val, CanonQM31 q) ?_
    (initial,power,limb) ⟨ci,cp⟩ (out,last) success
  rintro ⟨a,power,i⟩ ⟨ca,cp⟩ cf hh
  dsimp only at ca cp
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0.body at hh
  split at hh
  · simp only [lift,bind_ok] at hh
    obtain ⟨a1,ha1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨power1,hpower1,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    exact ⟨array_update_predicate CanonQM31 a a1 i power ca cp ha1,
      (returned_total (qm31_mul_refines power lambda cp cl) hpower1).1⟩
  · cases Result.ok_injective hh
    exact ca

#print axioms pattern_power_table_canonical
end I3
