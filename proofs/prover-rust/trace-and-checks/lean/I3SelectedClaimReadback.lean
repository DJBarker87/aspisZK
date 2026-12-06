import I3SelectedLayout
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem selected_claim_polynomial (platform : I1.PlatformWord64)
    (claims : Array aspis_core.field.QM31 84#usize) (cc : ∀ q ∈ claims.val, CanonQM31 q)
    (point column : Usize) (hp : point.val < 3) (hc : column.val < 28)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < 84 → (p j).eval x=absQM31 claims[j]!)
    (out : aspis_core.field.QM31)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim claims point column=ok out) :
    CanonQM31 out ∧ absQM31 out=(p (point.val*28+column.val)).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim at success
  simp only [selected_column_count,bind_ok,lift] at success
  have em : (Usize.wrapping_mul point 28#usize).val=point.val*28 :=
    I2.wrap_mul_small platform point 28#usize (by change point.val*28 < 65536; omega)
  have ea : (Usize.wrapping_add (Usize.wrapping_mul point 28#usize) column).val=point.val*28+column.val := by
    rw [I2.wrap_add_small platform _ _ (by rw [em]; omega),em]
  have canon := I1.array_index_preserves CanonQM31 claims cc _ out success
  have er := I2.index_read claims _ out success
  exact ⟨canon,by rw [er,ea]; exact (ep _ (by omega)).symm⟩

#print axioms selected_claim_polynomial
end I3
