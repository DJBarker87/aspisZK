import I3CopyWeightBits
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem copy_link_weight_canonical
    (link : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestLink)
    (index : U64) (variant : aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1)
    (out : aspis_core.field.M31)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight link index variant=ok out) : CanonM31 out := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight at success
  split at success
  · cases Result.ok_injective success
    exact m31_one_canon
  · obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
    simp only [lift,bind_ok] at success
    cases Result.ok_injective success
    cases b <;> change _<2147483647 <;> decide
  · obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
    simp only [lift,bind_ok] at success
    cases Result.ok_injective success
    cases b <;> change _<2147483647 <;> decide
  · simp only [lift,bind_ok] at success
    cases Result.ok_injective success
    exact copy_one_minus_low_bit_canonical _
  · simp only [lift,bind_ok] at success
    cases Result.ok_injective success
    exact copy_low_bit_canonical _
  · simp at success

#print axioms copy_link_weight_canonical
end I3
