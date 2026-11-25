import EntryComposition
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem entry_composition : EntryComposition := by
  intro transferBounds withdrawalBounds recordsClosed flatClosed columnsClosed platform
  constructor
  · intro p w ctx s c h
    have hs := transfer_return_bounds platform _ _ _ _ _ h
    have hv := transferBounds platform _ _ _ _ _ h
    unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
    repeat' first
      | (have impossible : Never := by assumption
         cases impossible)
      | exact compile_copies_return recordsClosed flatClosed columnsClosed platform
          _ _ _ _ _ _ _ _ hs hv.1 hv.2.1 hv.2.2 h
      | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry, bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h)
      | (obtain ⟨v, _, h⟩ := bind_returns _ _ _ h; try dsimp only at h)
      | split at h
  · intro p w ctx s c h
    have hs := withdrawal_return_bounds platform _ _ _ _ _ h
    have hv := withdrawalBounds platform _ _ _ _ _ h
    unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
    repeat' first
      | (have impossible : Never := by assumption
         cases impossible)
      | exact compile_copies_return recordsClosed flatClosed columnsClosed platform
          _ _ _ _ _ _ _ _ hs hv.1 hv.2.1 hv.2.2 h
      | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry, bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h)
      | (obtain ⟨v, _, h⟩ := bind_returns _ _ _ h; try dsimp only at h)
      | split at h

theorem i1_target : I1Target :=
  entry_composition transfer_value_bounds withdrawal_value_bounds records_closed flat_closed columns_closed

#print axioms entry_composition
#print axioms i1_target
end I1
