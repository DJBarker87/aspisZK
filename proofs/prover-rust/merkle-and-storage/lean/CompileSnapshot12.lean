import StorageAttachment
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem compile_snapshot12 input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    c.public_statement.live_snapshot = snapshot := by
    unfold compile_forest_from_copies at h
    repeat' first
      | (solve |
          have he := core.result.Result.Ok.inj (Result.ok_injective h)
          have hv := congrArg (fun x : I1.Compilation => x.public_statement.live_snapshot) he
          exact hv.symm)
      | (solve |
          have he := core.result.Result.Ok.inj h
          have hv := congrArg (fun x : I1.Compilation => x.public_statement.live_snapshot) he
          exact hv.symm)
      | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry, bind_tc_eq, lift,
          core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h)
      | (obtain ⟨v,hv,h⟩ := I1.bind_returns _ _ _ h; try dsimp only at h)
      | (cases v <;> simp (config := { maxSteps := 1000000 }) only
          [Aeneas.Std.uncurry,bind_tc_eq,lift,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame,Bool.false_eq_true,↓reduceIte,Result.ok.injEq,reduceCtorEq] at h)
      | split at h

#print axioms compile_snapshot12
end I2
