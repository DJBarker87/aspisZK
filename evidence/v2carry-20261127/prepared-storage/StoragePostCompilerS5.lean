import StorageRawS5Core
import ReturnShapeS5

/-! Separately named source extraction for the literal returned storage chain.
This does not replace the old NativeStorage conclusion or assert writer identity. -/
namespace I2.StoragePostCompilerS5
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
open I1 I2.StorageRawS5Core
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local irreducible] fee_conservation.write_partial_bits CopyRecords.banks

theorem compile_storage_postS5 input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    ∃ records,
      CopyRecords.new input out rec chg snapshot pub.asset = ok records ∧
      NativeStoragePostPartialS5 records.w records.p c.trace.stable.c1 c.trace.late c.semantic_c1.c1 := by
  unfold compile_forest_from_copies at h
  obtain ⟨records,hr,h⟩ := I1.bind_returns _ _ _ h
  refine ⟨records,hr,?_⟩
  repeat' first
    | casesm Never
    | (guard_retS5 h
       have he := Result.ok_injective h
       cases he
       exact ⟨_,_,_,cb _ rfl,by assumption,by assumption,by assumption⟩)
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry, bind_tc_eq, lift,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, Bool.false_eq_true, ite_true, ite_false, Result.ok.injEq, reduceCtorEq] at h)
    | (guard_bindS5 h
       obtain ⟨v,hv,h⟩ := I1.bind_returns _ _ _ h
       try dsimp only at h
       first
       | have cb := I2.StorageRawS5Core.banks_storage records v hv
       | have hb : pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok v := hv
       | have hp : fee_conservation.write_partial_bits _ _ = ok v := hv
       | skip)
    | case_return h

#check compile_storage_postS5
#print axioms compile_storage_postS5
end I2.StoragePostCompilerS5
