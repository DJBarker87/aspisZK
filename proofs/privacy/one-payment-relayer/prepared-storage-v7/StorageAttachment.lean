import PartsRead
import PhysicalTransport
import StoragePostCompilerS5
import PartialWriterCellsS7Core
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

/-- LEAD TO CONFIRM: the literal compiler's postwriter storage binding.
The raw banks and both actual writer equations remain explicit. -/
abbrev NativeStorage := StorageRawS5Core.NativeStoragePostPartialS5

/-- Raw bank extraction retains its prewriter conclusion under the explicit
raw namespace; it is not a postwriter identity assertion. -/
theorem banks_storage records out (h : CopyRecords.banks records = ok out) :
    ∀ banks, out = some banks →
      StorageRawS5Core.NativeStorage records.w records.p banks.stable banks.late banks.merged :=
  StorageRawS5Core.banks_storage records out h

/-- The exact two successful partial-bit writes used by the compiler. -/
theorem compile_storage input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    ∃ records,
      CopyRecords.new input out rec chg snapshot pub.asset = ok records ∧
      NativeStorage records.w records.p c.trace.stable.c1 c.trace.late c.semantic_c1.c1 :=
  StoragePostCompilerS5.compile_storage_postS5 input out rec chg pub anchor snapshot c h

/-- A postwriter column retains its actual prewriter columns call and write. -/
def ColumnsPostS7 (flat : Array U32 16384#usize)
    (out : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize) : Prop :=
  ∃ raw base, columns flat = ok raw ∧
    pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok base ∧
    fee_conservation.write_partial_bits raw base = ok out

/-- The source's auxiliary row constant, at the existing word-width premise. -/
theorem partial_base_valueS7 (platform : I1.PlatformWord64) (base : Usize)
    (h : pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok base) :
    base = 1008#usize := by
  have hc : pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok 1008#usize := by
    unfold pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1
    change UScalar.tryMk .Usize 1008 = ok 1008#usize
    simp [UScalar.tryMk,UScalar.tryMkOpt,UScalar.check_bounds,
      UScalar.max,UScalarTy.Usize_numBits_eq,platform,I1.PlatformWord64,Result.ofOption]
  rw [hc] at h
  exact (Result.ok_injective h).symm

def CompilationStorage (c : I1.Compilation) : Prop :=
  ∃ w p, NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1

theorem compile_storage_exists input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    CompilationStorage c := by
  obtain ⟨records,_,hs⟩ := compile_storage input out rec chg pub anchor snapshot c h
  exact ⟨records.w,records.p,hs⟩

theorem transfer_storage p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    CompilationStorage c := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  repeat' first
    | (have impossible : Never := by assumption
       cases impossible)
    | exact compile_storage_exists _ _ _ _ _ _ _ _ h
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry,bind_tc_eq,lift,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,Result.ok.injEq,reduceCtorEq] at h)
    | (obtain ⟨v,_,h⟩ := I1.bind_returns _ _ _ h; try dsimp only at h)
    | split at h

theorem withdrawal_storage p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    CompilationStorage c := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  repeat' first
    | (have impossible : Never := by assumption
       cases impossible)
    | exact compile_storage_exists _ _ _ _ _ _ _ _ h
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry,bind_tc_eq,lift,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,Result.ok.injEq,reduceCtorEq] at h)
    | (obtain ⟨v,_,h⟩ := I1.bind_returns _ _ _ h; try dsimp only at h)
    | split at h

#print axioms partial_base_valueS7
#print axioms compile_storage
#print axioms transfer_storage
#print axioms withdrawal_storage
end I2
