import PartsRead
import PhysicalTransport
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

/-- Actual storage-chain returns, with no selector or source-value law. -/
def NativeStorage (w : RW) (p : RP)
    (sb lb mb : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize) : Prop :=
  ∃ pt stable late merged limit,
    parts w p = ok pt ∧ aspis_r0_writer_copies.TRACE_CELLS = ok limit ∧
    merged_banks_loop {start := 0#usize, «end» := limit} pt
      (Array.repeat 16384#usize 0#u32) (Array.repeat 16384#usize 0#u32) = ok (stable,late) ∧
    aspis_r0_writer_copies.merge_check stable late = ok true ∧
    aspis_r0_writer_copies.merge_copy stable late = ok merged ∧
    columns stable = ok sb ∧ columns late = ok lb ∧ columns merged = ok mb

theorem banks_storage records out (h : CopyRecords.banks records = ok out) :
    ∀ banks, out = some banks →
      NativeStorage records.w records.p banks.stable banks.late banks.merged := by
  unfold CopyRecords.banks at h
  obtain ⟨⟨valid,s,l,m⟩,hm,h⟩ := I1.bind_returns _ _ _ h
  simp only [Aeneas.Std.uncurry] at h
  split at h
  · rename_i hv
    obtain ⟨sb,hs,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨lb,hl,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨mb,hmb,h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h
    intro banks he
    cases he
    unfold merged_banks at hm
    obtain ⟨pt,hp,hm⟩ := I1.bind_returns _ _ _ hm
    obtain ⟨limit,hi,hm⟩ := I1.bind_returns _ _ _ hm
    obtain ⟨⟨s',l'⟩,hloop,hm⟩ := I1.bind_returns _ _ _ hm
    obtain ⟨check,hcheck,hm⟩ := I1.bind_returns _ _ _ hm
    obtain ⟨m',hmerge,hm⟩ := I1.bind_returns _ _ _ hm
    cases Result.ok_injective hm
    exact ⟨pt,s,l,m,limit,hp,hi,hloop,by simpa only [hv] using hcheck,hmerge,hs,hl,hmb⟩
  · cases Result.ok_injective h
    intro banks he
    cases he

/-- The same CopyRecords and bank returns that the successful helper consumed. -/
theorem compile_storage input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    ∃ records,
      CopyRecords.new input out rec chg snapshot pub.asset = ok records ∧
      NativeStorage records.w records.p c.trace.stable.c1 c.trace.late c.semantic_c1.c1 := by
  unfold compile_forest_from_copies at h
  obtain ⟨records,hr,h⟩ := I1.bind_returns _ _ _ h
  refine ⟨records,hr,?_⟩
  repeat' first
    | (have he := Result.ok_injective h
       cases he
       solve_by_elim)
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry, bind_tc_eq, lift,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h)
    | (obtain ⟨v,hv,h⟩ := I1.bind_returns _ _ _ h
       try dsimp only at h
       first
       | have cb := banks_storage records v hv
       | skip)
    | (cases v <;> simp (config := { maxSteps := 1000000 }) only
        [Aeneas.Std.uncurry,bind_tc_eq,lift,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,Bool.false_eq_true,↓reduceIte,Result.ok.injEq,reduceCtorEq] at h)
    | split at h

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

#print axioms transfer_storage
#print axioms withdrawal_storage
end I2
