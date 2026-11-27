import ColumnsFinal
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

def CanonCopyBanks (banks : CopyBanks) : Prop :=
  BankShape banks.stable ∧ BankShape banks.late ∧ BankShape banks.merged

theorem copy_records_new_return (recordsClosed : RecordsClosure) (platform : PlatformWord64)
    input out rec chg snapshot asset records
    (hs : ScanBounds input rec chg snapshot asset)
    (hi : CanonM input.pair.value) (ho : CanonM out) (hc : CanonM chg.value)
    (h : CopyRecords.new input out rec chg snapshot asset = ok records) :
    NativeRecordsCanonical records.w records.p := by
  unfold CopyRecords.new at h
  obtain ⟨⟨w, p⟩, hr, h⟩ := bind_returns _ _ _ h
  have hh := recordsClosed platform _ _ _ _ _ _ _ _ hs hi ho hc hr
  cases Result.ok_injective h
  exact hh

theorem copy_records_banks_return (flatClosed : FlatClosure) (columnsClosed : ColumnsClosure)
    (platform : PlatformWord64) records out
    (hc : NativeRecordsCanonical records.w records.p) (h : CopyRecords.banks records = ok out) :
    ∀ banks, out = some banks → CanonCopyBanks banks := by
  unfold CopyRecords.banks at h
  obtain ⟨⟨valid, s, l, m⟩, hm, h⟩ := bind_returns _ _ _ h
  have cm := flatClosed platform _ _ _ _ _ _ hc hm
  simp only [Aeneas.Std.uncurry] at h
  split at h
  · obtain ⟨sb, hs, h⟩ := bind_returns _ _ _ h
    obtain ⟨lb, hl, h⟩ := bind_returns _ _ _ h
    obtain ⟨mb, hm, h⟩ := bind_returns _ _ _ h
    have cs := columnsClosed _ _ cm.1 hs
    have cl := columnsClosed _ _ cm.2.1 hl
    have cm := columnsClosed _ _ cm.2.2 hm
    cases Result.ok_injective h
    intro banks he
    cases he
    exact ⟨cs, cl, cm⟩
  · cases Result.ok_injective h
    intro banks he
    cases he

theorem compile_copies_return (recordsClosed : RecordsClosure) (flatClosed : FlatClosure)
    (columnsClosed : ColumnsClosure) (platform : PlatformWord64)
    input out rec chg pub anchor snapshot c
    (hs : ScanBounds input rec chg snapshot pub.asset)
    (hi : CanonM input.pair.value) (ho : CanonM out) (hc : CanonM chg.value)
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    CanonicalCompilation c := by
  unfold compile_forest_from_copies at h
  obtain ⟨records, hr, h⟩ := bind_returns _ _ _ h
  have cr := copy_records_new_return recordsClosed platform _ _ _ _ _ _ _ hs hi ho hc hr
  repeat' first
    | (have he := Result.ok_injective h
       cases he
       solve_by_elim)
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry, bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h)
    | (obtain ⟨v, hv, h⟩ := bind_returns _ _ _ h
       try dsimp only at h
       first
       | have cb := copy_records_banks_return flatClosed columnsClosed platform records v cr hv
       | skip)
    | (cases v <;> simp (config := { maxSteps := 1000000 }) only
        [Aeneas.Std.uncurry, bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h)
    | split at h


#print axioms compile_copies_return
end I1
