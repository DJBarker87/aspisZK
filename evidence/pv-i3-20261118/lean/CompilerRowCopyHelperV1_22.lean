import CompilerRowCopyRowsMain22
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Both value arrays of a copy-logup row are canonical (the weights are tracked by `RowCanon`). -/
def RowValuesCanon (r : CLRow) : Prop :=
  (∀ y ∈ r.producer_values.val, CanonQM31 y) ∧ (∀ y ∈ r.consumer_values.val, CanonQM31 y)

theorem copy_helper_v1_unfold (trace : CTrace) (append : U64) (lambda chi : aspis_core.field.QM31)
    (helper : alloc.vec.Vec aspis_core.field.QM31)
    (success : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      trace append lambda chi=ok (.Ok helper)) :
    ∃ rows, pool_v1_pair_forest_copy_rows_v1 trace append lambda=ok (.Ok rows) ∧
      aspis_statement.logup.build_copy_logup_helper (alloc.vec.Vec.deref rows) chi=ok (.Ok helper) := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1 at success
  obtain ⟨r,hr,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cf,hcf,success⟩ := I1.bind_returns _ _ _ success
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at success
  | Ok rows =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    simp only at success
    obtain ⟨r1,hr1,success⟩ := I1.bind_returns _ _ _ success
    cases r1 with
    | Err e =>
      simp [core.result.Result.map_err,aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1.closure.Insts.CoreOpsFunctionFnOnceTupleLogUpErrorPoolV1PairTraceErrorV1,aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1.closure.Insts.CoreOpsFunctionFnOnceTupleLogUpErrorPoolV1PairTraceErrorV1.call_once] at success
    | Ok h =>
      simp [core.result.Result.map_err] at success
      subst success
      exact ⟨rows,hr,hr1⟩


theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val=v.val := by
  simp [alloc.vec.Vec.deref]

/-- Witness-side copy row statement for a successful honest helper build:
every helper entry is the sum of the enabled registry links' terms landing on its row
(producer minus consumer), and the emitted cleared residual vanishes on the emitted row.
Premise `hvals`: the compressed values written into the rows are canonical (per execution;
not yet derived from the I1 bank shape). -/
theorem copy_helper_v1_rows (platform : I1.PlatformWord64) (trace : CTrace) (append : U64)
    (lambda chi : aspis_core.field.QM31) (hc : CanonQM31 chi) (helper : alloc.vec.Vec aspis_core.field.QM31)
    (success : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      trace append lambda chi=ok (.Ok helper))
    (hvals : ∀ rows : alloc.vec.Vec CLRow, pool_v1_pair_forest_copy_rows_v1 trace append lambda=ok (.Ok rows) →
      ∀ r ∈ rows.val, RowValuesCanon r) :
    ∃ rows R, pool_v1_pair_forest_copy_rows_v1 trace append lambda=ok (.Ok rows) ∧
      build_pool_v1_pair_forest_copy_registry_v1=ok (.Ok R) ∧ R.val.length=136 ∧
      helper.val.length=1024 ∧ ∀ r, r<1024 →
        absQM31 helper.val[r]! = regP (absQM31 chi) trace append lambda R.val 136 r-
          regC (absQM31 chi) trace append lambda R.val 136 r ∧
        copyResidualFormula (absQM31 chi) (absQM31 helper.val[r]!)
          (absQM31 rows.val[r]!.producer_values[0]!) (absQM31 rows.val[r]!.producer_values[1]!)
          (absQM31 rows.val[r]!.consumer_values[0]!) (absQM31 rows.val[r]!.consumer_values[1]!)
          (baseToQ (absM31 rows.val[r]!.producer_weights[0]!)) (baseToQ (absM31 rows.val[r]!.producer_weights[1]!))
          (baseToQ (absM31 rows.val[r]!.consumer_weights[0]!)) (baseToQ (absM31 rows.val[r]!.consumer_weights[1]!))=0 := by
  obtain ⟨rows,hrows,hbuild⟩ := copy_helper_v1_unfold trace append lambda chi helper success
  obtain ⟨R,hR,hRlen,hlen,hcan,hsum⟩ := copy_rows_v1_sums platform (absQM31 chi) trace append lambda rows hrows
  have hlen' : (alloc.vec.Vec.deref rows).val.length=1024 := by rw [vec_deref_val]; exact hlen
  have hok := build_copy_logup_helper_rows (alloc.vec.Vec.deref rows) chi 1024 (by omega) hlen' helper hbuild
  refine ⟨rows,R,hrows,hR,hRlen,hok.1,?_⟩
  intro r hr
  have hmem : rows.val[r]! ∈ rows.val := by
    simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : r<rows.val.length),
      Option.getD_some] using List.getElem_mem (by omega : r<rows.val.length)
  obtain ⟨hcp,hcc⟩ := hcan _ hmem
  obtain ⟨hvp,hvc⟩ := hvals rows hrows _ hmem
  let u : Usize := Usize.ofNatCore r (by scalar_tac)
  have hu : u.val=r := by simp [u]
  obtain ⟨out,hout,hget⟩ := hok.2 u (by omega)
  rw [hu] at hout hget
  have hrow : (alloc.vec.Vec.deref rows).val[r]! = rows.val[r]! := by rw [vec_deref_val]
  rw [hrow] at hout
  obtain ⟨_,_,_,_,_,e⟩ := copy_logup_helper_row_readback _ u chi out hvp hvc hcp hcc hc hout
  have hres := copy_row_residual_zero _ u chi out hvp hvc hcp hcc hc hout
  rw [hget]
  refine ⟨?_,hres⟩
  rw [e]
  obtain ⟨hs1,hs2⟩ := hsum r hr
  rw [hRlen] at hs1 hs2
  rw [← hs1,← hs2]
  unfold copyHelperRow rowP rowC pairT
  ring

#print axioms copy_helper_v1_unfold
#print axioms copy_helper_v1_rows
end I3
