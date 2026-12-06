import CompilerRowCopyLoop22
import RegistrySuccessful12
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def emptyCopyRow : CLRow :=
  {producer_values:=Array.repeat 2#usize aspis_core.field.QM31.ZERO,
   producer_weights:=Array.repeat 2#usize aspis_core.field.M31.ZERO,
   consumer_values:=Array.repeat 2#usize aspis_core.field.QM31.ZERO,
   consumer_weights:=Array.repeat 2#usize aspis_core.field.M31.ZERO}

theorem emptyCopyRow_canon : RowCanon emptyCopyRow := by
  have hz : CanonM31 aspis_core.field.M31.ZERO := m31_zero_canon
  constructor <;>
  · intro y hy
    simp only [emptyCopyRow,Array.repeat_val,List.mem_replicate] at hy
    rw [hy.2]; exact hz

theorem emptyCopyRow_sums (chi : QM31Exact) : rowP chi emptyCopyRow=0 ∧ rowC chi emptyCopyRow=0 := by
  have h0 : absM31 aspis_core.field.M31.ZERO=0 := by simp [aspis_core.field.M31.ZERO,absM31]
  have e : ∀ j : Nat, j<2 → baseToQ (absM31 (Array.repeat 2#usize aspis_core.field.M31.ZERO)[j]!)=0 := by
    intro j hj
    simp only [Array.getElem!_Nat_eq,Array.repeat_val,show (2#usize).val=2 from rfl,List.getElem!_replicate,hj,↓reduceIte,h0]
    exact map_zero _
  unfold rowP rowC pairT emptyCopyRow
  simp only [e 0 (by omega),e 1 (by omega),copyHelperTerm_zero_weight,add_zero,and_self]

theorem copy_rows_v1_sums (platform : I1.PlatformWord64) (chi : QM31Exact) (trace : CTrace) (append : U64)
    (lambda : aspis_core.field.QM31) (rows : alloc.vec.Vec CLRow)
    (success : pool_v1_pair_forest_copy_rows_v1 trace append lambda=ok (.Ok rows)) :
    ∃ R, build_pool_v1_pair_forest_copy_registry_v1=ok (.Ok R) ∧ R.val.length=136 ∧
      CopyRowsPost chi trace append lambda R rows := by
  unfold pool_v1_pair_forest_copy_rows_v1 at success
  obtain ⟨rows0,hrows0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨r,hr,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cf,hcf,success⟩ := I1.bind_returns _ _ _ success
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at success
  | Ok R =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    simp only at success
    obtain ⟨⟨rows1,failure⟩,hloop,success⟩ := I1.bind_returns _ _ _ success
    cases failure with
    | some e => simp at success
    | none =>
      have hrr : rows1=rows := by
        simp at success
        exact success
      subst hrr
      have hlenR := I2.registry_success_length12 R hr
      refine ⟨R,hr,hlenR,?_⟩
      obtain ⟨v,hv,vals,vlen⟩ := I2.spec_return7 _ _
        (alloc.vec.from_elem_spec aspis_statement.logup.CopyLogUpRow.Insts.CoreCloneClone emptyCopyRow 1024#usize rfl)
      have hv0 : v=rows0 := Result.ok_injective (hv.symm.trans hrows0)
      subst hv0
      unfold pool_v1_pair_forest_copy_rows_v1_loop at hloop
      have post := I1.loop_return_invariant
        (fun p : alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1 × Usize =>
          pool_v1_pair_forest_copy_rows_v1_loop.body trace append lambda R p.1 p.2.1 p.2.2)
        (CopyLoopInv chi trace append lambda R)
        (fun y : alloc.vec.Vec CLRow × Option PoolV1PairTraceErrorV1 => y.2=none → CopyRowsPost chi trace append lambda R y.1)
        (fun x hx y hy => by
          have h := copy_rows_body_step platform chi trace append lambda R (by omega) x.1 x.2.1 x.2.2 hx y hy
          cases y with
          | cont a => exact h
          | done b => exact h)
        (v,none,0#usize) ?_ _ hloop
      · exact post rfl
      · refine ⟨by simp,fun _ => ⟨by simpa using vlen,?_,?_⟩⟩
        · intro r hr
          rw [vals] at hr
          simp only [List.mem_replicate] at hr
          rw [hr.2]; exact emptyCopyRow_canon
        · intro r hr
          have h1024 : (1024#usize).val=1024 := rfl
          have hrv : v.val[r]! = emptyCopyRow := by
            rw [vals,h1024]
            simp only [List.getElem!_replicate,hr,↓reduceIte]
          change rowP chi v.val[r]! = regP chi trace append lambda R.val 0 r ∧
            rowC chi v.val[r]! = regC chi trace append lambda R.val 0 r
          rw [hrv,regP_zero,regC_zero]
          exact emptyCopyRow_sums chi

#print axioms emptyCopyRow_canon
#print axioms emptyCopyRow_sums
#print axioms copy_rows_v1_sums
end I3
