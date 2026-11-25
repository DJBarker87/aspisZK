import CompilerRowCopyPlace22
import I3ResultValue
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Pointwise effect of one endpoint placement on every row's two side sums. -/
def EndpointEffect (chi : QM31Exact) (rows rows1 : Slice CLRow) (row : Nat) (producer : Bool) (t : QM31Exact) : Prop :=
  rows1.val.length=rows.val.length ∧ ∀ r, r<rows.val.length →
    rowP chi rows1.val[r]! = rowP chi rows.val[r]!+(if producer=true ∧ r=row then t else 0) ∧
    rowC chi rows1.val[r]! = rowC chi rows.val[r]!+(if producer=false ∧ r=row then t else 0)

theorem place_endpoint_effect (chi : QM31Exact) (rows rows1 : Slice CLRow)
    (trace : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestTraceV1)
    (tag : aspis_core.field.M31) (tuple : aspis_statement.pool_v1.pair_trace.PoolV1PairCopyTupleV1)
    (producer : Bool) (weight : aspis_core.field.M31) (lambda : aspis_core.field.QM31)
    (hr : ∀ r ∈ rows.val, RowCanon r) (cw : CanonM31 weight)
    (success : aspis_statement.pool_v1.pair_forest_trace.place_copy_endpoint rows trace tag tuple producer weight lambda=
      ok (.Ok (),rows1)) :
    (∀ r ∈ rows1.val, RowCanon r) ∧
    EndpointEffect chi rows rows1 tuple.row.val producer
      (copyHelperTerm chi (absQM31 (successfulValue (linkCompressRes trace tag tuple lambda))) (baseToQ (absM31 weight))) := by
  obtain ⟨c,hc,hlen,hbd,hcan,hframe,hp,hcn⟩ := place_endpoint_spec chi rows rows1 trace tag tuple producer weight lambda hr cw success
  rw [successfulValue_eq _ c hc]
  refine ⟨hcan,hlen,?_⟩
  intro r hr'
  by_cases hrr : r=tuple.row.val
  · subst hrr
    cases producer
    · obtain ⟨h1,h2⟩ := hcn rfl
      constructor
      · rw [h2]; simp
      · rw [h1]; simp
    · obtain ⟨h1,h2⟩ := hp rfl
      constructor
      · rw [h1]; simp
      · rw [h2]; simp
  · rw [hframe r hrr]
    simp only [hrr,and_false,ite_false,add_zero,and_self,true_and]

theorem place_link_spec (chi : QM31Exact) (rows rows1 : Slice CLRow)
    (trace : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestTraceV1)
    (link : aspis_statement.pool_v1.pair_trace.PoolV1PairCopyLinkV1)
    (weight : aspis_core.field.M31) (lambda : aspis_core.field.QM31)
    (hr : ∀ r ∈ rows.val, RowCanon r) (cw : CanonM31 weight)
    (success : aspis_statement.pool_v1.pair_forest_trace.place_copy_link rows trace link weight lambda=
      ok (.Ok (),rows1)) :
    (∀ r ∈ rows1.val, RowCanon r) ∧ rows1.val.length=rows.val.length ∧ ∀ r, r<rows.val.length →
      rowP chi rows1.val[r]! = rowP chi rows.val[r]!+
        (if link.producer.row.val=r then
          copyHelperTerm chi (absQM31 (successfulValue (linkCompressRes trace link.tag link.producer lambda))) (baseToQ (absM31 weight))
        else 0) ∧
      rowC chi rows1.val[r]! = rowC chi rows.val[r]!+
        (if link.consumer.row.val=r then
          copyHelperTerm chi (absQM31 (successfulValue (linkCompressRes trace link.tag link.consumer lambda))) (baseToQ (absM31 weight))
        else 0) := by
  unfold aspis_statement.pool_v1.pair_forest_trace.place_copy_link at success
  obtain ⟨⟨r1,rowsM⟩,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cf,hcf,success⟩ := I1.bind_returns _ _ _ success
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at success
  | Ok u =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    simp only at success
    obtain ⟨canM,effM⟩ := place_endpoint_effect chi rows rowsM _ link.tag link.producer true weight lambda hr cw h1
    obtain ⟨can1,eff1⟩ := place_endpoint_effect chi rowsM rows1 _ link.tag link.consumer false weight lambda canM cw success
    refine ⟨can1,eff1.1.trans effM.1,?_⟩
    intro r hrl
    have hrl' : r<rowsM.val.length := by rw [effM.1]; exact hrl
    obtain ⟨p0,c0⟩ := effM.2 r hrl
    obtain ⟨p1,c1⟩ := eff1.2 r hrl'
    rw [p1,c1,p0,c0]
    constructor
    · by_cases h : link.producer.row.val=r
      · simp [h]
      · have h' : r≠link.producer.row.val := fun e => h e.symm
        simp [h,h']
    · by_cases h : link.consumer.row.val=r
      · simp [h]
      · have h' : r≠link.consumer.row.val := fun e => h e.symm
        simp [h,h']

#print axioms place_endpoint_effect
#print axioms place_link_spec
end I3
