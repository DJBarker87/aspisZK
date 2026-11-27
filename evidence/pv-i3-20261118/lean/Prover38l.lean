import Reach38k
import Apply38d
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_prover.state_only_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-- The prover-level helper-total test (`h1_total_balanced`, `Err Semantic`) in `prove_masked_with_attempt`: for built columns
of canonical shape with `LaneSums31`, the total of column 26 is `Some ZERO` and the emitted `is_some_zero` returns `true`. -/
theorem prover_helper_sum_site38 (row : StdOptionEqQM31) (platform : I1.PlatformWord64) (columns : QColumns)
    (hshape : ColumnShape columns) (hls : LaneSums31 columns)
    (v1 : alloc.vec.Vec aspis_core.field.QM31) (hv1 : Array.index_usize columns 26#usize = ok v1)
    (o : Option aspis_core.field.QM31)
    (ho : aspis_statement.state_only_semantic.state_only_copy_helper_sum (alloc.vec.Vec.deref v1) = ok o)
    (b : Bool) (hb : prover.is_some_zero o = ok b) : b = true := by
  have e0 := I2.index_read columns 26#usize v1 hv1
  have h29 : columns.val.length = 29 := by simpa using columns.property
  have e : v1 = columns[26]! := e0
  have hmem : v1 ∈ columns.val := by
    rw [e, Array.getElem!_Nat_eq, getElem!_pos _ 26 (by omega)]
    exact List.getElem_mem _
  obtain ⟨hl, hcanv⟩ := hshape v1 hmem
  have hder : (alloc.vec.Vec.deref v1).val = v1.val := by
    exact vec_deref_val v1
  have hl' : (alloc.vec.Vec.deref v1).val.length = 1024 := by
    rw [hder]; simpa [alloc.vec.Vec.length] using hl
  have hsum : ∑ r ∈ Finset.range 1024, absQM31 (alloc.vec.Vec.deref v1).val[r]! = 0 := by
    rw [hder]
    have h0 := hls.1
    unfold colCell23 at h0
    rw [← e] at h0
    convert h0 using 5
    exact qm31_inhabited_coherent
  have ho' := helper_sum_site34 platform (alloc.vec.Vec.deref v1) (fun x hx => hcanv x (by rw [hder] at hx; exact hx)) hl' hsum o ho
  subst ho'
  unfold prover.is_some_zero at hb
  simp only at hb
  have hz : aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO = ok true :=
    qm31_is_zero_zero38
  rw [hz] at hb
  exact (Result.ok_injective hb).symm

#print axioms prover_helper_sum_site38
end I3
