import ValidJoin45a

noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open I2
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- Pure registry rational-function balance. No successful helper build and
no pole exclusion is assumed: identical terms cancel even at totalized poles.
ADDED hpaired is a named registry pairing antecedent, not a new row. -/
theorem registry_rational_balance45 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents) (c : I1.Compilation)
    (added_paired45 : RegistryPaired c)
    (lambda : aspis_core.field.QM31) (chi : QM31Exact) :
    ∃ R : alloc.vec.Vec CLink,
      build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R) ∧
      (∑ r ∈ Finset.range 1024,
        (regP chi c.trace c.public_statement.live_snapshot.next_pair_index lambda R.val 136 r -
         regC chi c.trace c.public_statement.live_snapshot.next_pair_index lambda R.val 136 r)) = 0 := by
  obtain ⟨R, hR, hlen, hp⟩ := added_paired45
  refine ⟨R, hR, ?_⟩
  have hbd : ∀ l ∈ R.val, l.producer.row.val < 1024 ∧ l.consumer.row.val < 1024 := by
    intro l hl
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hl
    obtain ⟨s, hs, hpr, hcr⟩ := registry_rows31 platform contents R hR j (by omega) l
      (by rw [List.getElem?_eq_getElem hj, he])
    have hb := forest_rows_ok25 s hs
    exact ⟨by omega, by omega⟩
  rw [Finset.sum_sub_distrib]
  have sideP : ∑ r ∈ Finset.range 1024,
      regP chi c.trace c.public_statement.live_snapshot.next_pair_index lambda R.val 136 r =
      ∑ j ∈ Finset.range 136, match R.val[j]? with
        | some l => linkTP chi c.trace c.public_statement.live_snapshot.next_pair_index lambda l
        | none => 0 := by
    unfold regP
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < R.val.length := by rw [hlen]; exact Finset.mem_range.mp hj
    rw [List.getElem?_eq_getElem hj']
    have hb := (hbd _ (List.getElem_mem hj')).1
    simp only [Finset.sum_ite_eq, Finset.mem_range, hb, ↓reduceIte]
  have sideC : ∑ r ∈ Finset.range 1024,
      regC chi c.trace c.public_statement.live_snapshot.next_pair_index lambda R.val 136 r =
      ∑ j ∈ Finset.range 136, match R.val[j]? with
        | some l => linkTC chi c.trace c.public_statement.live_snapshot.next_pair_index lambda l
        | none => 0 := by
    unfold regC
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < R.val.length := by rw [hlen]; exact Finset.mem_range.mp hj
    rw [List.getElem?_eq_getElem hj']
    have hb := (hbd _ (List.getElem_mem hj')).2
    simp only [Finset.sum_ite_eq, Finset.mem_range, hb, ↓reduceIte]
  rw [sideP, sideC, sub_eq_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < R.val.length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getElem?_eq_getElem hj']
  exact link_terms_cancel25 chi c.trace _ lambda _ (hp _ (List.getElem_mem hj'))

#print axioms registry_rational_balance45
end I3
