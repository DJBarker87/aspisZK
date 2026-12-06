import ValidJoin49at
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open I2
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
/-- Rational cancellation for the mathematical literal table. ADDED table
and enabled pairing are supplied by literal_table49 and literal_pairing49. -/
theorem rational_balance_literal49 (platform : I1.PlatformWord64)
    (c : I1.Compilation) (R : alloc.vec.Vec CLink)
    (added_table49 : LiteralTable49 R)
    (added_pairing49 : ∀ l ∈ R.val, ∀ weight,
      copy_weight l.weight c.public_statement.live_snapshot.next_pair_index c.trace.variant = ok weight →
      weight ≠ aspis_core.field.M31.ZERO → LinkEqual c.trace l)
    (lambda : aspis_core.field.QM31) (chi : QM31Exact) :
    (∑ r ∈ Finset.range 1024,
        (regP chi c.trace c.public_statement.live_snapshot.next_pair_index lambda R.val 136 r -
         regC chi c.trace c.public_statement.live_snapshot.next_pair_index lambda R.val 136 r)) = 0 := by
  have hlen := added_table49.1
  have hbd : ∀ l ∈ R.val, l.producer.row.val < 1024 ∧ l.consumer.row.val < 1024 := by
    intro l hl
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hl
    obtain ⟨s,link,e,hsk,hrk,hek,hi,hrows,hok,hm⟩ := added_table49.2 j (by omega)
    have heq : link = l := by
      rw [List.getElem?_eq_getElem hj,he] at hrk
      exact (Option.some.inj hrk).symm
    subst link
    have hb := forest_rows_ok25 s (List.mem_of_getElem? hsk)
    exact ⟨by rw [hrows.1]; exact hb.1,by rw [hrows.2]; exact hb.2.1⟩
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
  exact link_terms_cancel25 chi c.trace _ lambda _ (added_pairing49 _ (List.getElem_mem hj'))


#print axioms rational_balance_literal49
end I3
