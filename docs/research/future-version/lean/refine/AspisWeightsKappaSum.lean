import AspisPreparedSum

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisWideTower AspisRefine.Relation
open scoped BigOperators
noncomputable section

/-- Canonical accumulator and seven canonical products: all arithmetic preconditions
are propagated by the counted source loop. -/
theorem weights_kappa_loop_refines
    (k parts : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (hk : ∀ j, CanonE (arrayAt k j)) (hp : ∀ j, CanonE (arrayAt parts j))
    (n : Nat) (i : Usize) (hi : i.val+n = 7)
    (claim : aspis_core.field.wide_exact.WideExact) (hc : CanonE claim) :
    ∃ z, weights.kappa_sum_loop {start := i, «end» := 7#usize} parts k claim = .ok z ∧
      CanonE z ∧ absE z = absE claim + sumTail (fun j =>
        absE (arrayAtNat k aspis_core.field.wide_exact.WideExact.ZERO j) *
        absE (arrayAtNat parts aspis_core.field.wide_exact.WideExact.ZERO j)) n i.val := by
  induction n generalizing i claim with
  | zero =>
    refine ⟨claim,?_,hc,by simp [sumTail]⟩
    have hn := usize_range_next_ge i 7#usize (by scalar_tac)
    unfold weights.kappa_sum_loop
    rw [loop]
    simp [weights.kappa_sum_loop.body,hn]
  | succ n ih =>
    have hil : i.val < (7#usize).val := by scalar_tac
    have hin := small_increment i (by scalar_tac)
    have hn := small_range_next i 7#usize hil (by scalar_tac)
    obtain ⟨p,hp',cp,ep⟩ := wide_mul_refines (arrayAt k ⟨i.val,hil⟩)
      (arrayAt parts ⟨i.val,hil⟩) (hk _) (hp _)
    obtain ⟨s,hs,cs,es⟩ := wide_add_refines claim p hc cp
    obtain ⟨z,hz,cz,ez⟩ := ih (Usize.wrapping_add i 1#usize) (by omega) s cs
    refine ⟨z,?_,cz,?_⟩
    · unfold weights.kappa_sum_loop at hz ⊢
      rw [loop]
      simp only [weights.kappa_sum_loop.body,hn,bind_ok,uncurry,
        array_index_at parts i hil,array_index_at k i hil,hp',hs]
      simpa only [weights.kappa_sum_loop.body,bind_ok] using hz
    · rw [ez,es,ep,hin,sumTail]
      simp only [arrayAtNat,dif_pos hil]
      exact add_assoc _ _ _

/-- Canonical input powers and all seven multiply/add steps are discharged. -/
theorem weights_kappa_sum_refines
    (kappa : aspis_core.field.wide_exact.WideExact) (hc : CanonE kappa)
    (parts : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (hp : ∀ j, CanonE (arrayAt parts j)) :
    ∃ z, weights.kappa_sum kappa parts = .ok z ∧ CanonE z ∧
      absE z = ∑ j : Fin 7, absE kappa ^ j.val * absE (arrayAt parts j) := by
  obtain ⟨k,hk,ck⟩ := powers_refines 7#usize (by scalar_tac) kappa hc
  obtain ⟨z,hz,cz,ez⟩ := weights_kappa_loop_refines k parts (fun j => (ck j).1) hp
    7 0#usize (by scalar_tac) aspis_core.field.wide_exact.WideExact.ZERO e_zero_canon
  refine ⟨z,?_,cz,?_⟩
  · simp only [weights.kappa_sum,hk,bind_ok,hz]
  · have es : absE z = ∑ j : Fin 7, absE (arrayAt k j) * absE (arrayAt parts j) := by
      rw [ez,absE_zero,zero_add]
      simp [sumTail,arrayAtNat,Fin.sum_univ_succ,add_assoc]
      rfl
    rw [es]
    apply Finset.sum_congr rfl
    intro j _
    rw [(ck j).2]

#print axioms weights_kappa_loop_refines
#print axioms weights_kappa_sum_refines
end
end AspisRefine
