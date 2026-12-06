import AspisPreparedPowers
import R1JointFunctionalBinding

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisWideTower
open scoped BigOperators

def arrayAtNat {α : Type} {N : Usize} (a : Array α N) (fallback : α) (i : Nat) : α :=
  if h : i < N.val then arrayAt a ⟨i,h⟩ else fallback

def sumTail (f : Nat → WideExact) : Nat → Nat → WideExact
  | 0,_ => 0
  | n+1,i => f i + sumTail f n (i+1)

theorem small_range_next (i e : Usize) (hi : i.val < e.val) (he : e.val ≤ 29) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize {start := i, «end» := e} =
      .ok (some i,{start := Usize.wrapping_add i 1#usize, «end» := e}) := by
  obtain ⟨j,hj,h⟩ := usize_range_next_lt i e hi
  have hj' : j = Usize.wrapping_add i 1#usize :=
    UScalar.val_eq_imp _ _ (by rw [small_increment i (by omega)]; exact hj)
  simpa only [hj'] using h

/-- Canonical accumulator and seven canonical products: all arithmetic preconditions
are propagated by the counted source loop. -/
theorem prepared_sum_loop_refines
    (k parts : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (hk : ∀ j, CanonE (arrayAt k j)) (hp : ∀ j, CanonE (arrayAt parts j))
    (n : Nat) (i : Usize) (hi : i.val+n = 7)
    (claim : aspis_core.field.wide_exact.WideExact) (hc : CanonE claim) :
    ∃ z, verifier.prepared_claim_sum_loop {start := i, «end» := 7#usize} k parts claim = .ok z ∧
      CanonE z ∧ absE z = absE claim + sumTail (fun j =>
        absE (arrayAtNat k aspis_core.field.wide_exact.WideExact.ZERO j) *
        absE (arrayAtNat parts aspis_core.field.wide_exact.WideExact.ZERO j)) n i.val := by
  induction n generalizing i claim with
  | zero =>
    refine ⟨claim,?_,hc,by simp [sumTail]⟩
    have hn := usize_range_next_ge i 7#usize (by scalar_tac)
    unfold verifier.prepared_claim_sum_loop
    rw [loop]
    simp [verifier.prepared_claim_sum_loop.body,hn]
  | succ n ih =>
    have hil : i.val < (7#usize).val := by scalar_tac
    have hin := small_increment i (by scalar_tac)
    have hn := small_range_next i 7#usize hil (by scalar_tac)
    obtain ⟨p,hp',cp,ep⟩ := wide_mul_refines (arrayAt k ⟨i.val,hil⟩)
      (arrayAt parts ⟨i.val,hil⟩) (hk _) (hp _)
    obtain ⟨s,hs,cs,es⟩ := wide_add_refines claim p hc cp
    obtain ⟨z,hz,cz,ez⟩ := ih (Usize.wrapping_add i 1#usize) (by omega) s cs
    refine ⟨z,?_,cz,?_⟩
    · unfold verifier.prepared_claim_sum_loop at hz ⊢
      rw [loop]
      simp only [verifier.prepared_claim_sum_loop.body,hn,bind_ok,uncurry,
        array_index_at parts i hil,array_index_at k i hil,trace.value,hp',hs]
      simpa only [verifier.prepared_claim_sum_loop.body,trace.value,bind_ok] using hz
    · rw [ez,es,ep,hin,sumTail]
      simp only [arrayAtNat,dif_pos hil]
      exact add_assoc _ _ _

/-- The literal split-form prepared_claim_sum returns the model weighted sum. -/
theorem prepared_claim_sum_refines
    (k parts : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (hk : ∀ j, CanonE (arrayAt k j)) (hp : ∀ j, CanonE (arrayAt parts j)) :
    ∃ z, verifier.prepared_claim_sum k parts = .ok z ∧ CanonE z ∧
      absE z = ∑ j : Fin 7, absE (arrayAt k j) * absE (arrayAt parts j) := by
  obtain ⟨z,hz,cz,ez⟩ := prepared_sum_loop_refines k parts hk hp 7 0#usize (by scalar_tac)
    aspis_core.field.wide_exact.WideExact.ZERO e_zero_canon
  refine ⟨z,?_,cz,?_⟩
  · simp [verifier.prepared_claim_sum,hz,trace.value]
  · rw [ez,absE_zero,zero_add]
    simp [sumTail,arrayAtNat,Fin.sum_univ_succ,add_assoc]
    rfl

#print axioms small_range_next
#print axioms prepared_sum_loop_refines
#print axioms prepared_claim_sum_refines
end AspisRefine.Relation
