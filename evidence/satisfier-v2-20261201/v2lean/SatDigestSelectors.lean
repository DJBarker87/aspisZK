import SatCloseFactsA

/-! Pair-index selectors for the real payment. Its index is 9: only levels 0
and 3 use the occupied frontier; the trailing-ones carry stops at 1. All word
arithmetic is reduced through the named scalar/bit lemmas, not the compiler. -/
noncomputable section
namespace PTOP.Satisfier.Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31 I3
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

theorem payment_index_bits (n m : Nat) (hn : n = 9) (hm : m < 20) :
    (n / 2 ^ m) % 2 = 0 ↔ m ≠ 0 ∧ m ≠ 3 := by
  subst n
  interval_cases m <;> norm_num

theorem sp_index : PTOP.Satisfier.Payment.semanticPublic.transition.live_snapshot.next_pair_index = 9#u64 := rfl

theorem empty_choice_iff (m : Nat) (hm : m < 20) :
    digestEmptyChoice PTOP.Satisfier.Payment.semanticPublic.transition.live_snapshot m ↔
      m ≠ 0 ∧ m ≠ 3 := by
  have hb : (U64.wrapping_shr
      PTOP.Satisfier.Payment.semanticPublic.transition.live_snapshot.next_pair_index
      (digestShiftWord m) &&& 1#u64).val = I2.bit30 9 m := by
    rw [I2.u64_bit_val30 _ _ (by rw [digest_shift_word m (by omega)]; omega),
      sp_index, digest_shift_word m (by omega)]
    rfl
  have he : digestEmptyChoice PTOP.Satisfier.Payment.semanticPublic.transition.live_snapshot m ↔
      I2.bit30 9 m = 0 := by
    constructor
    · intro h
      have hv := congrArg UScalar.val h
      rw [hb] at hv
      exact hv
    · intro h
      apply UScalar.eq_of_val_eq
      rw [hb]
      exact h
  exact he.trans (payment_index_bits 9 m rfl hm)

/-- Finding: the old fixture lemma asserting every level chooses empty is
false at this payment, already at level 0. The headline does not assume it. -/
theorem stale_empty_choice_false :
    ¬ digestEmptyChoice PTOP.Satisfier.Payment.semanticPublic.transition.live_snapshot 0 := by
  intro h
  exact ((empty_choice_iff 0 (by decide)).mp h).1 rfl

theorem carry_one (platform : I1.PlatformWord64) :
    (digestCarryWord PTOP.Satisfier.Payment.semanticPublic.transition.live_snapshot.next_pair_index).val = 1 := by
  rw [sp_index]
  obtain ⟨t, ht, hs⟩ := I2.bounded_append_carry_ok30 platform 9#u64
  rw [digest_carry_word_eq 9#u64 t ht]
  have h1 : I2.Stop30 (9#u64 : U64).val 0 1 := by
    refine ⟨by decide, by decide, ?_, Or.inr ?_⟩
    · intro j hj hj1
      have hj0 : j = 0 := by omega
      subst j
      decide
    · decide
  exact I2.stop_unique30 hs h1

#print axioms payment_index_bits
#print axioms empty_choice_iff
#print axioms stale_empty_choice_false
#print axioms carry_one
end PTOP.Satisfier.Close
end
