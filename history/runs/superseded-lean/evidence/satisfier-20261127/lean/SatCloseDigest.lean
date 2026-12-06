import SatCloseFactsA

/-! Route C digest cells at the auxiliary payment bank: every digest the packed
public-digest constraints read equals the corresponding semanticPublic array
(walk rows with the node-compression tweak on the last word). The empty-choice
and carry selectors are evaluated symbolically at next_pair_index = 0. -/
noncomputable section
namespace PTOP.Satisfier.Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open I3
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

theorem digest_plain (row start : Nat) (expected : Std.Array aspis_core.field.M31 8#usize)
    (hs : start + 8 ≤ 16) (hr : row < 1024)
    (h : ∀ k, k < 8 → cell (start + k) row = (expected[k]!).val) :
    BankDigest27 bankCompilation row start expected false := by
  intro k hk
  unfold digestExpectedField
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  congr 1
  change ((I2.bankWord9 bankCompilation (start + k) row).val : M31Exact) = ((expected[k]!).val : M31Exact)
  rw [val_bank _ _ (by omega) hr, h k hk]

theorem digest_tweak (row start : Nat) (expected : Std.Array aspis_core.field.M31 8#usize)
    (hs : start + 8 ≤ 16) (hr : row < 1024)
    (h : ∀ k, k < 8 → cell (start + k) row = if k = 7 then
      ((expected[k]!).val + aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val) % P
      else (expected[k]!).val) :
    BankDigest27 bankCompilation row start expected true := by
  intro k hk
  unfold digestExpectedField
  congr 1
  change ((I2.bankWord9 bankCompilation (start + k) row).val : M31Exact) = _
  rw [val_bank _ _ (by omega) hr, h k hk]
  by_cases h7 : k = 7
  · subst h7
    simp only [↓reduceIte, true_and]
    rw [ZMod.natCast_mod]
    push_cast
    rfl
  · have hn : ¬ (k + 1 = 8) := by omega
    simp only [h7, hn, ↓reduceIte, and_false]
    rfl

theorem sp_index : PTOP.Satisfier.Payment.semanticPublic.transition.live_snapshot.next_pair_index = 0#u64 := rfl

theorem empty_choice (m : Nat) :
    digestEmptyChoice PTOP.Satisfier.Payment.semanticPublic.transition.live_snapshot m := by
  unfold digestEmptyChoice
  rw [sp_index]
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  have hz : (U64.wrapping_shr 0#u64 (digestShiftWord m)).val = 0 := by
    change ((0#u64 : U64).bv.ushiftRight ((digestShiftWord m).val % 64)).toNat = 0
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight]
    have h0 : (0#u64 : U64).bv.toNat = 0 := by first | rfl | decide
    rw [h0, Nat.zero_shiftRight]
  rw [hz]
  rfl

theorem carry_zero (platform : I1.PlatformWord64) :
    (digestCarryWord PTOP.Satisfier.Payment.semanticPublic.transition.live_snapshot.next_pair_index).val = 0 := by
  rw [sp_index]
  obtain ⟨t, ht, hs⟩ := I2.bounded_append_carry_ok30 platform 0#u64
  rw [digest_carry_word_eq 0#u64 t ht]
  have h0 : I2.Stop30 (0#u64 : U64).val 0 0 := by
    refine ⟨le_refl 0, by decide, fun j h1 h2 => absurd h2 (by omega), Or.inr ?_⟩
    decide
  exact (I2.stop_unique30 hs h0)

/-- The concrete digest checks, one bounded kernel pass each. -/
theorem digests_nat :
    (∀ k, k < 8 → cell k 907 = (PTOP.Satisfier.Payment.semanticPublic.anchor[k]!).val) ∧
    (∀ k, k < 8 → cell k 427 = (PTOP.Satisfier.Payment.semanticPublic.nullifier[k]!).val) ∧
    (∀ k, k < 8 → cell k 475 = (PTOP.Satisfier.Payment.spRecipient[k]!).val) ∧
    (∀ k, k < 8 → cell k 523 = (PTOP.Satisfier.Payment.semanticPublic.change[k]!).val) ∧
    (∀ k, k < 8 → cell k 859 =
      (PTOP.Satisfier.Payment.semanticPublic.transition.candidate_afterstate.next_root[k]!).val) ∧
    (∀ k, k < 8 → cell k ((33 + 0) * 16 + 11) =
      ((PTOP.Satisfier.Payment.semanticPublic.transition.candidate_afterstate.next_frontier[0]!)[k]!).val) := by
  decide +kernel
#print axioms digests_nat

theorem walk_nat : ∀ m, m < 20 → ∀ k, k < 8 → cell (8 + k) ((34 + m) * 16) = if k = 7 then
    (((publicEmptyTable[m]!)[k]!).val + aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val) % P
    else ((publicEmptyTable[m]!)[k]!).val := by
  decide +kernel
#print axioms walk_nat

theorem digest_fact (platform : I1.PlatformWord64) :
    DigestCells27 bankCompilation PTOP.Satisfier.Payment.semanticPublic := by
  obtain ⟨da, dn, dr, dc, dt, df⟩ := digests_nat
  refine ⟨digest_plain 907 0 _ (by decide) (by decide) (fun k hk => by simpa using da k hk),
    digest_plain 427 0 _ (by decide) (by decide) (fun k hk => by simpa using dn k hk), ?_,
    digest_plain 523 0 _ (by decide) (by decide) (fun k hk => by simpa using dc k hk),
    fun m hm _ => digest_tweak _ 8 _ (by decide) (by omega) (walk_nat m hm),
    fun m hm hne => absurd (empty_choice m) hne,
    digest_plain 859 0 _ (by decide) (by decide) (fun k hk => by simpa using dt k hk), ?_⟩
  · intro a ha
    have hr : PTOP.Satisfier.Payment.semanticPublic.recipient = some PTOP.Satisfier.Payment.spRecipient := rfl
    rw [hr] at ha
    cases ha
    exact digest_plain 475 0 _ (by decide) (by decide) (fun k hk => by simpa using dr k hk)
  · intro k hk _
    rw [carry_zero platform] at hk
    subst hk
    exact digest_plain _ 0 _ (by decide) (by decide) (fun j hj => by simpa using df j hj)

#print axioms empty_choice
#print axioms carry_zero
#print axioms digest_fact
end PTOP.Satisfier.Close
end
