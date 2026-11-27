import AspisVaultPhysicalStatement4

/-! B preflight diagnostic, NOT a Layer 2 solvency proof or a joint satisfier.
A changing physical transfer requires two distinct values of the emitted opaque
key type. The interface declares that TYPE but does not prove its cardinality.
The singleton test is a logical diagnostic, not an assertion about real Pubkeys.
No emitted external FUNCTION is used in any statement or proof below. -/
noncomputable section
namespace AspisRefine.BorrowFix4
open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool.VaultCons

/-- Necessary subcase of the requested deposit/withdrawal witness. It has no
emitted function or computation-success hypothesis. Its existence is NOT proved. -/
def ChangingTransfer4 : Prop :=
  ∃ (src dst key : solana_pubkey.Pubkey) (n : Nat)
    (before after : account_write.AccountCopyV1),
    RawEffect3 (.transfer src dst n) key before after ∧
      vaultAmount1 after ≠ vaultAmount1 before

/-- Apply the old round-4 physical lemma; do not re-prove its byte accounting. -/
theorem changing_transfer_requires_distinct4
    (src dst key : solana_pubkey.Pubkey) (n : Nat)
    (before after : account_write.AccountCopyV1)
    (raw : RawEffect3 (.transfer src dst n) key before after)
    (changed : vaultAmount1 after ≠ vaultAmount1 before) : src ≠ dst := by
  intro equal
  subst dst
  exact changed (zero_movement_observation4 (.transfer src src n) key before after raw
    (by simp [movement3]) (by simp))

/-- Any unconditional satisfier of the named changing-transfer subcase must
in particular prove this carrier cardinality fact, not assume it as a binder. -/
theorem changing_witness_requires_two_keys4 (witness : ChangingTransfer4) :
    ∃ x y : solana_pubkey.Pubkey, x ≠ y := by
  obtain ⟨src,dst,key,n,b,a,raw,changed⟩ := witness
  exact ⟨src,dst,changing_transfer_requires_distinct4 src dst key n b a raw changed⟩

/-- Test the bare carrier's singleton interpretation. This hypothesis is a
DIAGNOSTIC test domain, never a premise of the requested positive theorem.
No assertion that the actual key type is singleton is made. -/
theorem singleton_carrier_stop4
    (singleton : ∀ x y : solana_pubkey.Pubkey, x = y) : ¬ ChangingTransfer4 := by
  intro witness
  obtain ⟨x,y,different⟩ := changing_witness_requires_two_keys4 witness
  exact different (singleton x y)

#print ChangingTransfer4
#print axioms ChangingTransfer4
#print axioms changing_transfer_requires_distinct4
#print axioms changing_witness_requires_two_keys4
#print axioms singleton_carrier_stop4
end AspisRefine.BorrowFix4
end
