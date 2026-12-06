import AspisPrivacyCertificate63_69ae

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate50P
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The fixed nonce classification discharges both PreAny cardinality
limits. The ADDED inputs only classify the supplied coordinate sets. -/
theorem nonce_partition_counts69 (NK NR : Finset CoinCoord50)
    (nonkey_added : ∀ cn ∈ NK, ¬nonceKey63 cn) (key_added : ∀ cn ∈ NR, nonceKey63 cn) :
    NK.card ≤ 264 ∧ NR.card ≤ 8 := by
  constructor
  · calc
      NK.card ≤ ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬nonceKey63 cn)).card := by
        apply Finset.card_le_card
        intro cn member_added
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonkey_added cn member_added⟩
      _ = 256 := nonNonce_card63
      _ ≤ 264 := by decide
  · calc
      NR.card ≤ ((Finset.univ : Finset CoinCoord50).filter nonceKey63).card := by
        apply Finset.card_le_card
        intro cn member_added
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,key_added cn member_added⟩
      _ = 8 := nonceKey_card63

#print axioms nonce_partition_counts69
end PTOP.AspisPrivacyCertificate62
