import F2MorningNativeSealCursor
import F2MorningEntropyCampaign
import AspisRRRealCoupling
import AspisRRRealHidden

/-! Source-local transfer failure propagated across a history-dependent
bounded preparation campaign, with one initial-law comparison error. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall AspisE2E.F2Night

theorem transferEntropyCampaign_failedChange_bound
    (fill : Law RawFillCell) (p : NoteSealPrimitives)
    (controller : EntropyController RawFillCell (Except SealFailure DeliveryPayload))
    (n : Nat) (history : List (EntropyReceipt RawFillCell (Except SealFailure DeliveryPayload)))
    (actual : Law (Fin (entropyCampaignHorizon 2 n) → RawFillCell)) (error : ℚ)
    (hRaw : ∀ test, actual.mass test ≤
      (ManySpend.PublicSampler.tapeLaw fill (entropyCampaignHorizon 2 n)).mass test + error)
    (hTransfer : ∀ prev program, controller prev = some program →
      ∃ input pk change key, program = nativeSealFillProgram p (some (input, pk)) change key) :
    actual.mass (fun raw => ∃ r ∈ (runEntropyCampaign 2 controller n history (List.ofFn raw)).1,
      actualChangeFillFailed r) ≤
      (n : ℚ) * fill.mass (fun cell => cell 24 = none) + error := by
  have hβ := AspisRR.RealHidden.mass_nonneg fill (fun cell => cell 24 = none)
  apply entropyCampaign_raw_hit_le fill 2 controller n history actual error _
    actualChangeFillFailed hβ hRaw
  intro prev program hProgram
  obtain ⟨input, pk, change, key, rfl⟩ := hTransfer prev program hProgram
  rw [nativeSealFill_failedChange_mass]
  exact mul_le_of_le_one_left hβ (AspisRR.RealCoupling.mass_le_one fill _)

#print axioms transferEntropyCampaign_failedChange_bound
end AspisE2E.F2Morning
