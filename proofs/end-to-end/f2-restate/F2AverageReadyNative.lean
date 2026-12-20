import F2MorningTransferEntropyCampaign

/-! Exact two-cell success probabilities for both native sealing shapes.
Every primitive error and each possible failed fill is a refusal. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Native
open Classical F2Morning F2Night HonestCall ManySpend.PublicSampler ManySpend.FiniteLaw
open Aeneas.Std
open PTOP.T1AssemblyPivot (indicator)

abbrev Result := Except SealFailure DeliveryPayload
abbrev Receipt := EntropyReceipt RawFillCell Result
abbrev Control := EntropyController RawFillCell Result
abbrev Tape (n : Nat) := Fin (entropyCampaignHorizon 2 n) → RawFillCell

def success (r : Receipt) := ∃ out, r.1 = some (.ok out)
def clean (rs : List Receipt) : Prop := ∀ r ∈ rs, success r

variable (p : NoteSealPrimitives) (input change : NoteSealInput) (pk : ExactBytes 1216)
    (key : ExactBytes 32)

def recipientOK (x : RawFillCell) := ∃ ct, sealRecipientPrimitives p input pk (x 64) = .ok ct
def changeOK (x : RawFillCell) := ∃ ct, sealChangePayload p change key (x 24) = .ok ct

theorem transfer_ok (x y : RawFillCell) :
    success (runEntropyCursor 2 (nativeSealFillProgram p (some (input,pk)) change key) [x,y]).1 ↔
      recipientOK p input pk x ∧ changeOK p change key y := by
  cases hr : sealRecipientPrimitives p input pk (x 64) <;>
    cases hc : sealChangePayload p change key (y 24) <;>
    simp [success,recipientOK,changeOK,nativeSealFillProgram,nativeChangeFillProgram,
      runEntropyCursor,hr,hc,Except.map]

theorem withdrawal_ok (x y : RawFillCell) :
    success (runEntropyCursor 2 (nativeSealFillProgram p none change key) [x,y]).1 ↔
      changeOK p change key x := by
  cases hc : sealChangePayload p change key (x 24) <;>
    simp [success,changeOK,nativeSealFillProgram,nativeChangeFillProgram,runEntropyCursor,hc,Except.map]

theorem both (a b : Prop) : indicator (a ∧ b) = indicator a * indicator b := by
  by_cases ha : a <;> simp [ha,indicator]

variable (fill : Law RawFillCell)

theorem mul_right {X : Type} (L : Law X) (f : X → ℚ) (c : ℚ) :
    expectation L (fun x => f x * c) = expectation L f * c := by
  simp_rw [mul_comm _ c,expectation_smul]

theorem transfer_mass :
    (tapeLaw fill 2).mass (fun raw => success
      (runEntropyCursor 2 (nativeSealFillProgram p (some (input,pk)) change key) (List.ofFn raw)).1) =
      fill.mass (recipientOK p input pk) * fill.mass (changeOK p change key) := by
  simp only [mass_expectation,tapeLaw,expectation_bind,expectation_push,expectation_point,
    List.ofFn_succ,List.ofFn_zero,Fin.cons_zero,Fin.cons_succ,transfer_ok,both]
  simp_rw [expectation_smul]
  exact mul_right _ _ _

theorem withdrawal_mass :
    (tapeLaw fill 2).mass (fun raw => success
      (runEntropyCursor 2 (nativeSealFillProgram p none change key) (List.ofFn raw)).1) =
      fill.mass (changeOK p change key) := by
  simp only [mass_expectation,tapeLaw,expectation_bind,expectation_push,
    List.ofFn_succ,List.ofFn_zero,Fin.cons_zero,withdrawal_ok,expectation_const]

#print axioms transfer_ok
#print axioms withdrawal_ok
#print axioms both
#print axioms mul_right
#print axioms transfer_mass
#print axioms withdrawal_mass
end AspisE2E.F2Average.Native
