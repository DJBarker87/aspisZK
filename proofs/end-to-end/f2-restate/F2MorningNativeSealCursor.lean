import F2MorningStoppedEntropy
import F2MorningSealRefusals

/-! Chronological fill requests in the typed native sealing interface.
A model cell contains a result for each possible request width. Each
step only reads the result at the one width it actually requests. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas.Std HonestCall AspisE2E.F2Night
open ManySpend.PublicSampler ManySpend.FiniteLaw AspisE2E.F2Keyed
open PTOP.T1AssemblyPivot (indicator)

abbrev RawFillCell := (width : Nat) → Option (ExactBytes width)

def reachedFillReceipt (entry : Nat × RawFillCell) :
    Σ width : Nat, Option (ExactBytes width) :=
  ⟨entry.1, entry.2 entry.1⟩

def nativeChangeFillProgram (p : NoteSealPrimitives) (recipient : Option RecipientCipher)
    (change : NoteSealInput) (key : ExactBytes 32) :
    Program Nat RawFillCell (Except SealFailure DeliveryPayload) :=
  .ask 24 fun cell => .done ((sealChangePayload p change key (cell 24)).map
    fun payload => (recipient, payload))

def nativeSealFillProgram (p : NoteSealPrimitives)
    (recipient : Option (NoteSealInput × ExactBytes 1216)) (change : NoteSealInput)
    (key : ExactBytes 32) : Program Nat RawFillCell (Except SealFailure DeliveryPayload) :=
  match recipient with
  | none => nativeChangeFillProgram p none change key
  | some (input, pk) =>
    .ask 64 fun cell =>
      match sealRecipientPrimitives p input pk (cell 64) with
      | .error err => .done (.error err)
      | .ok cipher => nativeChangeFillProgram p (some cipher) change key

theorem nativeSealFill_recipient_refusal (p : NoteSealPrimitives)
    (input change : NoteSealInput) (pk : ExactBytes 1216) (key : ExactBytes 32)
    (cell : RawFillCell) (suffix : List RawFillCell) (fuel : Nat)
    (err : SealFailure) (h : sealRecipientPrimitives p input pk (cell 64) = .error err) :
    runEntropyCursor (fuel + 1) (nativeSealFillProgram p (some (input, pk)) change key)
      (cell :: suffix) = ((some (.error err), [(64, cell)]), suffix) := by
  simp only [nativeSealFillProgram, runEntropyCursor, h]

theorem nativeSealFill_transfer_changeEntropy_refusal (p : NoteSealPrimitives)
    (input change : NoteSealInput) (pk : ExactBytes 1216) (key : ExactBytes 32)
    (first second : RawFillCell) (suffix : List RawFillCell) (fuel : Nat)
    (cipher : RecipientCipher)
    (hRecipient : sealRecipientPrimitives p input pk (first 64) = .ok cipher)
    (hChange : second 24 = none) :
    runEntropyCursor (fuel + 2) (nativeSealFillProgram p (some (input, pk)) change key)
      (first :: second :: suffix) =
      ((some (.error .randomness), [(64, first), (24, second)]), suffix) := by
  simp only [nativeSealFillProgram, runEntropyCursor, hRecipient, nativeChangeFillProgram, hChange]
  rfl

theorem nativeSealFill_withdrawal_entropy_refusal (p : NoteSealPrimitives)
    (change : NoteSealInput) (key : ExactBytes 32) (cell : RawFillCell)
    (suffix : List RawFillCell) (fuel : Nat) (h : cell 24 = none) :
    runEntropyCursor (fuel + 1) (nativeSealFillProgram p none change key)
      (cell :: suffix) = ((some (.error .randomness), [(24, cell)]), suffix) := by
  simp only [nativeSealFillProgram, nativeChangeFillProgram, runEntropyCursor, h]
  rfl

/-- The stopped receipt uses only the request results. The first look at
the next raw coordinate occurs after all logged attempts, including a
failed change fill on a transfer. -/
theorem nativeSealFill_transfer_changeEntropy_shift (p : NoteSealPrimitives)
    (input change : NoteSealInput) (pk : ExactBytes 1216) (key : ExactBytes 32)
    (first second : RawFillCell) (suffix : List RawFillCell) (fuel : Nat)
    (cipher : RecipientCipher)
    (hRecipient : sealRecipientPrimitives p input pk (first 64) = .ok cipher)
    (hChange : second 24 = none) :
    let full := first :: second :: suffix
    let stop := runEntropyCursor (fuel + 2) (nativeSealFillProgram p (some (input, pk)) change key) full
    stop.1.2.map reachedFillReceipt = [⟨64, first 64⟩, ⟨24, none⟩] ∧
      stop.2 = full.drop 2 := by
  dsimp only
  rw [nativeSealFill_transfer_changeEntropy_refusal p input change pk key first second suffix
    fuel cipher hRecipient hChange]
  constructor
  · simp [reachedFillReceipt, hChange]
  · rfl

/-- The actual reached widths and a failed change fill can be observed
without selecting on the untouched suffix of an initial product tape. -/
theorem nativeSealFill_transfer_failedChange_suffix_mass (fill : Law RawFillCell)
    (p : NoteSealPrimitives) (input change : NoteSealInput) (pk : ExactBytes 1216)
    (key : ExactBytes 32) (m : Nat) (suffixEvent : List RawFillCell → Prop) :
    let program := nativeSealFillProgram p (some (input, pk)) change key
    let failedChange := fun receipt : EntropyReceipt RawFillCell (Except SealFailure DeliveryPayload) =>
      receipt.1 = some (.error .randomness) ∧
        (receipt.2.map reachedFillReceipt).length = 2
    (tapeLaw fill (2 + m)).mass (fun raw =>
      let execution := runEntropyCursor 2 program (List.ofFn raw)
      failedChange execution.1 ∧ suffixEvent (execution.2.take m)) =
      (tapeLaw fill 2).mass (fun raw => failedChange (runEntropyCursor 2 program (List.ofFn raw)).1) *
        (tapeLaw fill m).mass (fun raw => suffixEvent (List.ofFn raw)) := by
  intro program failedChange
  exact stoppedEntropy_event_factors fill 2 m program failedChange suffixEvent

def actualChangeFillFailed (receipt : EntropyReceipt RawFillCell (Except SealFailure DeliveryPayload)) :
    Prop :=
  ∃ first second, receipt.2 = [(64, first), (24, second)] ∧ second 24 = none

theorem nativeSealFill_failedChange_iff (p : NoteSealPrimitives)
    (input change : NoteSealInput) (pk : ExactBytes 1216) (key : ExactBytes 32)
    (first second : RawFillCell) :
    actualChangeFillFailed ((runEntropyCursor 2 (nativeSealFillProgram p (some (input, pk)) change key)
      [first, second]).1) ↔
      (∃ ct, sealRecipientPrimitives p input pk (first 64) = .ok ct) ∧ second 24 = none := by
  cases h : sealRecipientPrimitives p input pk (first 64) with
  | error err =>
    simp [actualChangeFillFailed, nativeSealFillProgram, runEntropyCursor, h]
  | ok cipher =>
    simp [actualChangeFillFailed, nativeSealFillProgram, nativeChangeFillProgram, runEntropyCursor, h]

private theorem expectation_product_indicator {S : Type} (L : Law S) (Q : S → Prop) (P : Prop) :
    expectation L (fun s => indicator (P ∧ Q s)) =
      expectation L (fun s => indicator (Q s)) * indicator P := by
  by_cases hP : P
  · rw [show indicator P = 1 from by simp [indicator, hP], mul_one]
    congr 1
    funext s
    by_cases hs : Q s <;> simp [indicator, hP, hs]
  · simp only [indicator, hP, false_and, ite_false, expectation_const, mul_zero]

/-- Probability of a reached change fill failing is the recipient
readiness mass times the change failure mass under the initial two-cell
reference product. Each probability retains the OS failure result. -/
theorem nativeSealFill_failedChange_mass (fill : Law RawFillCell) (p : NoteSealPrimitives)
    (input change : NoteSealInput) (pk : ExactBytes 1216) (key : ExactBytes 32) :
    (tapeLaw fill 2).mass (fun raw =>
      actualChangeFillFailed ((runEntropyCursor 2
        (nativeSealFillProgram p (some (input, pk)) change key) (List.ofFn raw)).1)) =
      fill.mass (fun first => ∃ ct, sealRecipientPrimitives p input pk (first 64) = .ok ct) *
        fill.mass (fun second => second 24 = none) := by
  simp only [mass_expectation, tapeLaw, expectation_bind, expectation_push, expectation_point,
    List.ofFn_succ, List.ofFn_zero, Fin.cons_zero, Fin.cons_succ, nativeSealFill_failedChange_iff]
  simp_rw [expectation_product_indicator, expectation_smul]
  ac_rfl

theorem nativeSealFill_failedChange_raw_bound (fill : Law RawFillCell)
    (actual : Law (Fin 2 → RawFillCell)) (error : ℚ) (p : NoteSealPrimitives)
    (input change : NoteSealInput) (pk : ExactBytes 1216) (key : ExactBytes 32)
    (hRaw : ∀ event, actual.mass event ≤ (tapeLaw fill 2).mass event + error) :
    actual.mass (fun raw => actualChangeFillFailed ((runEntropyCursor 2
      (nativeSealFillProgram p (some (input, pk)) change key) (List.ofFn raw)).1)) ≤
      fill.mass (fun first => ∃ ct, sealRecipientPrimitives p input pk (first 64) = .ok ct) *
        fill.mass (fun second => second 24 = none) + error := by
  rw [← nativeSealFill_failedChange_mass fill p input change pk key]
  apply hRaw

#print axioms nativeSealFill_recipient_refusal
#print axioms nativeSealFill_transfer_changeEntropy_refusal
#print axioms nativeSealFill_withdrawal_entropy_refusal
#print axioms nativeSealFill_transfer_changeEntropy_shift
#print axioms nativeSealFill_transfer_failedChange_suffix_mass
#print axioms nativeSealFill_failedChange_iff
#print axioms nativeSealFill_failedChange_mass
#print axioms nativeSealFill_failedChange_raw_bound
end AspisE2E.F2Morning
