import F2MorningSeededIdentity
import F2NightWordMask
import M31RejectFiber

/-! One native sample_m31 iteration. A failed entropy call aborts,
whereas the two rejected raw words take the retry branch. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning

open Classical HonestCall ManySpend.FiniteLaw
open M31AcceptFiber M31RetryOutputFiber
open AspisE2E.F2Night (decodeWord32 decodeWord32_eq)

attribute [local irreducible] Finset.univ

inductive NativeWordResult where
  | entropyError
  | reject
  | accepted (value : Value)

def nativeWordDecode : Option Word → NativeWordResult
  | none => .entropyError
  | some w => match decodeWord32 w with
    | none => .reject
    | some r => .accepted r

def returnedWordEvent (P : Word → Prop) : Option Word → Prop
  | none => False
  | some w => P w

theorem nativeWord_errorMass (fill : Law (Option Word)) :
    (push fill nativeWordDecode).mass (fun s => s = .entropyError) =
      fill.mass (fun w => w = none) := by
  rw [mass_push]
  apply HonestCall.Rev2.mass_congr_support
  intro w _
  cases w with
  | none => simp [nativeWordDecode]
  | some w => cases hd : decodeWord32 w <;> simp [nativeWordDecode, hd]

private theorem uniformWord_acceptedMass (r : Value) :
    (uniformLaw Word).mass (fun w => decodeWord32 w = some r) = 1 / (2 : ℚ) ^ 31 := by
  have he : (fun w => decodeWord32 w = some r) = (fun w : Word => mask31 w = r.val) := by
    funext w
    apply propext
    rw [decodeWord32_eq, decode31_eq_some_iff]
  rw [he, uniformLaw_mass_card, Fintype.card_fin]
  have hc : (Finset.univ.filter (fun w : Word => mask31 w = r.val)).card = 2 := by
    exact accepted_fiber_card r
  calc
    _ = ((Finset.univ.filter (fun w : Word => mask31 w = r.val)).card : ℚ) /
        (↑(2 ^ 32 : Nat) : ℚ) := by
      congr 2
      apply congrArg Finset.card
      ext w
      simp
    _ = _ := by rw [hc]; norm_num

private theorem uniformWord_rejectedMass :
    (uniformLaw Word).mass (fun w => decodeWord32 w = none) = 1 / (2 : ℚ) ^ 31 := by
  have he : (fun w => decodeWord32 w = none) = (fun w : Word => mask31 w = P31) := by
    funext w
    apply propext
    rw [decodeWord32_eq, decode31_eq_none_iff]
  rw [he, uniformLaw_mass_card, Fintype.card_fin]
  have hs : Finset.univ.filter (fun w : Word => mask31 w = P31) = rejectSet := by
    ext w
    simp [rejectSet]
  have hc : (Finset.univ.filter (fun w : Word => mask31 w = P31)).card = 2 :=
    (congrArg Finset.card hs).trans rejectSet_card
  calc
    _ = ((Finset.univ.filter (fun w : Word => mask31 w = P31)).card : ℚ) /
        (↑(2 ^ 32 : Nat) : ℚ) := by
      congr 2
      apply congrArg Finset.card
      ext w
      simp
    _ = _ := by rw [hc]; norm_num

/-- `hUniformReturn` states the exact success-word law of this entropy call.
No distribution on the wallet's error rates is inferred from its source. -/
theorem nativeWord_acceptedMass (fill : Law (Option Word)) (okMass : ℚ)
    (hUniformReturn : ∀ E : Word → Prop,
      fill.mass (returnedWordEvent E) = okMass * (uniformLaw Word).mass E)
    (r : Value) :
    (push fill nativeWordDecode).mass (fun s => s = .accepted r) =
      okMass / (2 : ℚ) ^ 31 := by
  rw [mass_push]
  have h : (fun w => nativeWordDecode w = .accepted r) =
      returnedWordEvent (fun w => decodeWord32 w = some r) := by
    funext w
    apply propext
    cases w with
    | none => simp [returnedWordEvent, nativeWordDecode]
    | some w => cases hd : decodeWord32 w <;> simp [returnedWordEvent, nativeWordDecode, hd]
  rw [h, hUniformReturn, uniformWord_acceptedMass]
  ring

theorem nativeWord_rejectedMass (fill : Law (Option Word)) (okMass : ℚ)
    (hUniformReturn : ∀ E : Word → Prop,
      fill.mass (returnedWordEvent E) = okMass * (uniformLaw Word).mass E) :
    (push fill nativeWordDecode).mass (fun s => s = .reject) =
      okMass / (2 : ℚ) ^ 31 := by
  rw [mass_push]
  have h : (fun w => nativeWordDecode w = .reject) =
      returnedWordEvent (fun w => decodeWord32 w = none) := by
    funext w
    apply propext
    cases w with
    | none => simp [returnedWordEvent, nativeWordDecode]
    | some w => cases hd : decodeWord32 w <;> simp [returnedWordEvent, nativeWordDecode, hd]
  rw [h, hUniformReturn, uniformWord_rejectedMass]
  ring

#print axioms nativeWord_errorMass
#print axioms nativeWord_acceptedMass
#print axioms nativeWord_rejectedMass
end AspisE2E.F2Morning
