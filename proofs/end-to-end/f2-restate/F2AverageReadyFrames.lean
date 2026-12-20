import F2AverageReadyCampaign
import F2AverageReadyRows

/-! Any successful receipt from the stopped native controller contains
a payload that passes the wallet digest framing checks. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Native
open Classical F2Night F2Morning HonestCall Aeneas.Std

structure Action where
  primitives : NoteSealPrimitives
  recipient : Option (NoteSealInput × ExactBytes 1216)
  change : NoteSealInput
  key : ExactBytes 32

abbrev Policy := List Receipt → Option Action
def Action.program (a : Action) :=
  nativeSealFillProgram a.primitives a.recipient a.change a.key

def controller (c : Policy) : Control := fun hist => (c hist).map Action.program

def Action.prob (a : Action) (fill : Law RawFillCell) : ℚ :=
  let y := fill.mass (changeOK a.primitives a.change a.key)
  match a.recipient with
  | none => y
  | some (i,pk) => fill.mass (recipientOK a.primitives i pk) * y

theorem action_mass (a : Action) (fill : Law RawFillCell) :
    nextOK fill a.program = a.prob fill := by
  rcases a with ⟨p,_|⟨i,pk⟩,c,k⟩
  · exact withdrawal_mass p c k fill
  · exact transfer_mass p i c pk k fill

def framed (r : Receipt) :=
  ∀ out, r.1 = some (.ok out) →
    (checkCiphertexts out.1 (frameChangePayload out.2)).2 = true

theorem frame_ok (c : ChangePayload) : validChange (frameChangePayload c) = true := by
  rcases c with ⟨tag,salt,body⟩
  exact changeEnvelopeImage_valid tag salt body

theorem action_framed (a : Action) (t : List RawFillCell) :
    framed (runEntropyCursor 2 a.program t).1 := by
  rcases a with ⟨p,_|⟨i,pk⟩,c,k⟩
  · cases t with
    | nil => intro out h; contradiction
    | cons x xs =>
      cases hc : sealChangePayload p c k (x 24) <;>
        simp [framed,Action.program,nativeSealFillProgram,nativeChangeFillProgram,
          runEntropyCursor,hc,Except.map,checkCiphertexts,frame_ok]
  · cases t with
    | nil => intro out h; contradiction
    | cons x xs =>
      cases hr : sealRecipientPrimitives p i pk (x 64) with
      | error => simp [framed,Action.program,nativeSealFillProgram,runEntropyCursor,hr]
      | ok ct =>
        have hv := sealRecipientPrimitives_success_valid p i pk (x 64) ct hr
        cases xs with
        | nil => simp [framed,Action.program,nativeSealFillProgram,nativeChangeFillProgram,
            runEntropyCursor,hr]
        | cons y ys =>
          cases hc : sealChangePayload p c k (y 24) <;>
            simp [framed,Action.program,nativeSealFillProgram,nativeChangeFillProgram,
              runEntropyCursor,hr,hc,Except.map,checkCiphertexts,frame_ok,hv]

theorem campaign_framed (c : Policy) (n : Nat) (hist : List Receipt) (raw : List RawFillCell) :
    ∀ r ∈ (runEntropyCampaign 2 (controller c) n hist raw).1, framed r := by
  induction n generalizing hist raw with
  | zero => simp [runEntropyCampaign]
  | succ n ih =>
    rw [runEntropyCampaign]
    cases h : c hist with
    | none => simp [controller,h]
    | some a =>
      simp only [controller,h,Option.map_some,List.mem_cons]
      rintro r (rfl|hr)
      · exact action_framed a raw
      · exact ih _ _ r hr

#print axioms action_mass
#print axioms frame_ok
#print axioms action_framed
#print axioms campaign_framed
end AspisE2E.F2Average.Native
