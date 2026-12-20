import F2MorningSealPrimitives
import ProgramFiniteLaw

/-! Exact projection of the joint sealing outcome to the delivery observation.
The surrounding execution tag can retain context and preceding observations. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std AspisE2E.F2Night
open HonestCall ManySpend.FiniteLaw

private theorem listLaw_mass_push {A B : Type} (L : Law A) (f : A → B) (event : B → Prop) :
    (push L f).mass event = L.mass (fun r => event (f r)) := by
  simp only [Law.mass, push, List.map_map, Function.comp_def]

abbrev ChangePayload := U8 × ExactBytes 24 × ExactBytes 96
abbrev DeliveryPayload := Option RecipientCipher × ChangePayload
abbrev PublishedDelivery := Option RecipientCipher × ChangeCipher × DeliveryDigest

/-- The wallet propagates a failure before publishing a delivery. Error
translation into the wallet namespace is supplied by the surrounding run. -/
def publishSealedDelivery {E : Type} (H : List U8 → DeliveryDigest) :
    Except E DeliveryPayload → Except E PublishedDelivery
  | .error err => .error err
  | .ok (recipient, change) =>
    let framed := frameChangePayload change
    .ok (recipient, framed, H (walletDigestParts recipient framed).flatten)

def observeDelivery {A E : Type} (H : List U8 → DeliveryDigest)
    (r : A × Except E DeliveryPayload) : A × Except E PublishedDelivery :=
  (r.1, publishSealedDelivery H r.2)

theorem observeDelivery_same_joint_law {A E : Type}
    (H : List U8 → DeliveryDigest) (real ideal : Law (A × Except E DeliveryPayload))
    (hJoint : ∀ event, real.mass event = ideal.mass event) (event : (A × Except E PublishedDelivery) → Prop) :
    (push real (observeDelivery H)).mass event = (push ideal (observeDelivery H)).mass event := by
  rw [listLaw_mass_push, listLaw_mass_push]
  exact hJoint _

def observesSalt {E : Type} (salt : ExactBytes 24) : Except E PublishedDelivery → Prop
  | .error _ => False
  | .ok (_, c, _) => (c.val.drop 16).take 24 = salt.val

def usesPublishedSalt {E : Type} (salt : ExactBytes 24) : Except E DeliveryPayload → Prop
  | .error _ => False
  | .ok (_, change) => change.2.1 = salt

theorem publishSealedDelivery_observesSalt {E : Type} (H : List U8 → DeliveryDigest)
    (salt : ExactBytes 24) (r : Except E DeliveryPayload) :
    observesSalt salt (publishSealedDelivery H r) ↔ usesPublishedSalt salt r := by
  cases r with
  | error err => rfl
  | ok payload =>
    rcases payload with ⟨recipient, change⟩
    simp only [publishSealedDelivery, observesSalt, usesPublishedSalt, frameChangePayload_visibleSalt]
    exact Subtype.ext_iff.symm

/-- The salt marginal is the *joint success and salt mass*, including any
other visible condition on the surrounding execution. -/
theorem observeDelivery_salt_mass {A E : Type} (H : List U8 → DeliveryDigest)
    (L : Law (A × Except E DeliveryPayload)) (visible : A → Prop) (salt : ExactBytes 24) :
    (push L (observeDelivery H)).mass (fun r => visible r.1 ∧ observesSalt salt r.2) =
      L.mass (fun r => visible r.1 ∧ usesPublishedSalt salt r.2) := by
  rw [listLaw_mass_push]
  congr 1
  funext r
  exact propext (and_congr_right fun _ => publishSealedDelivery_observesSalt H salt r.2)

#print axioms observeDelivery_same_joint_law
#print axioms publishSealedDelivery_observesSalt
#print axioms observeDelivery_salt_mass
end AspisE2E.F2Morning
