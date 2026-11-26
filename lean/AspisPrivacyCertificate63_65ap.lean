import AspisPrivacyCertificate63_65ao

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

def kindCoinRole65 : Kind35 → Option SecretRole65
  | .precommit | .binding => some .nonce
  | .maskSeed | .sourceSeed => some .root
  | .salt => some .saltSeed
  | _ => none

def fieldRole65 : CoinField50 → SecretRole65
  | .nonce => .nonce
  | .root _ => .root
  | .saltSeed _ => .saltSeed

theorem fieldRole_roleField65 (role : SecretRole65) (i : Fin 16) :
    fieldRole65 (roleField65 role i) = role := by cases role <;> rfl

/-- Pure constructor classification, without any assertion about values. -/
theorem frame_role_kind65 (f : ExtraFrame) (role : SecretRole65)
    (role_added : frameCoinRole65 f = some role) :
    kindCoinRole65 (extraKind35 f) = some role := by
  cases f <;> simp_all only [frameCoinRole65,extraKind35,kindCoinRole65]
  case expand source seed counter => cases source <;> cases role_added

#print axioms fieldRole_roleField65
#print axioms frame_role_kind65
end PTOP.AspisPrivacyCertificate62
