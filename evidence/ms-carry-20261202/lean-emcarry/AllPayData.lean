import AllPayBridge
import R2LCompileSourceConstructor

/-! The seven payment premises for every successful compiled payment.
The compiler is used again at each wallet state; no pinned witness, availability
or allocation convention is substituted for the supplied effects. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
namespace ManySpend.OnePayment.AllPay
open PTOP.R2L PTOP.Satisfier
open V1Close ManySpend.AdaptivePublic
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open AspisV8R19.SourceDuplexStep
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

variable (effects : Compile.SourceEffects) (payment : I3.Payment32) (compiled : I1.Compilation)
local notation "M" => Compile.compiledSourceModel effects payment compiled

def protocol : PublicProtocol (M).pivot F E := AllPayModel.protocol M

def witness : ManySpend.Witness F := AllPayModel.witness M
def wallet : WalletStore := ⟨effects.store, effects.history⟩
def ready : AspisRR.Public → Nat → Fin 16 → Bool := fun _ t => (effects.data t).available

end ManySpend.OnePayment.AllPay
end
#print axioms ManySpend.OnePayment.AllPay.protocol
#print axioms ManySpend.OnePayment.AllPay.witness
