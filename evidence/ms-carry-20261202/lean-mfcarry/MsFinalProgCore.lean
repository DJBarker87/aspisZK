import MsFinalProvider
import WireMultiProgrammingCore

noncomputable section
open Classical
namespace ManySpend.MsFinal.Prog
open ManySpend.WireMulti ManySpend.MsFinal
open V1Close PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.AdaptivePublic
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend2.AspisPublication (PublicShape)
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

variable (W : OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (rel : MsFinal.RelSpec rows entry)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : W.Wire → List Bytes)
set_option hygiene false in
local notation "RP" => MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed

theorem simSafe_public : ∀ family' i c r ss sc cc, (RP).base.allowed c r →
    SafePatches PublicShape (simPhaseCall RP i c r ((RP).base.publicOf family' c r) ss sc cc) :=
  WireMulti.Prog.simSafe_public W rows fallback entry side initial simInitial cost charges serialize exposed

theorem simReads_public : ∀ family' i c r ss sc cc, (RP).base.allowed c r →
    ManySpend.ReadShape.ReadsOnly (fun _ q => PublicShape q)
      (simPhaseCall RP i c r ((RP).base.publicOf family' c r) ss sc cc) :=
  WireMulti.Prog.simReads_public W rows fallback entry side initial simInitial cost charges serialize exposed

end ManySpend.MsFinal.Prog
end
