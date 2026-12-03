import MultiRplLawSpec
import AspisRRTableEnv

/-! Assembles `AspisRR.TableEnv.TableLawSpec` for `ManySpend.MultiRpl.lawInd` and
`ManySpend.MultiRpl.oracleLawInd` via `TableLawSpec.ofUniformAndSimSupport`, using
the law facts proved in `MultiRplLawSpec`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical

namespace ManySpend.MultiRpl

open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2 ManySpend.FiniteLaw ManySpend.PublicSampler
open PTOP.AspisPrivacyCertificate62

section TableLawSpecAssembly

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)

/-- Law fact (a) against `AspisRR.TableEnv.uniformTableOracleLaw`: for every `dom`,
`oracleLawInd P dom rest = uniformTableOracleLaw dom rest.outside` by `rfl`. -/
theorem oracleLawInd_eq_uniformTableOracleLaw
    (rest : MultiCampaign.Rest P) (dom : Finset Bytes) :
    oracleLawInd P dom rest =
      AspisRR.TableEnv.uniformTableOracleLaw dom rest.outside := rfl

/-- `AspisRR.TableEnv.TableLawSpec` for `ManySpend.MultiRpl.lawInd` and
`ManySpend.MultiRpl.oracleLawInd`, assembled via `TableLawSpec.ofUniformAndSimSupport`. -/
def tableLawSpecInd
    (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50) :
    AspisRR.TableEnv.TableLawSpec (Seed P) :=
  AspisRR.TableEnv.TableLawSpec.ofUniformAndSimSupport
    rest.outside
    (simSupportInd P n rest wallet)
    rest.own
    (fun dom => lawInd P dom n rest wallet)
    (fun dom => oracleLawInd P dom rest)
    (oracleLawInd_eq_uniformTableOracleLaw P rest)
    (lawInd_support_simCoins_ownCoins P n rest wallet)

theorem tableLawSpecInd_lawB
    (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50) (dom : Finset Bytes) :
    (tableLawSpecInd P n rest wallet).lawB dom = lawInd P dom n rest wallet := rfl

theorem tableLawSpecInd_olaw
    (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50) (dom : Finset Bytes) :
    (tableLawSpecInd P n rest wallet).olaw dom = oracleLawInd P dom rest := rfl

end TableLawSpecAssembly

end ManySpend.MultiRpl
end

#print axioms ManySpend.MultiRpl.oracleLawInd_eq_uniformTableOracleLaw
#print axioms ManySpend.MultiRpl.tableLawSpecInd
#print axioms ManySpend.MultiRpl.tableLawSpecInd_lawB
#print axioms ManySpend.MultiRpl.tableLawSpecInd_olaw
