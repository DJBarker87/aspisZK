import V1PublicProtocol
import AspisPublicCampaignLaw
import MultiProduct
import PublicSimFiniteLaw

noncomputable section
open Classical
namespace ManySpend.Multi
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
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)
open HonestCall ManySpend.FiniteLaw ManySpend.PublicProvider

abbrev TapeFor (i : Fin m) := PublicSampler.Tape pivot (P i).g (P i).base (P i).words
  (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint

/-- All statement-specific tapes, but ONE shared real/simulated wallet draw.
Only the publicly selected tape is used in a call. -/
structure TableSeed where
  realCoins : PC50
  simCoins : PC50
  tapes : ∀ i, TapeFor P i

abbrev LocalSeed (i : Fin m) := PublicProvider.S pivot (P i).g (P i).base (P i).words
  (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint

def projectSeed (i : Fin m) (seed : TableSeed P) : LocalSeed P i :=
  ⟨seed.realCoins,seed.simCoins,seed.tapes i⟩

def rowTapeLaw (i : Fin m) : Law (TapeFor P i) :=
  PublicSampler.publicTapeLaw pivot (P i).g (P i).base (P i).words (protocolLayout (P i))
    (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint

def tableSeedLaw (wallet : Law PC50) : Law (TableSeed P) :=
  bind wallet (fun real => bind wallet (fun sim =>
    push (piLaw m (TapeFor P) (rowTapeLaw P)) (fun tapes => ⟨real,sim,tapes⟩)))

/-- Exact original joint seed marginal for every publicly selected row. -/
theorem tableSeedLaw_coordinate (wallet : Law PC50) (i : Fin m)
    (test : LocalSeed P i → ℚ) :
    expectation (tableSeedLaw P wallet) (fun seed => test (projectSeed P i seed)) =
    expectation (PublicCampaign.seedLaw pivot (P i).g (P i).base (P i).words
      (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint wallet) test := by
  simp only [tableSeedLaw,PublicCampaign.seedLaw,expectation_bind,expectation_push,projectSeed]
  apply congrArg (expectation wallet)
  funext real
  apply congrArg (expectation wallet)
  funext sim
  exact piLaw_coordinate m (TapeFor P) (rowTapeLaw P) i (fun tape => test ⟨real,sim,tape⟩)

end ManySpend.Multi
end
#print axioms ManySpend.Multi.tableSeedLaw_coordinate
