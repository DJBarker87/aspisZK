import MultiCarrier
import AbstractSplitBound

noncomputable section
open Classical
namespace ManySpend.MultiCampaign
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

open HonestCall HonestCall.Rev2 ManySpend.FiniteLaw ManySpend.PublicSampler
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)
open ManySpend.FiniteTree
attribute [local irreducible] Finset.univ Fintype.card

variable {SimSample : Type}
local notation "Wire" => ManySpend2.AspisPublication.Publication
variable (RP : ProgProvider Unit AspisRR.Public (Witness F) Request Wire Bytes State Unit WalletStore WalletStore
      (Seed P) PC50
      SimSample)
    (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (Seed P))
    (n : Nat) (rest : Rest P)
    (wallet : Law PC50)
    (U : Fin (n+1) → (Fin n → Seed P) → Finset Bytes)
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)


set_option hygiene false in
local notation "D" => commonCarrier P RP env n rest wallet U C

def selectedValue (k : Fin n) (event : Draw Unit Bytes State (Seed P) → Prop)
    (other : Fin n → Seed P) (outside : Outside D (U k.castSucc other) → State)
    (inside : ↥(U k.castSucc other) → State) : ℚ :=
  expectation (Multi.tableSeedLaw P wallet) (fun selected => indicator (event
    (drawOracle P n rest (replaceSeed other k selected)
      (extendTable (U k.castSucc other)
        (outsideTable D (U k.castSucc other) rest.outside outside) inside))))

set_option hygiene false in
local notation "sv" => selectedValue P RP env n rest wallet U C

/-- Four-event averaging core, keeping the provider and candidate unions
abstract so that matching never unfolds the concrete table provider. -/
theorem event_split_bound (k : Fin n)
    (R S BR BS : Draw Unit Bytes State (Seed P) → Prop) (L : ℚ)
    (inner : ∀ other outside,
      |average (sv k R other outside) - average (sv k S other outside)| ≤
        L + average (sv k BR other outside) + 2 * average (sv k BS other outside)) :
    |(law P D n rest wallet).mass R - (law P D n rest wallet).mass S| ≤
      L + (law P D n rest wallet).mass BR + 2 * (law P D n rest wallet).mass BS := by
  rw [law_common_split P RP env n rest wallet U C k,
    law_common_split P RP env n rest wallet U C k,
    law_common_split P RP env n rest wallet U C k,
    law_common_split P RP env n rest wallet U C k]
  exact split_bound (fun _ => inferInstance) _ _ _ _ _ _ (fun _ => inferInstance) inner

end ManySpend.MultiCampaign
end
#print axioms ManySpend.MultiCampaign.event_split_bound
