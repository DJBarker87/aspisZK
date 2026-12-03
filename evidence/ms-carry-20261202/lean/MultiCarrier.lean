import MultiLaw
import PublicCampaignCommonCarrier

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

/-- Table-independent record constructor. Seeds and the oracle are separate
arguments, so selecting a finite carrier does not sample any answers. -/
def drawOracle (n : Nat)
    (rest : Rest P)
    (seeds : Fin n → Seed P)
    (H : Bytes → State) :
    HonestCall.Draw Unit Bytes State (Seed P) where
  family := ()
  oracle := H
  samplerCoins := seedAt P rest.tailSeed seeds
  codeCoins := seedAt P rest.tailSeed seeds
  simSamplerCoins := seedAt P rest.tailSeed seeds
  simCodeCoins := seedAt P rest.tailSeed seeds
  ownCoins := rest.own

theorem drawOf_oracle (D : Finset Bytes) (n : Nat)
    (rest : Rest P)
    (table : ↥D → State) (seeds : Fin n → Seed P) :
    drawOf P D n rest table seeds =
    drawOracle P n rest seeds
      (extendTable D rest.outside table) := by
  unfold drawOf drawOracle extendTable
  congr 1
  funext q
  by_cases h : q ∈ D
  · simp only [dif_pos h]
  · simp only [dif_neg h]

/-- Actual campaign law: independent rest first, its outside answers next,
then one uniform candidate-union table and the fresh selected seed. The
candidate set U is permitted to depend on rest but not on those latter draws. -/
theorem law_selected_oracle_split (D : Finset Bytes) (n : Nat)
    (rest : Rest P)
    (wallet : Law PC50) (k : Fin n)
    (U : (Fin n → Seed P) → Finset Bytes)
    (cover : ∀ other ∈ support
      (tapeLaw (Multi.tableSeedLaw P wallet) n), U other ⊆ D)
    (event : HonestCall.Draw Unit Bytes State (Seed P) → Prop) :
    (law P D n rest wallet).mass event =
    expectation (tapeLaw (Multi.tableSeedLaw P wallet) n)
      (fun other => average (fun outside : Outside D (U other) → State =>
        average (fun inside : ↥(U other) → State =>
          expectation (Multi.tableSeedLaw P wallet)
            (fun selected => indicator (event
              (drawOracle P n rest
                (replaceSeed other k selected)
                (extendTable (U other) (outsideTable D (U other) rest.outside outside) inside))))))) := by
  rw [law_selected P D n rest wallet k event,expectation_uniform]
  simp only [drawOf_oracle]
  have core := expectation_split _ U D cover rest.outside
    (fun other H => expectation (Multi.tableSeedLaw P wallet)
      (fun selected => indicator (event
        (drawOracle P n rest
          (replaceSeed other k selected) H))))
  refine (average_congr_enum _ _ _ _ ?_).trans (core.trans ?_)
  · intro table
    rfl
  · apply congrArg (expectation (tapeLaw
      (Multi.tableSeedLaw P wallet) n))
    funext other
    refine average_congr_enum _ _ _ _ ?_
    intro outside
    refine average_congr_enum _ _ _ _ ?_
    intro inside
    rfl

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

/-- All n+1 endpoint schedules and every cut's candidate source union share
one finite uniform table. Full program queries are included by construction. -/
def commonCarrier : Finset Bytes :=
  CampaignCarrier.hybridCarrier RP env
    (tapeLaw (Multi.tableSeedLaw P wallet) n)
    U (fun j => cutoff j.val)
    (fun other => drawOracle P
      n rest other rest.outside) C ()

set_option hygiene false in
local notation "D" => commonCarrier P
  RP env n rest wallet U C

/-- The actual campaign law splits at each selected ordinal with no assumed
candidate-coverage premise and no candidate-count or hybrid-count loss. -/
theorem law_common_split (k : Fin n)
    (event : HonestCall.Draw Unit Bytes State (Seed P) → Prop) :
    (law P D n rest wallet).mass event =
    expectation (tapeLaw (Multi.tableSeedLaw P wallet) n)
      (fun other => average (fun outside : Outside D (U k.castSucc other) → State =>
        average (fun inside : ↥(U k.castSucc other) → State =>
          expectation (Multi.tableSeedLaw P wallet)
            (fun selected => indicator (event
              (drawOracle P n rest
                (replaceSeed other k selected)
                (extendTable (U k.castSucc other)
                  (outsideTable D (U k.castSucc other) rest.outside outside) inside))))))) := by
  apply law_selected_oracle_split
  intro other ho
  exact CampaignCarrier.hybridCarrier_source RP env _ U _ _ C () other ho k.castSucc

end ManySpend.MultiCampaign
end
#print axioms ManySpend.MultiCampaign.drawOf_oracle
#print axioms ManySpend.MultiCampaign.law_selected_oracle_split
#print axioms ManySpend.MultiCampaign.law_common_split
