import MultiCandidates
import MultiStartPrivacy

noncomputable section
open Classical
namespace ManySpend.MultiPrefixPrivacy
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

open HonestCall HonestCall.Rev2 ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open ManySpend.MultiCandidates
open scoped BigOperators
open PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate51P
open ManySpend.FiniteTree ManySpend.CampaignSplice
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)

variable (distinct : Function.Injective (fun i => (rows i).publicInput))
variable (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (epsChk : ℚ)
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
set_option hygiene false in
local notation "RP" => MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
set_option hygiene false in
local notation "Seed" => MultiTable.Seed rows
variable (env : Environment AspisRR.Public (ManySpend.Witness F) ManySpend2.AspisPublication.Publication
    Bytes State Unit Seed) (k : Nat) (d : Draw Unit Bytes State Seed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
set_option hygiene false in
local notation "p" => prefixProgram RP env k d C ()
set_option hygiene false in
local notation "starts" => startRA RP env k d C () (Multi.scheduleFamily rows entry) (fallbackStart rows fallback)
set_option hygiene false in
local notation "a" => fun i : Candidate p => dataAt rows fallback (starts i)
set_option hygiene false in
local notation "Ps" => fun i : Candidate p => protocolAt rows fallback (starts i)

include distinct in
/-- The heterogeneous adaptive analytic bound at the ACTUAL finite prefix
candidates, with every selected-payment predicate supplied by the schedule.
This theorem is still before endpoint/campaign-law transport. -/
def privacy_prefix {Pi R : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi) {Q1 Q2 : Nat} (sel : R → Candidate p)
    (ob : PTOP.PrivacyGame.Chain.TwoPhase (AU a) State (RawObservation Pi) R Q1 Q2) :=
  MultiStartPrivacy.privacy_starts rows fallback mu nu epsChk starts
    (fun i => prefix_hypotheses rows fallback entry distinct side initial simInitial cost charges serialize exposed
      env k d C i) side.keys publish0 sel ob

end ManySpend.MultiPrefixPrivacy
end
#print axioms ManySpend.MultiPrefixPrivacy.privacy_prefix
