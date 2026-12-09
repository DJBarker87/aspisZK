import WireMultiCandidates
import MultiAdaptive

noncomputable section
open Classical
namespace ManySpend.WireMultiStartPrivacy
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
open ManySpend.WireMulti.Candidates
open scoped BigOperators
open PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate51P
open ManySpend.FiniteTree ManySpend.CampaignSplice
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
variable (W : ManySpend.WireMulti.OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)

variable {J : Type} [Fintype J] [Nonempty J]
variable (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (epsChk : ℚ)
variable (starts : J → Start F)
set_option hygiene false in
local notation "a" => fun i : J => dataAt rows fallback (starts i)
set_option hygiene false in
local notation "Ps" => fun i : J => protocolAt rows fallback (starts i)
variable (hypotheses : ∀ i, StatementHypotheses (a i) epsChk)
    (keys : PTOP.AspisPrivacyCertificate55fP.KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)

include hypotheses keys in
/-- The heterogeneous adaptive analytic bound at the ACTUAL finite prefix
candidates, with every selected-payment predicate supplied by the schedule.
This theorem is still before endpoint/campaign-law transport. -/
def privacy_starts {Pi R : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi) {Q1 Q2 : Nat} (sel : R → J)
    (ob : PTOP.PrivacyGame.Chain.TwoPhase (AU a) State (RawObservation Pi) R Q1 Q2) :=
  MultiAdaptive.privacy_public
    (fun i : J => (rows (Multi.lookup rows fallback (starts i).publicInput)).protocol)
    (fun i => (rows (Multi.lookup rows fallback (starts i).publicInput)).aw)
    (fun i => (rows (Multi.lookup rows fallback (starts i).publicInput)).ae)
    (fun i => (starts i).witness) (fun i => (starts i).publicInput) (fun i => (starts i).wallet)
    publish0 sel ob epsChk
    (fun h => hypotheses (stmtOf sel ob h)) mu nu keys

end ManySpend.WireMultiStartPrivacy
end
