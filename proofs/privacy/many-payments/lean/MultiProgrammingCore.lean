import MultiSimReceipt
import MultiDraws
import AspisManyPaymentConsistent

noncomputable section
open Classical
namespace ManySpend.MultiProg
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
open PTOP.AspisPrivacyCertificate62
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)

variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
local notation "Wire" => ManySpend2.AspisPublication.Publication
set_option hygiene false in
local notation "RP" => MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed

open ManySpend.FiniteLaw ManySpend.CampaignSplice HonestCall.RevPublic
open ManySpend2.AspisPublication (PublicShape)
set_option hygiene false in
local notation "Ps" => MultiTable.protocols rows
set_option hygiene false in
local notation "WLaw" => PublicCampaign.walletLaw mu nu side.keys
set_option hygiene false in
local notation "epsP" => ManySpend.SimFresh.epsPProved
set_option hygiene false in
local notation "epsC" => ManySpend.SimCons.epsCProved

/-- The replay patches selected by public input, under the common table seed. -/
def patches (x : AspisRR.Public) (st : WalletStore) (seed : MultiTable.Seed rows) (dig : State) :=
  (MultiTable.adapterAt rows fallback serialize x st seed dig).1.2

set_option hygiene false in
local notation "DP" => patches rows fallback serialize

/-- One fixed-list hit law for ANY selected public row; there is no candidate union loss. -/
theorem patches_fresh (x : AspisRR.Public) (st : WalletStore) (dig : State) (R : List Bytes) :
    expectation (Multi.tableSeedLaw Ps WLaw)
      (fun seed => PTOP.T1AssemblyPivot.indicator (∃ z ∈ DP x st seed dig, z.1 ∈ R)) ≤ R.length * epsP := by
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  let v := adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness,row.publicInput,row.wallet⟩)
    (fun x _ => row.ready x) x st
  have coord := Multi.tableSeedLaw_coordinate Ps WLaw j (fun seed => PTOP.T1AssemblyPivot.indicator
    (∃ z ∈ PublicCampaign.drawPatches pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v seed.simCoins dig seed.publicTape, z.1 ∈ R))
  change _ ≤ R.length * epsP
  rw [show expectation (Multi.tableSeedLaw Ps WLaw)
      (fun seed => PTOP.T1AssemblyPivot.indicator (∃ z ∈ DP x st seed dig, z.1 ∈ R)) = _ from coord]
  exact ManySpend.SimFresh.simFresh_walletLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 mu nu side.keys v dig R

/-- Inconsistent replay addresses have the existing scalar one-call charge. -/
theorem patches_consistent (x : AspisRR.Public) (st : WalletStore) (dig : State) :
    expectation (Multi.tableSeedLaw Ps WLaw)
      (fun seed => PTOP.T1AssemblyPivot.indicator (ManySpend.ProgBad.Incons (DP x st seed dig))) ≤ epsC := by
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  let v := adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness,row.publicInput,row.wallet⟩)
    (fun x _ => row.ready x) x st
  have coord := Multi.tableSeedLaw_coordinate Ps WLaw j (fun seed => PTOP.T1AssemblyPivot.indicator
    (ManySpend.ProgBad.Incons (PublicCampaign.drawPatches pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v seed.simCoins dig seed.publicTape)))
  rw [show expectation (Multi.tableSeedLaw Ps WLaw)
      (fun seed => PTOP.T1AssemblyPivot.indicator (ManySpend.ProgBad.Incons (DP x st seed dig))) = _ from coord]
  exact ManySpend.SimCons.simConsistent_walletLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 WLaw v dig

/-- Public simulator safety for the table provider at each admitted request. -/
theorem simSafe_public : ∀ family' i c r ss sc cc, (RP).base.allowed c r →
    SafePatches PublicShape (simPhaseCall RP i c r ((RP).base.publicOf family' c r) ss sc cc) := by
  intro family' i c r ss sc cc allowed
  cases c
  rw [MultiTable.simPhase_trace]
  intro dig
  constructor
  · exact PublicSampler.callDraw_no_public pivot (rows (Multi.lookup rows fallback r.publicInput)).protocol.g
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.base (rows (Multi.lookup rows fallback r.publicInput)).protocol.words
      (protocolLayout (rows (Multi.lookup rows fallback r.publicInput)).protocol)
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.tower (rows (Multi.lookup rows fallback r.publicInput)).protocol.ext
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.terminal (rows (Multi.lookup rows fallback r.publicInput)).protocol.queryPoint
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.foldPoint (rows (Multi.lookup rows fallback r.publicInput)).protocol.earlyGuard
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.traceGuard (rows (Multi.lookup rows fallback r.publicInput)).protocol.guard4
      _ sc.simCoins dig (sc.tapes (Multi.lookup rows fallback r.publicInput)) allowed.1
  · trivial

/-- The sole live simulator read is the public anchor. -/
theorem simReads_public : ∀ family' i c r ss sc cc, (RP).base.allowed c r →
    ManySpend.ReadShape.ReadsOnly (fun _ q => PublicShape q)
      (simPhaseCall RP i c r ((RP).base.publicOf family' c r) ss sc cc) := by
  intro family' i c r ss sc cc allowed
  cases c
  rw [MultiTable.simPhase_trace]
  exact ⟨ManySpend2.AspisPublication.public_shape r.publicInput allowed.1,fun _ => trivial⟩

end ManySpend.MultiProg
end
#print axioms ManySpend.MultiProg.patches_fresh
#print axioms ManySpend.MultiProg.patches_consistent
#print axioms ManySpend.MultiProg.simSafe_public
#print axioms ManySpend.MultiProg.simReads_public
