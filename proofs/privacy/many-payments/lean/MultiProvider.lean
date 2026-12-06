import MultiSeed
import MultiSchedule
import AdaptiveCandidatePublicView
import HonestCallTestComposition

noncomputable section
open Classical
namespace ManySpend.MultiTable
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

def protocols : Fin m → PublicProtocol pivot F E := fun i => (rows i).protocol
abbrev Seed := Multi.TableSeed (protocols rows)
abbrev SimSample := PC50 × (∀ i, Multi.TapeFor (protocols rows) i)
local notation "Wire" => ManySpend2.AspisPublication.Publication

/-- The sampler retains the full finite tape product; the code selects exactly
one tape by the request's public input. It has no witness argument. -/
def phases (serialize : PVSim.Causal.Serializer8) :
    ProgPhases AspisRR.Public ManySpend.Request Wire Bytes State Unit WalletStore (Seed rows) (SimSample rows) where
  sampler := fun _ _ _ _ st seed => .done ((seed.simCoins,seed.tapes),st)
  code := fun _ _ _ x sample st _ =>
    let j := Multi.lookup rows fallback x
    let row := rows j
    let P := row.protocol
    .ask x.pubBytes (fun dig => .done
      (PublicSampler.adapterResult pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
        (fun _ => sourceVariant P row.aw row.ae ⟨row.witness,row.publicInput,row.wallet⟩)
        (fun x _ => row.ready x) serialize x st sample.1 (sample.2 j) dig))

variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)

/-- Statement-indexed public simulator and native provider, with shared wallets.
The selected protocol governs the real relation and both phase programs. -/
def provider : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit
    WalletStore WalletStore (Seed rows) PC50 (SimSample rows) where
  base := {
    publicOf := fun _ _ r => r.publicInput
    allowed := fun _ r => Allowed (Multi.schedulePolicy rows entry) r
    allowedDecidable := fun _ _ => Classical.propDecidable _
    wellFormed := fun x => sourcePublicCheck x = true
    relation := fun x w =>
      let P := (rows (Multi.lookup rows fallback x)).protocol
      Relation pivot P.g P.base (protocolLayout P) P.words P.tower P.terminal x w
    relationDecidable := fun _ _ => Classical.propDecidable _
    fixedFamily := fun _ w => ∃ n, Multi.scheduleFamily rows entry n = w
    witnessFor := fun _ _ r => Multi.scheduleFamily rows entry r.note
    witnessFromFamily := fun _ _ r _ => ⟨r.note,rfl⟩
    allowedWellFormed := fun _ _ _ h => h.1
    allowedWitness := fun _ _ r h => ⟨h.1,side.familyTyped r h,side.familyValid r h⟩
    witnessValid := fun x w =>
      let P := (rows (Multi.lookup rows fallback x)).protocol
      WitnessValid pivot P.g P.base (protocolLayout P) P.words P.tower P.terminal x w
    allocationTotal := fun _ r =>
      let row := rows (Multi.lookup rows fallback r.publicInput)
      PTOP.ComposeCheckZero.allocation_total_added row.aw row.ae
    witnessValid_added := fun _ _ r h => side.familyValid r h
    allocation_total_added := fun _ r h => side.allocation r h
    observeRead := observeRead
    simObserveRead := observeRead
    initial := initial
    simInitial := simInitial
    sampler := fun _ _ _ _ st seed => .done (seed.realCoins,st)
    code := fun i c r x w pc st seed =>
      let j := Multi.lookup rows fallback x
      let row := rows j
      let P := row.protocol
      PublicProvider.nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
        i c r x w pc st (Multi.projectSeed (protocols rows) j seed)
    simulate := (phases rows fallback serialize).forget
    publicationStatement := ManySpend2.AspisPublication.Publication.statement
    cost := cost
    charges := charges }
  simulateP := phases rows fallback serialize
  exposed := exposed

set_option hygiene false in
local notation "RP" => provider rows fallback entry side initial simInitial cost charges serialize exposed

theorem provider_coherent : (RP).Coherent := rfl

theorem provider_publicOf (f : Unit) (c : Unit) (r : ManySpend.Request) :
    (RP).base.publicOf f c r = r.publicInput := rfl

/-- Campaign telescoping for this concrete table provider. The cut premise is
explicit and remains to be supplied by the heterogeneous cut/law transport. -/
theorem many_schedule_charge
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (Seed rows))
    (law : Law (Draw Unit Bytes State (Seed rows))) (stepLoss charge : Nat → ℚ)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (horizon : Nat)
    (one : HonestCall.RevSum.OneCallChargeAt RP env () law stepLoss charge C horizon)
    (b : Budget) (hb : b.calls ≤ horizon) (budget : CampaignBudget (RP).base env () law b .real C)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    distributionDistance
      (law.mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      (law.mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
      sumCalls stepLoss b.calls + sumCalls charge b.calls :=
  HonestCall.RevSum.rmanyCall_charge_test RP env () law stepLoss charge C horizon one b hb budget test

end ManySpend.MultiTable
end
#print axioms ManySpend.MultiTable.provider_coherent
#print axioms ManySpend.MultiTable.provider_publicOf
#print axioms ManySpend.MultiTable.many_schedule_charge
