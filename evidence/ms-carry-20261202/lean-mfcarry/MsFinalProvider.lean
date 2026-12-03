import WireMultiProvider
import Own3Provider

/-! Relation- and wire-generic many-payment provider (`MsFinal.provider`).
Parameterizes `WireMulti.provider` by BOTH `W : WireMulti.OutputAdapter` AND
`rel : RelSpec rows entry` (`relation`, `witnessValid`, `allowedWitness`,
`witnessValid_added`). All other fields (`publicOf`, `allowed`, `wellFormed`,
`code`, `simulate`, `simulateP`, `exposed`, etc.) are definitionally identical
to `WireMulti.provider`.
* `relSpecOfProto` instantiates `Own3`'s statement-derived `ownRelation` /
  `ownWitnessValid` for every semantic statement.
* `relSpecTable` recovers `WireMulti.provider`'s table-lookup relation. -/
noncomputable section
open Classical
namespace ManySpend.MsFinal
open V1Close ManySpend.WireMulti ManySpend.Own3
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

/-- Relation and witness-validity specification for a many-payment provider over `rows`.
None of the cut/programming/endpoint/privacy proofs inspect `relation` or `witnessValid`. -/
structure RelSpec {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (entry : Nat → Fin m) where
  relation : AspisRR.Public → ManySpend.Witness F → Prop
  witnessValid : AspisRR.Public → ManySpend.Witness F → Prop
  allowedWitness : ∀ (r : ManySpend.Request),
    Allowed (Multi.schedulePolicy rows entry) r →
      relation r.publicInput (Multi.scheduleFamily rows entry r.note)
  witnessValid_added : ∀ (r : ManySpend.Request),
    Allowed (Multi.schedulePolicy rows entry) r →
      witnessValid r.publicInput (Multi.scheduleFamily rows entry r.note)

section GenericProvider

variable (W : OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (rel : RelSpec rows entry)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : W.Wire → List Bytes)

/-- Statement-indexed public simulator and native provider, generic in `W : OutputAdapter`
and `rel : RelSpec rows entry`. -/
def provider : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit
    WalletStore WalletStore (WireMulti.Seed rows) PC50 (WireMulti.SimSample rows) where
  base := {
    publicOf := fun _ _ r => r.publicInput
    allowed := fun _ r => Allowed (Multi.schedulePolicy rows entry) r
    allowedDecidable := fun _ _ => Classical.propDecidable _
    wellFormed := fun x => sourcePublicCheck x = true
    relation := rel.relation
    relationDecidable := fun _ _ => Classical.propDecidable _
    fixedFamily := fun _ w => ∃ n, Multi.scheduleFamily rows entry n = w
    witnessFor := fun _ _ r => Multi.scheduleFamily rows entry r.note
    witnessFromFamily := fun _ _ r _ => ⟨r.note, rfl⟩
    allowedWellFormed := fun _ _ _ h => h.1
    allowedWitness := fun _ _ r h => rel.allowedWitness r h
    witnessValid := rel.witnessValid
    allocationTotal := fun _ r =>
      let row := rows (Multi.lookup rows fallback r.publicInput)
      PTOP.ComposeCheckZero.allocation_total_added row.aw row.ae
    witnessValid_added := fun _ _ r h => rel.witnessValid_added r h
    allocation_total_added := fun _ r h => side.allocation r h
    observeRead := observeRead
    simObserveRead := observeRead
    initial := initial
    simInitial := simInitial
    sampler := fun _ _ _ _ st seed => .done (seed.realCoins, st)
    code := fun i c r x w pc st seed =>
      let j := Multi.lookup rows fallback x
      let row := rows j
      let P := row.protocol
      nativeCode W pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
        i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed)
    simulate := (WireMulti.phases W rows fallback serialize).forget
    publicationStatement := W.publicationStatement
    cost := cost
    charges := charges }
  simulateP := WireMulti.phases W rows fallback serialize
  exposed := exposed

set_option hygiene false in
local notation "RP" => provider W rows fallback entry side rel initial simInitial cost charges serialize exposed

theorem provider_coherent : (RP).Coherent := rfl

theorem provider_publicOf (f : Unit) (c : Unit) (r : ManySpend.Request) :
    (RP).base.publicOf f c r = r.publicInput := rfl

theorem many_schedule_charge
    (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit (WireMulti.Seed rows))
    (law : Law (Draw Unit Bytes State (WireMulti.Seed rows))) (stepLoss charge : Nat → ℚ)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)
    (horizon : Nat)
    (one : HonestCall.RevSum.OneCallChargeAt RP env () law stepLoss charge C horizon)
    (b : Budget) (hb : b.calls ≤ horizon) (budget : CampaignBudget (RP).base env () law b .real C)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request W.Wire Bytes State Unit) → Prop) :
    distributionDistance
      (law.mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      (law.mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
      sumCalls stepLoss b.calls + sumCalls charge b.calls :=
  HonestCall.RevSum.rmanyCall_charge_test RP env () law stepLoss charge C horizon one b hb budget test

end GenericProvider

/-- Table-lookup `RelSpec` recovering `WireMulti.provider`. -/
def relSpecTable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk) :
    RelSpec rows entry where
  relation := fun x w =>
    let P := (rows (Multi.lookup rows fallback x)).protocol
    Relation pivot P.g P.base (protocolLayout P) P.words P.tower P.terminal x w
  witnessValid := fun x w =>
    let P := (rows (Multi.lookup rows fallback x)).protocol
    WitnessValid pivot P.g P.base (protocolLayout P) P.words P.tower P.terminal x w
  allowedWitness := fun r h => ⟨h.1, side.familyTyped r h, side.familyValid r h⟩
  witnessValid_added := fun r h => side.familyValid r h

/-- Statement-derived `RelSpec` instantiating `Own3`'s `ownRelation` / `ownWitnessValid`
for every semantic statement, agreeing with `rows` on every table row. -/
def relSpecOfProto {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E))
    (hagree : Own3.ProtoTableAgree rows protoOf) :
    RelSpec rows entry where
  relation := Own3.ownRelation protoOf
  witnessValid := Own3.ownWitnessValid protoOf
  allowedWitness := fun r h => by
    have hpub : r.publicInput = (rows (entry r.note)).publicInput := h.2
    have hlu : Multi.lookup rows fallback r.publicInput = entry r.note := by
      rw [hpub]; exact Multi.lookup_entry rows fallback distinct (entry r.note)
    have hty := side.familyTyped r h
    have hval := side.familyValid r h
    rw [hlu] at hty hval
    rw [hpub, hagree.relation_eq (entry r.note) (Multi.scheduleFamily rows entry r.note)]
    exact ⟨by rw [← hpub]; exact h.1, hty, by rw [← hpub]; exact hval⟩
  witnessValid_added := fun r h => by
    have hpub : r.publicInput = (rows (entry r.note)).publicInput := h.2
    have hlu : Multi.lookup rows fallback r.publicInput = entry r.note := by
      rw [hpub]; exact Multi.lookup_entry rows fallback distinct (entry r.note)
    have hval := side.familyValid r h
    rw [hlu] at hval
    rw [hpub, hagree.witnessValid_eq (entry r.note) (Multi.scheduleFamily rows entry r.note)]
    rw [← hpub]; exact hval

end ManySpend.MsFinal
end
