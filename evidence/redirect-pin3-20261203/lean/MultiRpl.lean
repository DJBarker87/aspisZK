import MultiProvider
import RplProvider

/-! Table-dispatched redirect-resistance simulator provider `ManySpend.MultiRpl` (DEFINITION ONLY).

Dispatches each honest call by `j := Multi.lookup rows fallback x` to row `j`'s protocol
`P := (rows j).protocol`, reading the `j`-th tape component `sample.2 j` from the shared
`Multi.TableSeed (MultiTable.protocols rows)` (identical seed type and `base` to
`ManySpend.MultiTable.provider`). -/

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
open HonestCall HonestCall.Rev2 ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open PTOP.AspisPrivacyCertificate62

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)

local notation "Wire" => ManySpend2.AspisPublication.Publication

/-- Table-dispatched RPL simulator phases: retains the full finite tape product
`Multi.TableSeed (MultiTable.protocols rows)` in `sampler`, and in `code` dispatches by
`j := Multi.lookup rows fallback x` to `ManySpend.Rpl.adapterProgram` at row `j`'s protocol
`P := (rows j).protocol` and tape `sample.2 j`. -/
def phases (serialize : PVSim.Causal.Serializer8) :
    ProgPhases AspisRR.Public ManySpend.Request Wire Bytes State Unit WalletStore
      (MultiTable.Seed rows) (MultiTable.SimSample rows) where
  sampler := fun _ _ _ _ st seed => .done ((seed.simCoins, seed.tapes), st)
  code := fun _ _ _ x sample st _ =>
    let j := Multi.lookup rows fallback x
    let row := rows j
    let P := row.protocol
    .ask x.pubBytes fun dig =>
      ManySpend.Rpl.adapterProgram pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
        (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
        (fun x _ => row.ready x) x st sample.1 (sample.2 j) dig

variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)

/-- Table-dispatched redirect-resistance auxiliary provider `MultiRpl.provider`:
keeps `MultiTable.provider.base` unchanged and replaces `simulateP` by `MultiRpl.phases`. -/
def provider : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit
    WalletStore WalletStore (MultiTable.Seed rows) PC50 (MultiTable.SimSample rows) :=
  { MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed with
    simulateP := phases rows fallback serialize }

theorem base_eq :
    (provider rows fallback entry side initial simInitial cost charges serialize exposed).base =
      (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed).base := rfl

/-- Per-call reduction lemma (definitional `rfl`): at any statement `x`, `MultiRpl.phases.code`
reduces identically to the single-protocol `ManySpend.Rpl.phases.code` at row `j := Multi.lookup rows fallback x`
and projected sample `(sample.1, sample.2 j)`. -/
theorem phases_code_eq_row (serialize : PVSim.Causal.Serializer8)
    (i : Nat) (c : Unit) (r : ManySpend.Request) (x : AspisRR.Public)
    (sample : MultiTable.SimSample rows) (st : WalletStore) (seed : MultiTable.Seed rows) :
    let j := Multi.lookup rows fallback x
    let row := rows j
    let P := row.protocol
    (phases rows fallback serialize).code i c r x sample st seed =
      (ManySpend.Rpl.phases pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
        (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
        (fun x _ => row.ready x)).code i c r x (sample.1, sample.2 j) st
        (Multi.projectSeed (MultiTable.protocols rows) j seed) := rfl

end ManySpend.MultiRpl
end
