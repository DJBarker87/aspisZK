import MsFinalProvider
import AnyPayList
import MultiCompiled

/-! Public availability-pattern simulator (`phasesWithA`, `providerWithA`),
empty simulator store (`blankStore`), and deduplicated finite payment table
(`anyPub`, `anyTable`, `anyFallback`, `anyEntry`, `anyReady_const`). -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.MsFinal

open PTOP.R2L PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- Public input of a compiled payment. -/
def anyPub (c : CompiledPayment) : AspisRR.Public :=
  (compiledRow c).publicInput

/-- Deduplicated finite payment table over `U`. -/
def anyTable (U : List CompiledPayment) : List CompiledPayment :=
  dedupBy anyPub U

theorem anyTable_mem (U : List CompiledPayment) (i : Fin (anyTable U).length) :
    (anyTable U)[i] ∈ U :=
  dedupBy_fin_mem anyPub U i

theorem anyTable_distinct (U : List CompiledPayment) :
    Function.Injective (fun i : Fin (anyTable U).length => (compiledRows (anyTable U) i).publicInput) :=
  dedupBy_injective anyPub U

def anyFallback (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U) :
    Fin (anyTable U).length :=
  ⟨0, dedupBy_ne_nil anyPub U c0 h0⟩

def anyEntry (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U) :
    Nat → Fin (anyTable U).length :=
  entryOf (anyTable U).length (anyFallback U c0 h0)

/-- Public empty wallet store: no nonces, empty history. -/
def blankStore : WalletStore := ⟨[], ⟨fun _ => none, [], []⟩⟩

theorem anyReady_const (U : List CompiledPayment) (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (i : Fin (anyTable U).length) :
    (compiledRows (anyTable U) i).ready = fun _ t => A t :=
  funext fun _ => funext fun t => hA _ (anyTable_mem U i) t

/-- Simulator phases with the OS-entropy availability pattern `A` passed explicitly
as a public environment parameter (never reading `row.ready`). -/
def phasesWithA (W : OutputAdapter) {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m)
    (A : Nat → Fin 16 → Bool) (serialize : PVSim.Causal.Serializer8) :
    ProgPhases AspisRR.Public ManySpend.Request W.Wire Bytes State Unit WalletStore
      (WireMulti.Seed rows) (WireMulti.SimSample rows) where
  sampler := fun _ _ _ _ st seed => .done ((seed.simCoins, seed.tapes), st)
  code := fun _ _ _ x sample st _ =>
    let j := Multi.lookup rows fallback x
    let row := rows j
    let P := row.protocol
    .ask x.pubBytes (fun dig => .done
      (adapterResult W pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
        (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
        (fun _ _ => A) serialize x st sample.1 (sample.2 j) dig))

theorem phasesWithA_eq_phases (W : OutputAdapter) {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m)
    (A : Nat → Fin 16 → Bool) (serialize : PVSim.Causal.Serializer8)
    (hready : ∀ i : Fin m, (rows i).ready = fun _ t => A t) :
    phasesWithA W rows fallback A serialize = WireMulti.phases W rows fallback serialize := by
  unfold phasesWithA WireMulti.phases
  congr 1
  funext i c r x sample st dig
  dsimp only
  congr 1
  funext dig'
  congr 1
  exact congrArg
    (fun f =>
      let j := Multi.lookup rows fallback x
      let row := rows j
      let P := row.protocol
      adapterResult W pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
        (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
        f serialize x st sample.1 (sample.2 j) dig')
    (by funext x' _; exact (congrFun (hready (Multi.lookup rows fallback x)) x').symm)

/-- Provider whose simulator uses the explicit public availability pattern `A`
(`phasesWithA`), rather than reading per-row `ready`. -/
def providerWithA (W : OutputAdapter) {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (initial simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : W.Wire → List Bytes) :
    ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit
      WalletStore WalletStore (WireMulti.Seed rows) PC50 (WireMulti.SimSample rows) :=
  let baseRP := MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed
  { base := { baseRP.base with simulate := (phasesWithA W rows fallback A serialize).forget }
    simulateP := phasesWithA W rows fallback A serialize
    exposed := exposed }

theorem providerWithA_eq_provider (W : OutputAdapter) {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (initial simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : W.Wire → List Bytes)
    (hready : ∀ i : Fin m, (rows i).ready = fun _ t => A t) :
    providerWithA W rows fallback entry side rel initial simInitial A cost charges serialize exposed =
      MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed := by
  unfold providerWithA
  dsimp only
  have hp := phasesWithA_eq_phases W rows fallback A serialize hready
  rw [hp]
  rfl

end ManySpend.MsFinal
end
