import RplProvider

/-! Abstract table-provider row dispatch interface (`tbl3`):
minimal-import definition module (`RplProvider` only, zero theorems), so both the
abstract soundness modules (`AspisRRTableAbs*`, no `MultiRpl` import) and the concrete
instance module (`AspisRRTableInst`, imports `MultiRpl` + `AspisRRTableDispatch` only)
can share `RowParams` and `RowDispatch` within `-M5000`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.Table

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P
open PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P PTOP.ComposeStaged32P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.T1AssemblyPivot PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl

abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Protocol and adapter parameters for one row of an abstract table provider
(shared `pivot : Fin 10 → Bool` across all rows). -/
structure RowParams (pivot : Fin 10 → Bool) (F E : Type)
    [Field F] [Field E] [Fintype F] [Fintype E] where
  g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22
  base : Subfield F
  words : CanonicalWords18 base
  layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
  tower : TowerBasis base
  ext : _root_.Equiv E5 E
  terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F
  queryPoint : Nat → F × F
  foldPoint : Nat → E × E
  earlyGuard : List Q4 → Bool
  traceGuard : PublicChallenges7 → Bool
  guard4 : PublicChallenges7 → Bool
  serialize : PVSim.Causal.Serializer8
  variant : AspisRR.Public → Fin 256
  available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool

/-- One-row seed type `ManySpend.PublicProvider.S` at `p : RowParams`. -/
abbrev RowSeed {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (p : RowParams pivot F E) :=
  ManySpend.PublicProvider.S pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
    p.queryPoint p.foldPoint

/-- One-row public tape type `ManySpend.PublicSampler.Tape` at `p : RowParams`. -/
abbrev RowTape {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (p : RowParams pivot F E) :=
  ManySpend.PublicSampler.Tape pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
    p.queryPoint p.foldPoint

/-- Single-row `ManySpend.Rpl.phases` at `p : RowParams`. -/
def RowParams.phases {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (p : RowParams pivot F E) :
    ProgPhases AspisRR.Public ManySpend.Request RplWire Bytes State Unit WalletStore
      (RowSeed p) (PC50 × RowTape p) :=
  ManySpend.Rpl.phases pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
    p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4 p.serialize p.variant p.available

/-- Abstract row-dispatch contract for a table provider `T` with abstract `TSeed`, `Sample`, `TSim`:
every equation field holds by `rfl` for `ManySpend.MultiRpl.provider`. -/
structure RowDispatch {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {m : Nat} (prm : Fin m → RowParams pivot F E)
    {TSeed Sample TSim : Type}
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim) where
  lookup : AspisRR.Public → Fin m
  proj : ∀ j : Fin m, TSeed → RowSeed (prm j)
  simProj : ∀ j : Fin m, TSim → PC50 × RowTape (prm j)
  simOf : TSeed → TSim
  sampler_eq : ∀ (i : Nat) (c : Unit) (r : ManySpend.Request) (x : AspisRR.Public)
      (st : WalletStore) (seed : TSeed),
      T.simulateP.sampler i c r x st seed = .done (simOf seed, st)
  simProj_simOf : ∀ (j : Fin m) (seed : TSeed),
      simProj j (simOf seed) = ((proj j seed).simCoins, (proj j seed).publicTape)
  code_eq : ∀ (i : Nat) (c : Unit) (r : ManySpend.Request) (x : AspisRR.Public)
      (sample : TSim) (st : WalletStore) (seed : TSeed),
      T.simulateP.code i c r x sample st seed =
        (prm (lookup x)).phases.code i c r x (simProj (lookup x) sample) st (proj (lookup x) seed)
  pubStmt_eq : ∀ p : RplWire, T.base.publicationStatement p = p.statement

end AspisRR.Table
