import MultiRpl
import AspisRRTableDispatch

/-! Concrete `RowDispatch` instance for `ManySpend.MultiRpl.provider` (`tbl3`):
imports ONLY `MultiRpl` and `AspisRRTableDispatch` (zero soundness modules beyond the
minimal `RowDispatch` definition). Every equation field (`sampler_eq`, `simProj_simOf`,
`code_eq`, `pubStmt_eq`) holds by `rfl`. -/

set_option autoImplicit false
set_option linter.all false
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
open ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl

section MultiInst

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)

/-- Concrete `RowParams` for row `j : Fin m` of `ManySpend.MultiRpl.provider`. -/
def multiRowParams (j : Fin m) : RowParams pivot F E where
  g := (rows j).protocol.g
  base := (rows j).protocol.base
  words := (rows j).protocol.words
  layout := protocolLayout (rows j).protocol
  tower := (rows j).protocol.tower
  ext := (rows j).protocol.ext
  terminal := (rows j).protocol.terminal
  queryPoint := (rows j).protocol.queryPoint
  foldPoint := (rows j).protocol.foldPoint
  earlyGuard := (rows j).protocol.earlyGuard
  traceGuard := (rows j).protocol.traceGuard
  guard4 := (rows j).protocol.guard4
  serialize := serialize
  variant := fun _ =>
    sourceVariant (rows j).protocol (rows j).aw (rows j).ae
      ⟨(rows j).witness, (rows j).publicInput, (rows j).wallet⟩
  available := fun x _ => (rows j).ready x

/-- Concrete `RowDispatch` instance for `ManySpend.MultiRpl.provider`:
ALL four equation fields (`sampler_eq`, `simProj_simOf`, `code_eq`, `pubStmt_eq`) hold by `rfl`. -/
def multiRowDispatch :
    RowDispatch (multiRowParams rows serialize)
      (ManySpend.MultiRpl.provider rows fallback entry side initial simInitial cost charges
        serialize exposed) where
  lookup := Multi.lookup rows fallback
  proj := fun j seed => Multi.projectSeed (MultiTable.protocols rows) j seed
  simProj := fun j sample => (sample.1, sample.2 j)
  simOf := fun seed => (seed.simCoins, seed.tapes)
  sampler_eq := fun _ _ _ _ _ _ => rfl
  simProj_simOf := fun _ _ => rfl
  code_eq := fun i c r x sample st seed =>
    ManySpend.MultiRpl.phases_code_eq_row rows fallback serialize i c r x sample st seed
  pubStmt_eq := fun _ => rfl

end MultiInst

#check @multiRowParams
#check @multiRowDispatch
#print axioms multiRowDispatch

end AspisRR.Table
