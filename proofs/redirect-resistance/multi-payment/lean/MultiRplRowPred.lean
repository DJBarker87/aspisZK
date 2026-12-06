import AspisRRTableAbsPred
import AspisRRTableInst
import RplPremFixBPredAdapter

/-! Per-row delivered-transcript predicate `AspisRR.Table.RowDeliveredTranscriptPred`
(exact definition from `AspisRRTableAbsPred.lean:49`) for any `RowParams` table and
specialized to `ManySpend.MultiRpl.provider` via `AspisRR.Table.multiRowParams`,
proved directly from `ManySpend.RplPrem.FixB.adapter_transcript_pred` (the single-row
adapter lemma behind `ManySpend.RplPrem.FixB.deliveredTranscriptPred`).
Also records the immediate `AspisRR.FixB.DeliveredTranscriptPred` corollary for
`ManySpend.MultiRpl.provider` via `AspisRR.Table.abs_deliveredTranscriptPred_of_row`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical

namespace ManySpend.MultiRpl.RowPred

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.BlitzB2aW3 AspisRR.BlitzB2d AspisRR.RealReuseKS AspisRR.FixB
open AspisRR.Table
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
open ManySpend.Rpl ManySpend.RplPrem ManySpend.RplPrem.Labels ManySpend.RplPrem.FixB

private theorem allOutLog_of_allOut_imp {Q A R : Type}
    {P₁ : R → Prop} {P₂ : List (Q × A) → R → Prop}
    (himp : ∀ acc r, P₁ r → P₂ acc r) :
    ∀ (prog : HonestCall.Program Q A R) (acc : List (Q × A)),
      AllOut P₁ prog → AspisRR.FixB.AllOutLog P₂ prog acc
  | .done r, acc, h => himp acc r h
  | .ask q next, acc, h => fun a => allOutLog_of_allOut_imp himp (next a) ((q, a) :: acc) (h a)

section RowPred

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}

/-- General `AspisRR.Table.RowDeliveredTranscriptPred` for any `prm : Fin m → RowParams pivot F E`,
at `toIn := ManySpend.RplPrem.toInput parse`, unconditional for any `StmtOK` and `n`. -/
theorem row_deliveredTranscriptPred
    (prm : Fin m → RowParams pivot F E)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (StmtOK : AspisRR.Public → Prop) (n : Nat) :
    AspisRR.Table.RowDeliveredTranscriptPred prm (ManySpend.RplPrem.toInput parse) StmtOK n := by
  intro j i _ c r x _ ss sc cc
  dsimp only
  intro dig
  let p := prm j
  have hadapt :=
    ManySpend.RplPrem.FixB.adapter_transcript_pred pivot p.g p.base p.words p.layout p.tower
      p.ext p.terminal p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
      p.serialize p.variant p.available parse x ss sc.simCoins sc.publicTape dig
  refine allOutLog_of_allOut_imp ?_ _ [(x.pubBytes, dig)] hadapt
  intro acc2 w hw
  cases hrep : w.1.1 with
  | none => trivial
  | some pub =>
    rw [hrep] at hw
    intro qa hqa htf hnohead hnostart s hs
    exact Or.inl (hw qa hqa htf hnohead hnostart s hs)

/-- `AspisRR.Table.RowDeliveredTranscriptPred` specialized to every row of
`ManySpend.MultiRpl`'s table (`AspisRR.Table.multiRowParams rows serialize`). -/
theorem multiRpl_row_deliveredTranscriptPred
    (rows : Fin m → Multi.Row pivot F E)
    (serialize : PVSim.Causal.Serializer8)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (StmtOK : AspisRR.Public → Prop) (n : Nat) :
    AspisRR.Table.RowDeliveredTranscriptPred
      (AspisRR.Table.multiRowParams rows serialize)
      (ManySpend.RplPrem.toInput parse) StmtOK n :=
  row_deliveredTranscriptPred (AspisRR.Table.multiRowParams rows serialize) parse StmtOK n

/-- Immediate corollary: `AspisRR.FixB.DeliveredTranscriptPred` for `ManySpend.MultiRpl.provider`
at `absLabels` (length `m * 10464`) and arbitrary `extra`. -/
theorem multiRpl_deliveredTranscriptPred
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (StmtOK : AspisRR.Public → Prop) (n : Nat) (extra : List State) :
    AspisRR.FixB.DeliveredTranscriptPred
      (ManySpend.MultiRpl.provider rows fallback entry side initial simInitial cost charges
        serialize exposed)
      (ManySpend.RplPrem.toInput parse) StmtOK n
      (AspisRR.Table.absLabels
        (AspisRR.Table.multiRowParams rows serialize)
        (ManySpend.MultiRpl.provider rows fallback entry side initial simInitial cost charges
          serialize exposed)
        (AspisRR.Table.multiRowDispatch rows fallback entry side initial simInitial cost charges
          serialize exposed))
      extra :=
  AspisRR.Table.abs_deliveredTranscriptPred_of_row
    (AspisRR.Table.multiRowParams rows serialize)
    (ManySpend.MultiRpl.provider rows fallback entry side initial simInitial cost charges
      serialize exposed)
    (AspisRR.Table.multiRowDispatch rows fallback entry side initial simInitial cost charges
      serialize exposed)
    (ManySpend.RplPrem.toInput parse) StmtOK n extra
    (multiRpl_row_deliveredTranscriptPred rows serialize parse StmtOK n)

end RowPred
end ManySpend.MultiRpl.RowPred
end

#print axioms ManySpend.MultiRpl.RowPred.row_deliveredTranscriptPred
#print axioms ManySpend.MultiRpl.RowPred.multiRpl_row_deliveredTranscriptPred
#print axioms ManySpend.MultiRpl.RowPred.multiRpl_deliveredTranscriptPred
