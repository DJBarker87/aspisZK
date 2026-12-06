import RplOpenCarrier
import RplOpenExec
import RplOpenMatch
import MultiSeed

/-! Per-row and table-union opening wrappers (`RplOpenLen`, `RplOpenCarrier`,
`RplOpenExec`, `RplOpenMatch`) for a table of protocols `P : Fin m → PublicProtocol pivot F E`.
Zero `m`-dependence in per-call bounds (`openings.length = 22`). -/

noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace ManySpend.MultiRpl.Openings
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
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3 AspisRR.BlitzAll7 AspisRR.Seam3.Provider
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.Rpl
open ManySpend.Rpl.B2c ManySpend.Rpl.B4 ManySpend.Rpl.Openings

section TableOpenings
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → PublicProtocol pivot F E)

/-- Per-row `callDraw_openings_length_eq_22` wrapper (`RplOpenLen`). -/
theorem row_callDraw_openings_length_eq_22 (row : Fin m)
    (v : PublicView) (pc : PC50) (dig : State)
    (tape : Multi.TapeFor P row)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot (P row).g (P row).base (P row).words (protocolLayout (P row))
      (P row).tower (P row).ext (P row).terminal (P row).queryPoint (P row).foldPoint
      (P row).earlyGuard (P row).traceGuard (P row).guard4 v pc dig id tape =
      .inr (some (j, pub, replay))) :
    pub.openings.length = 22 :=
  callDraw_openings_length_eq_22 pivot (P row).g (P row).base (P row).words (protocolLayout (P row))
    (P row).tower (P row).ext (P row).terminal (P row).queryPoint (P row).foldPoint
    (P row).earlyGuard (P row).traceGuard (P row).guard4 v pc dig tape j pub replay h

/-- Per-row `hOpenLen` wrapper (`RplOpenLen`). -/
theorem row_hOpenLen (row : Fin m) :
    ∀ v pc dig (tape : Multi.TapeFor P row) j pub replay,
      callDraw pivot (P row).g (P row).base (P row).words (protocolLayout (P row))
        (P row).tower (P row).ext (P row).terminal (P row).queryPoint (P row).foldPoint
        (P row).earlyGuard (P row).traceGuard (P row).guard4 v pc dig id tape =
        .inr (some (j, pub, replay)) →
      pub.openings.length ≤ 22 :=
  rpl_provider_hOpenLen pivot (P row).g (P row).base (P row).words (protocolLayout (P row))
    (P row).tower (P row).ext (P row).terminal (P row).queryPoint (P row).foldPoint
    (P row).earlyGuard (P row).traceGuard (P row).guard4

/-- Per-row `LeafAddrsInAttemptCarrier` wrapper (`RplOpenCarrier`). -/
theorem row_leafAddrsInAttemptCarrier (row : Fin m) :
    AspisRR.SeamCarrier.LeafAddrsInAttemptCarrier
      pivot (P row).g (P row).base (P row).words (protocolLayout (P row))
      (P row).tower (P row).ext (P row).terminal (P row).queryPoint (P row).foldPoint
      (P row).earlyGuard (P row).traceGuard (P row).guard4 :=
  rpl_leafAddrsInAttemptCarrier pivot (P row).g (P row).base (P row).words (protocolLayout (P row))
    (P row).tower (P row).ext (P row).terminal (P row).queryPoint (P row).foldPoint
    (P row).earlyGuard (P row).traceGuard (P row).guard4

/-- Table-wide union of per-row attempt address carriers. -/
def tableAttemptAddressCarrier : Finset Bytes :=
  Finset.univ.biUnion fun row : Fin m =>
    ManySpend.Rpl.attemptAddressCarrier pivot (P row).g (P row).base (P row).words
      (P row).tower (P row).ext (P row).terminal (P row).queryPoint (P row).foldPoint

/-- Every salted-leaf address of a published call at any row `row : Fin m` lies in
`tableAttemptAddressCarrier`. -/
theorem table_leafAddrsInAttemptCarrier (row : Fin m)
    (v : PublicView) (pc : PC50) (dig : State) (tape : Multi.TapeFor P row)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot (P row).g (P row).base (P row).words (protocolLayout (P row))
      (P row).tower (P row).ext (P row).terminal (P row).queryPoint (P row).foldPoint
      (P row).earlyGuard (P row).traceGuard (P row).guard4 v pc dig id tape =
      .inr (some (j, pub, replay)))
    (q : PVSim.Causal.QueryOpening8) (hq : q ∈ pub.openings) (t : Fin 3) :
    AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
      (opening q t).leaf.payload (opening q t).leaf.salt ∈ tableAttemptAddressCarrier P :=
  Finset.mem_biUnion.mpr ⟨row, Finset.mem_univ row,
    row_leafAddrsInAttemptCarrier P row v pc dig tape j pub replay h q hq t⟩

/-- Per-row `ExecuteReceiptsMatchTreeVal` wrapper (`RplOpenExec`). -/
theorem row_executeReceiptsMatchTreeVal_callDraw (row : Fin m) :
    ∀ v pc dig (tape : Multi.TapeFor P row) j pub replay,
      callDraw pivot (P row).g (P row).base (P row).words (protocolLayout (P row))
        (P row).tower (P row).ext (P row).terminal (P row).queryPoint (P row).foldPoint
        (P row).earlyGuard (P row).traceGuard (P row).guard4 v pc dig id tape =
        .inr (some (j, pub, replay)) →
      ∀ (K : Bytes → State) (before : TreeReader) (l r : State),
        (AspisRR.BlitzB2cW2.node l r, K (AspisRR.BlitzB2cW2.node l r)) ∈
          (execute K (treeTasks pub) before).2.map Prod.snd →
        ∃ (t : Fin 3) (q : PVSim.Causal.QueryOpening8) (k : Fin levelsPerCall),
          q ∈ pub.openings ∧
          AspisRR.BlitzB2cW2.node l r =
            treeNodeAddr K pub before (k.val + 1) t ((opening q t).position / 2 ^ (k.val + 1)) :=
  rpl_provider_executeReceiptsMatchTreeVal_callDraw pivot (P row).g (P row).base (P row).words
    (protocolLayout (P row)) (P row).tower (P row).ext (P row).terminal (P row).queryPoint
    (P row).foldPoint (P row).earlyGuard (P row).traceGuard (P row).guard4

/-- Per-row `CallDrawOpeningsMatch` wrapper (`RplOpenMatch`). -/
theorem row_callDrawOpeningsMatch (row : Fin m) :
    CallDrawOpeningsMatch pivot (P row).g (P row).base (P row).words (protocolLayout (P row))
      (P row).tower (P row).ext (P row).terminal (P row).queryPoint (P row).foldPoint
      (P row).earlyGuard (P row).traceGuard (P row).guard4 :=
  rpl_provider_callDrawOpeningsMatch pivot (P row).g (P row).base (P row).words
    (protocolLayout (P row)) (P row).tower (P row).ext (P row).terminal (P row).queryPoint
    (P row).foldPoint (P row).earlyGuard (P row).traceGuard (P row).guard4

end TableOpenings
end ManySpend.MultiRpl.Openings

#print axioms ManySpend.MultiRpl.Openings.row_callDraw_openings_length_eq_22
#print axioms ManySpend.MultiRpl.Openings.row_hOpenLen
#print axioms ManySpend.MultiRpl.Openings.row_leafAddrsInAttemptCarrier
#print axioms ManySpend.MultiRpl.Openings.table_leafAddrsInAttemptCarrier
#print axioms ManySpend.MultiRpl.Openings.row_executeReceiptsMatchTreeVal_callDraw
#print axioms ManySpend.MultiRpl.Openings.row_callDrawOpeningsMatch
