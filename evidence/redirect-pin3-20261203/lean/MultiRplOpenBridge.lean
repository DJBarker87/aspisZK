import AspisRRTableB4Defs
import AspisRRTableInst
import MultiRplB4Openings

/-! Bridge from privacy-lane per-row openings facts (`MultiRplB4Openings`, `RplOpenLen`,
`RplOpenMatch`, `RplOpenExec`, `RplOpenCarrier`) to the soundness-lane table-B4 glue
definitions (`AspisRRTableB4Defs`, `AspisRRTableB4Tree`, `AspisRRTableInst`).

Bridges:
0. `rplLeafCoordT` / `pubLeafAddrAtT` / `treeValT` / `treeNodeAddrT` = their
   `AspisRR.Seam3.Provider` counterparts (`rfl` for `rplLeafCoordT` and `pubLeafAddrAtT`;
   4-line structural induction for `treeValT` and `treeNodeAddrT`).
1. Open length 22 (`= 22` and `≤ 22`) for every row of `AspisRR.Table.multiRowParams`
   (and arbitrary `RowParams`).
2. `AspisRR.TableB4.RowCallDrawOpeningsMatch` for every row of `AspisRR.Table.multiRowParams`
   (and arbitrary `RowParams`).
3. `AspisRR.TableB4.TableExecuteReceiptsMatchTreeValOn` (valid-publication general form)
   and the per-row `rowCallDraw` form.
4. Leaf addresses in the row's `attemptAddressCarrier` and in the table union
   `tableAttemptAddressCarrier`. -/

noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace ManySpend.MultiRpl.OpenBridge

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
open AspisRR.Table AspisRR.TableB4
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.Rpl
open ManySpend.Rpl.B2c ManySpend.Rpl.B4 ManySpend.Rpl.Openings
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl.Openings

/-! ### 0. Textual-copy definitional / structural bridges -/

theorem rplLeafCoordT_eq_rplLeafCoord (tc : V1Close.ReplayTC → State) (p : Fin pathsPerCall) :
    AspisRR.TableB4.rplLeafCoordT tc p = AspisRR.Seam3.Provider.rplLeafCoord tc p := rfl

theorem pubLeafAddrAtT_eq_pubLeafAddrAt (pub : PVSim.Causal.Publication) (t : Fin 3) (pos : Nat) :
    AspisRR.TableB4.pubLeafAddrAtT pub t pos = AspisRR.Seam3.Provider.pubLeafAddrAt pub t pos := rfl

theorem treeValT_eq_treeVal (H : Bytes → State) (pub : PVSim.Causal.Publication)
    (before : TreeReader) :
    ∀ (l : Nat) (t : Fin 3) (pos : Nat),
      AspisRR.TableB4.treeValT H pub before l t pos =
        AspisRR.Seam3.Provider.treeVal H pub before l t pos
  | 0, _, _ => rfl
  | l + 1, t, pos => by
      simp only [AspisRR.TableB4.treeValT, AspisRR.Seam3.Provider.treeVal,
        treeValT_eq_treeVal H pub before l]

theorem treeNodeAddrT_eq_treeNodeAddr (H : Bytes → State) (pub : PVSim.Causal.Publication)
    (before : TreeReader) :
    ∀ (l : Nat) (t : Fin 3) (pos : Nat),
      AspisRR.TableB4.treeNodeAddrT H pub before l t pos =
        AspisRR.Seam3.Provider.treeNodeAddr H pub before l t pos
  | 0, _, _ => rfl
  | l + 1, t, pos => by
      simp only [AspisRR.TableB4.treeNodeAddrT, AspisRR.Seam3.Provider.treeNodeAddr,
        treeValT_eq_treeVal H pub before l]

/-! ### 1–4. Soundness-lane table-B4 glue hypotheses -/

section TableBridge

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}

/-- (1a) Open length `= 22` for any `RowParams`. -/
theorem rowParams_openings_length_eq_22 (p : RowParams pivot F E)
    (v : PublicView) (pc : PC50) (dig : State) (tape : RowTape p)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : rowCallDraw p v pc dig tape = .inr (some (j, pub, replay))) :
    pub.openings.length = 22 :=
  callDraw_openings_length_eq_22 pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
    p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4 v pc dig tape j pub replay h

/-- (1b) Open length `= 22` for every row of `AspisRR.Table.multiRowParams`. -/
theorem multiRow_openings_length_eq_22
    (rows : Fin m → Multi.Row pivot F E) (serialize : PVSim.Causal.Serializer8)
    (row : Fin m) (v : PublicView) (pc : PC50) (dig : State)
    (tape : RowTape (multiRowParams rows serialize row))
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : rowCallDraw (multiRowParams rows serialize row) v pc dig tape =
      .inr (some (j, pub, replay))) :
    pub.openings.length = 22 :=
  ManySpend.MultiRpl.Openings.row_callDraw_openings_length_eq_22
    (MultiTable.protocols rows) row v pc dig tape j pub replay h

/-- (1c) Open length `≤ 22` (`hOpenLen`) for every row of `AspisRR.Table.multiRowParams`. -/
theorem multiRow_hOpenLen
    (rows : Fin m → Multi.Row pivot F E) (serialize : PVSim.Causal.Serializer8)
    (row : Fin m) :
    ∀ v pc dig (tape : RowTape (multiRowParams rows serialize row)) j pub replay,
      rowCallDraw (multiRowParams rows serialize row) v pc dig tape =
        .inr (some (j, pub, replay)) →
      pub.openings.length ≤ 22 :=
  ManySpend.MultiRpl.Openings.row_hOpenLen (MultiTable.protocols rows) row

/-- (2a) `AspisRR.TableB4.RowCallDrawOpeningsMatch` for any `RowParams`. -/
theorem rowParams_callDrawOpeningsMatch (p : RowParams pivot F E) :
    AspisRR.TableB4.RowCallDrawOpeningsMatch p :=
  rpl_provider_callDrawOpeningsMatch pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
    p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4

/-- (2b) `AspisRR.TableB4.RowCallDrawOpeningsMatch` for every row of
`AspisRR.Table.multiRowParams`. -/
theorem multiRow_callDrawOpeningsMatch
    (rows : Fin m → Multi.Row pivot F E) (serialize : PVSim.Causal.Serializer8)
    (row : Fin m) :
    AspisRR.TableB4.RowCallDrawOpeningsMatch (multiRowParams rows serialize row) :=
  ManySpend.MultiRpl.Openings.row_callDrawOpeningsMatch (MultiTable.protocols rows) row

/-- (3a) `AspisRR.TableB4.TableExecuteReceiptsMatchTreeValOn` (valid-publication general form),
bridged from `ManySpend.Rpl.Openings.rpl_executeReceiptsMatchTreeValValid`. -/
theorem table_executeReceiptsMatchTreeValOn :
    AspisRR.TableB4.TableExecuteReceiptsMatchTreeValOn := by
  intro K before pub l r hB hCoh hmem
  obtain ⟨t, q, k, hq, heq⟩ :=
    ManySpend.Rpl.Openings.rpl_executeReceiptsMatchTreeValValid K before pub l r hB hCoh hmem
  exact ⟨t, q, k, hq, heq.trans (treeNodeAddrT_eq_treeNodeAddr K pub before (k.val + 1) t _).symm⟩

/-- (3b) Per-row `rowCallDraw` form of `ExecuteReceiptsMatchTreeVal` targeting `treeNodeAddrT`,
for every row of `AspisRR.Table.multiRowParams`. -/
theorem multiRow_executeReceiptsMatchTreeVal_callDraw
    (rows : Fin m → Multi.Row pivot F E) (serialize : PVSim.Causal.Serializer8)
    (row : Fin m) :
    ∀ v pc dig (tape : RowTape (multiRowParams rows serialize row)) j pub replay,
      rowCallDraw (multiRowParams rows serialize row) v pc dig tape =
        .inr (some (j, pub, replay)) →
      ∀ (K : Bytes → State) (before : TreeReader) (l r : State),
        (AspisRR.BlitzB2cW2.node l r, K (AspisRR.BlitzB2cW2.node l r)) ∈
          (execute K (treeTasks pub) before).2.map Prod.snd →
        ∃ (t : Fin 3) (q : PVSim.Causal.QueryOpening8) (k : Fin levelsPerCall),
          q ∈ pub.openings ∧
          AspisRR.BlitzB2cW2.node l r =
            AspisRR.TableB4.treeNodeAddrT K pub before (k.val + 1) t
              ((opening q t).position / 2 ^ (k.val + 1)) := by
  intro v pc dig tape j pub replay h K before l r hmem
  obtain ⟨t, q, k, hq, heq⟩ :=
    ManySpend.MultiRpl.Openings.row_executeReceiptsMatchTreeVal_callDraw
      (MultiTable.protocols rows) row v pc dig tape j pub replay h K before l r hmem
  exact ⟨t, q, k, hq, heq.trans (treeNodeAddrT_eq_treeNodeAddr K pub before (k.val + 1) t _).symm⟩

/-- (4a) Leaf addresses in the row's attempt carrier for any `RowParams`. -/
theorem rowParams_leafAddrsInAttemptCarrier (p : RowParams pivot F E) :
    ∀ v pc dig (tape : RowTape p) j pub replay,
      rowCallDraw p v pc dig tape = .inr (some (j, pub, replay)) →
      ∀ q ∈ pub.openings, ∀ t : Fin 3,
        AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
          (opening q t).leaf.payload (opening q t).leaf.salt ∈
          ManySpend.Rpl.attemptAddressCarrier pivot p.g p.base p.words p.tower p.ext p.terminal
            p.queryPoint p.foldPoint :=
  rpl_leafAddrsInAttemptCarrier pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
    p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4

/-- (4b) Leaf addresses in the row's attempt carrier for every row of
`AspisRR.Table.multiRowParams`. -/
theorem multiRow_leafAddrsInAttemptCarrier
    (rows : Fin m → Multi.Row pivot F E) (serialize : PVSim.Causal.Serializer8)
    (row : Fin m) :
    ∀ v pc dig (tape : RowTape (multiRowParams rows serialize row)) j pub replay,
      rowCallDraw (multiRowParams rows serialize row) v pc dig tape =
        .inr (some (j, pub, replay)) →
      ∀ q ∈ pub.openings, ∀ t : Fin 3,
        AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
          (opening q t).leaf.payload (opening q t).leaf.salt ∈
          ManySpend.Rpl.attemptAddressCarrier pivot
            (multiRowParams rows serialize row).g (multiRowParams rows serialize row).base
            (multiRowParams rows serialize row).words (multiRowParams rows serialize row).tower
            (multiRowParams rows serialize row).ext (multiRowParams rows serialize row).terminal
            (multiRowParams rows serialize row).queryPoint
            (multiRowParams rows serialize row).foldPoint :=
  ManySpend.MultiRpl.Openings.row_leafAddrsInAttemptCarrier (MultiTable.protocols rows) row

/-- (4c) Leaf addresses in the table-union attempt carrier
`ManySpend.MultiRpl.Openings.tableAttemptAddressCarrier (MultiTable.protocols rows)`
for every row of `AspisRR.Table.multiRowParams`. -/
theorem multiRow_table_leafAddrsInAttemptCarrier
    (rows : Fin m → Multi.Row pivot F E) (serialize : PVSim.Causal.Serializer8)
    (row : Fin m)
    (v : PublicView) (pc : PC50) (dig : State)
    (tape : RowTape (multiRowParams rows serialize row))
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : rowCallDraw (multiRowParams rows serialize row) v pc dig tape =
      .inr (some (j, pub, replay)))
    (q : PVSim.Causal.QueryOpening8) (hq : q ∈ pub.openings) (t : Fin 3) :
    AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
      (opening q t).leaf.payload (opening q t).leaf.salt ∈
      ManySpend.MultiRpl.Openings.tableAttemptAddressCarrier (MultiTable.protocols rows) :=
  ManySpend.MultiRpl.Openings.table_leafAddrsInAttemptCarrier
    (MultiTable.protocols rows) row v pc dig tape j pub replay h q hq t

end TableBridge

end ManySpend.MultiRpl.OpenBridge

#print axioms ManySpend.MultiRpl.OpenBridge.rplLeafCoordT_eq_rplLeafCoord
#print axioms ManySpend.MultiRpl.OpenBridge.treeNodeAddrT_eq_treeNodeAddr
#print axioms ManySpend.MultiRpl.OpenBridge.rowParams_openings_length_eq_22
#print axioms ManySpend.MultiRpl.OpenBridge.multiRow_openings_length_eq_22
#print axioms ManySpend.MultiRpl.OpenBridge.multiRow_hOpenLen
#print axioms ManySpend.MultiRpl.OpenBridge.rowParams_callDrawOpeningsMatch
#print axioms ManySpend.MultiRpl.OpenBridge.multiRow_callDrawOpeningsMatch
#print axioms ManySpend.MultiRpl.OpenBridge.table_executeReceiptsMatchTreeValOn
#print axioms ManySpend.MultiRpl.OpenBridge.multiRow_executeReceiptsMatchTreeVal_callDraw
#print axioms ManySpend.MultiRpl.OpenBridge.rowParams_leafAddrsInAttemptCarrier
#print axioms ManySpend.MultiRpl.OpenBridge.multiRow_leafAddrsInAttemptCarrier
#print axioms ManySpend.MultiRpl.OpenBridge.multiRow_table_leafAddrsInAttemptCarrier
