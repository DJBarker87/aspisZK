import AspisRRTablePrefixIndep

/-! Abstract table-provider prefix locality in `table` (`tbl7`, Part 3):
for `a : ↥D` not read raw before call `owner`, `callPrefixRun`, `callPrefixRawReads`,
`tablePriorReadsOf`, `tableEarlierPatchesOf`, `tableRowOf`, and `tableViewOf` are
unchanged under `Function.update table a w` (and jointly with `replaceSeed`);
for `a.1 ∉ tablePriorReadsOf`, all six including `tableDigOf` and `tablePubInfo`
are unchanged under `Function.update table a w`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TablePrefix

open HonestCall HonestCall.Rev2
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
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealHidden AspisRR.RealSwap
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll7 AspisRR.FixB.Swap
open AspisRR.Seam.Generic AspisRR.Seam3.Generic
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4
open AspisRR.Table AspisRR.TableB4

attribute [local irreducible] callDraw execute treeTasks

section PrefixLocal
variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

theorem callPrefixRun_tableDraw_update
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → TSeed)
    (ha : a.1 ∉ callPrefixRawReads T Env () C owner.val (td.draw table real sim)) :
    let d' := td.draw (Function.update table a w) real sim
    let d := td.draw table real sim
    callPrefixRun T Env () C owner.val d' = callPrefixRun T Env () C owner.val d ∧
    callPrefixRawReads T Env () C owner.val d' = callPrefixRawReads T Env () C owner.val d := by
  intro d' d
  have hupd := tableDraw_update_oracle td table a w real sim
  dsimp only [d']
  rw [hupd]
  exact callPrefixRun_oracle_agree_raw T Env () C owner.val d (Function.update d.oracle a.1 w)
    (fun q hq => by
      have hne : q ≠ a.1 := fun h => ha (h ▸ hq)
      simp [Function.update, hne])

theorem callPrefixRun_tableDraw_replaceSeed_update
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real simRest : Fin calls → TSeed) (seed : TSeed)
    (ha : a.1 ∉ callPrefixRawReads T Env () C owner.val (td.draw table real simRest)) :
    let d' := td.draw (Function.update table a w) real (replaceSeed simRest owner seed)
    let d := td.draw table real simRest
    callPrefixRun T Env () C owner.val d' = callPrefixRun T Env () C owner.val d ∧
    callPrefixRawReads T Env () C owner.val d' = callPrefixRawReads T Env () C owner.val d := by
  intro d' d
  have ⟨h1, h2⟩ :=
    callPrefixRun_tableDraw_replaceSeed T Env C td owner (Function.update table a w) real simRest seed
  have ⟨h3, h4⟩ := callPrefixRun_tableDraw_update T Env C td owner table a w real simRest ha
  exact ⟨h1.trans h3, h2.trans h4⟩

theorem tablePriorReadsOf_update_raw
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → TSeed)
    (ha : a.1 ∉ callPrefixRawReads T Env () C owner.val (td.draw table real sim)) :
    tablePriorReadsOf T Env C td owner (Function.update table a w) real sim =
      tablePriorReadsOf T Env C td owner table real sim := by
  have ⟨hpre, hraw⟩ := callPrefixRun_tableDraw_update T Env C td owner table a w real sim ha
  unfold tablePriorReadsOf
  dsimp only
  rw [hpre, hraw]

theorem tablePriorReadsOf_update
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → TSeed)
    (ha : a.1 ∉ tablePriorReadsOf T Env C td owner table real sim) :
    tablePriorReadsOf T Env C td owner (Function.update table a w) real sim =
      tablePriorReadsOf T Env C td owner table real sim :=
  tablePriorReadsOf_update_raw T Env C td owner table a w real sim
    (fun h => ha (callPrefixRawReads_subset_tablePriorReadsOf T Env C td owner table real sim a.1 h))

theorem tableEarlierPatchesOf_update_raw
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → TSeed)
    (ha : a.1 ∉ callPrefixRawReads T Env () C owner.val (td.draw table real sim)) :
    tableEarlierPatchesOf T Env C td owner (Function.update table a w) real sim =
      tableEarlierPatchesOf T Env C td owner table real sim := by
  unfold tableEarlierPatchesOf
  rw [(callPrefixRun_tableDraw_update T Env C td owner table a w real sim ha).1]

theorem tableEarlierPatchesOf_update
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → TSeed)
    (ha : a.1 ∉ tablePriorReadsOf T Env C td owner table real sim) :
    tableEarlierPatchesOf T Env C td owner (Function.update table a w) real sim =
      tableEarlierPatchesOf T Env C td owner table real sim :=
  tableEarlierPatchesOf_update_raw T Env C td owner table a w real sim
    (fun h => ha (callPrefixRawReads_subset_tablePriorReadsOf T Env C td owner table real sim a.1 h))

theorem tableRowOf_update_raw
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed) (defaultRow : Fin m)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → TSeed)
    (ha : a.1 ∉ callPrefixRawReads T Env () C owner.val (td.draw table real sim)) :
    tableRowOf prm T rd Env C td defaultRow owner (Function.update table a w) real sim =
      tableRowOf prm T rd Env C td defaultRow owner table real sim := by
  have hpre := (callPrefixRun_tableDraw_update T Env C td owner table a w real sim ha).1
  unfold tableRowOf
  dsimp only
  rw [hpre]

theorem tableRowOf_update
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed) (defaultRow : Fin m)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → TSeed)
    (ha : a.1 ∉ tablePriorReadsOf T Env C td owner table real sim) :
    tableRowOf prm T rd Env C td defaultRow owner (Function.update table a w) real sim =
      tableRowOf prm T rd Env C td defaultRow owner table real sim :=
  tableRowOf_update_raw prm T rd Env C td defaultRow owner table a w real sim
    (fun h => ha (callPrefixRawReads_subset_tablePriorReadsOf T Env C td owner table real sim a.1 h))

theorem tableViewOf_update_raw
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed) (defaultView : PublicView)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → TSeed)
    (ha : a.1 ∉ callPrefixRawReads T Env () C owner.val (td.draw table real sim)) :
    tableViewOf prm T rd Env C td defaultView owner (Function.update table a w) real sim =
      tableViewOf prm T rd Env C td defaultView owner table real sim := by
  have hpre := (callPrefixRun_tableDraw_update T Env C td owner table a w real sim ha).1
  unfold tableViewOf
  dsimp only
  rw [hpre]

theorem tableViewOf_update
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed) (defaultView : PublicView)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → TSeed)
    (ha : a.1 ∉ tablePriorReadsOf T Env C td owner table real sim) :
    tableViewOf prm T rd Env C td defaultView owner (Function.update table a w) real sim =
      tableViewOf prm T rd Env C td defaultView owner table real sim :=
  tableViewOf_update_raw prm T rd Env C td defaultView owner table a w real sim
    (fun h => ha (callPrefixRawReads_subset_tablePriorReadsOf T Env C td owner table real sim a.1 h))

theorem tableDigOf_update
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → TSeed)
    (ha : a.1 ∉ tablePriorReadsOf T Env C td owner table real sim) :
    tableDigOf T Env C td owner (Function.update table a w) real sim =
      tableDigOf T Env C td owner table real sim := by
  have ha_raw : a.1 ∉ callPrefixRawReads T Env () C owner.val (td.draw table real sim) :=
    fun h => ha (callPrefixRawReads_subset_tablePriorReadsOf T Env C td owner table real sim a.1 h)
  have hpre := (callPrefixRun_tableDraw_update T Env C td owner table a w real sim ha_raw).1
  unfold tableDigOf
  dsimp only
  rw [hpre]
  cases hres : (callPrefixRun T Env () C owner.val (td.draw table real sim)).result with
  | inl _ => rfl
  | inr h =>
    dsimp only
    cases hal : @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) with
    | false => simp only [hal, Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [hal, ↓reduceIte]
      have hanc := anchor_mem_tablePriorReadsOf T Env C td owner table real sim h hres hal
      have hne : (T.base.publicOf (td.draw table real sim).family h.c h.r).pubBytes ≠ a.1 :=
        fun heq => ha (heq ▸ hanc)
      have hor_x :
          (td.draw (Function.update table a w) real sim).oracle
            (T.base.publicOf (td.draw table real sim).family h.c h.r).pubBytes =
          (td.draw table real sim).oracle
            (T.base.publicOf (td.draw table real sim).family h.c h.r).pubBytes := by
        rw [tableDraw_update_oracle]
        dsimp only
        simp [Function.update, hne]
      unfold effective
      cases findPatch (callPrefixRun T Env () C owner.val (td.draw table real sim)).final.patches
          (T.base.publicOf (td.draw table real sim).family h.c h.r).pubBytes with
      | none => exact hor_x
      | some _ => rfl

theorem tablePubInfo_update
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → TSeed)
    (ha : a.1 ∉ tablePriorReadsOf T Env C td owner table real sim) :
    tablePubInfo prm T rd Env C td owner (Function.update table a w) real sim =
      tablePubInfo prm T rd Env C td owner table real sim := by
  have ha_raw : a.1 ∉ callPrefixRawReads T Env () C owner.val (td.draw table real sim) :=
    fun h => ha (callPrefixRawReads_subset_tablePriorReadsOf T Env C td owner table real sim a.1 h)
  have hpre := (callPrefixRun_tableDraw_update T Env C td owner table a w real sim ha_raw).1
  unfold tablePubInfo
  dsimp only
  rw [hpre]
  cases hres : (callPrefixRun T Env () C owner.val (td.draw table real sim)).result with
  | inl _ => rfl
  | inr h =>
    dsimp only
    cases hal : @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) with
    | false => simp only [hal, Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [hal, ↓reduceIte]
      have hanc := anchor_mem_tablePriorReadsOf T Env C td owner table real sim h hres hal
      have hne : (T.base.publicOf (td.draw table real sim).family h.c h.r).pubBytes ≠ a.1 :=
        fun heq => ha (heq ▸ hanc)
      have hor_x :
          (td.draw (Function.update table a w) real sim).oracle
            (T.base.publicOf (td.draw table real sim).family h.c h.r).pubBytes =
          (td.draw table real sim).oracle
            (T.base.publicOf (td.draw table real sim).family h.c h.r).pubBytes := by
        rw [tableDraw_update_oracle]
        dsimp only
        simp [Function.update, hne]
      have heff :
          effective (callPrefixRun T Env () C owner.val (td.draw table real sim)).final.patches
            (td.draw (Function.update table a w) real sim).oracle
            (T.base.publicOf (td.draw table real sim).family h.c h.r).pubBytes =
          effective (callPrefixRun T Env () C owner.val (td.draw table real sim)).final.patches
            (td.draw table real sim).oracle
            (T.base.publicOf (td.draw table real sim).family h.c h.r).pubBytes := by
        unfold effective
        cases findPatch (callPrefixRun T Env () C owner.val (td.draw table real sim)).final.patches
            (T.base.publicOf (td.draw table real sim).family h.c h.r).pubBytes with
        | none => exact hor_x
        | some _ => rfl
      rw [heff]

end PrefixLocal

end AspisRR.TablePrefix

#check @AspisRR.TablePrefix.callPrefixRun_tableDraw_update
#check @AspisRR.TablePrefix.callPrefixRun_tableDraw_replaceSeed_update
#check @AspisRR.TablePrefix.tablePriorReadsOf_update_raw
#check @AspisRR.TablePrefix.tablePriorReadsOf_update
#check @AspisRR.TablePrefix.tableEarlierPatchesOf_update_raw
#check @AspisRR.TablePrefix.tableEarlierPatchesOf_update
#check @AspisRR.TablePrefix.tableRowOf_update_raw
#check @AspisRR.TablePrefix.tableRowOf_update
#check @AspisRR.TablePrefix.tableViewOf_update_raw
#check @AspisRR.TablePrefix.tableViewOf_update
#check @AspisRR.TablePrefix.tableDigOf_update
#check @AspisRR.TablePrefix.tablePubInfo_update
#print axioms AspisRR.TablePrefix.callPrefixRun_tableDraw_update
#print axioms AspisRR.TablePrefix.callPrefixRun_tableDraw_replaceSeed_update
#print axioms AspisRR.TablePrefix.tablePriorReadsOf_update
#print axioms AspisRR.TablePrefix.tableEarlierPatchesOf_update
#print axioms AspisRR.TablePrefix.tableRowOf_update
#print axioms AspisRR.TablePrefix.tableViewOf_update
#print axioms AspisRR.TablePrefix.tableDigOf_update
#print axioms AspisRR.TablePrefix.tablePubInfo_update
