import AspisRRSeam3Generic
import AspisRRTableDispatch
import AspisRRTableB4Defs

/-! Abstract table-provider prefix objects (`tbl7`, Part 1):
`tablePriorReadsOf`, `tableEarlierPatchesOf`, `tableRowOf`, `tableViewOf`,
`tableDigOf`, `tablePubInfo`, plus `callPrefixRawReads_subset_tablePriorReadsOf`,
`anchor_mem_tablePriorReadsOf`, and `tablePubInfo_extract`. -/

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

abbrev DrawP (TSeed : Type) :=
  HonestCall.Draw Unit Bytes State TSeed

abbrev EnvP (F TSeed : Type) :=
  HonestCall.Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit TSeed

abbrev CampP (F : Type) :=
  HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit

section PrefixDefs
variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

/-- Raw oracle reads strictly before call `owner`, plus the call's own anchor `x.pubBytes`
when call `owner` is reached and allowed. -/
def tablePriorReadsOf
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed) : List Bytes :=
  let d := td.draw table real sim
  let z := callPrefixRun T Env () C owner.val d
  let raw := callPrefixRawReads T Env () C owner.val d
  match z.result with
  | .inl _ => raw
  | .inr h =>
    if @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) then
      (T.base.publicOf d.family h.c h.r).pubBytes :: raw
    else raw

/-- Addresses patched strictly before call `owner`. -/
def tableEarlierPatchesOf
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed) : List Bytes :=
  (callPrefixRun T Env () C owner.val (td.draw table real sim)).final.patches.map Prod.fst

/-- Row index dispatched by `rd.lookup` at the statement reached by `callPrefixRun`,
or `defaultRow` if call `owner` is not reached. -/
def tableRowOf
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed) (defaultRow : Fin m)
    (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed) : Fin m :=
  let d := td.draw table real sim
  match (callPrefixRun T Env () C owner.val d).result with
  | .inl _ => defaultRow
  | .inr h => rd.lookup (T.base.publicOf d.family h.c h.r)

/-- Public view presented to row `rd.lookup x` at call `owner`, or `defaultView` if unreached. -/
def tableViewOf
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed) (defaultView : PublicView)
    (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed) : PublicView :=
  let d := td.draw table real sim
  match (callPrefixRun T Env () C owner.val d).result with
  | .inl _ => defaultView
  | .inr h =>
    let x := T.base.publicOf d.family h.c h.r
    let p := prm (rd.lookup x)
    adapterView p.variant p.available x h.ss

/-- Effective anchor answer at `x.pubBytes` when call `owner` is reached and allowed, else `0`. -/
def tableDigOf
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed) : State :=
  let d := td.draw table real sim
  let z := callPrefixRun T Env () C owner.val d
  match z.result with
  | .inl _ => 0
  | .inr h =>
    if @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) then
      effective z.final.patches d.oracle (T.base.publicOf d.family h.c h.r).pubBytes
    else 0

/-- Publishing metadata extracted from `callPrefixRun` and `rowCallDraw` at `(owner, table, real, sim)`. -/
def tablePubInfo
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed) :
    Option (Fin PTOP.CallLawPivot.K × PVSim.Causal.Publication × List (Bytes × State) × TreeReader) :=
  let d := td.draw table real sim
  let z := callPrefixRun T Env () C owner.val d
  match z.result with
  | .inl _ => none
  | .inr h =>
    if @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) then
      let x := T.base.publicOf d.family h.c h.r
      let row := rd.lookup x
      let p := prm row
      let v := adapterView p.variant p.available x h.ss
      let rseed := rd.proj row (sim owner)
      let dig := effective z.final.patches d.oracle x.pubBytes
      match rowCallDraw p v rseed.simCoins dig rseed.publicTape with
      | .inr (some (j, pub, replay)) =>
        let before := finiteReader
          (publicTRPositions (decodePublic40 (publicTCReader (rseed.publicTape j).tc)).queries)
          (rseed.publicTape j).tr
        some (j, pub, replay, before)
      | _ => none
    else none

theorem callPrefixRawReads_subset_tablePriorReadsOf
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed) :
    ∀ q ∈ callPrefixRawReads T Env () C owner.val (td.draw table real sim),
      q ∈ tablePriorReadsOf T Env C td owner table real sim := by
  intro q hq
  unfold tablePriorReadsOf
  dsimp only
  cases (callPrefixRun T Env () C owner.val (td.draw table real sim)).result with
  | inl _ => exact hq
  | inr h =>
    dsimp only
    split_ifs
    · exact List.mem_cons_of_mem _ hq
    · exact hq

theorem anchor_mem_tablePriorReadsOf
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed)
    (h : Halt AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit WalletStore WalletStore)
    (hres : (callPrefixRun T Env () C owner.val (td.draw table real sim)).result = .inr h)
    (hal : @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) = true) :
    (T.base.publicOf (td.draw table real sim).family h.c h.r).pubBytes ∈
      tablePriorReadsOf T Env C td owner table real sim := by
  unfold tablePriorReadsOf
  dsimp only
  rw [hres]
  dsimp only
  rw [hal]
  simp

theorem tablePubInfo_extract
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication)
    (replay : List (Bytes × State)) (before : TreeReader)
    (hinfo : tablePubInfo prm T rd Env C td owner table real sim = some (j, pub, replay, before)) :
    let d := td.draw table real sim
    let z := callPrefixRun T Env () C owner.val d
    ∃ h,
      z.result = .inr h ∧
      @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) = true ∧
      let x := T.base.publicOf d.family h.c h.r
      let row := rd.lookup x
      let p := prm row
      let rseed := rd.proj row (sim owner)
      rowCallDraw p (adapterView p.variant p.available x h.ss) rseed.simCoins
        (effective z.final.patches d.oracle x.pubBytes) rseed.publicTape =
        .inr (some (j, pub, replay)) ∧
      before = finiteReader
        (publicTRPositions (decodePublic40 (publicTCReader (rseed.publicTape j).tc)).queries)
        (rseed.publicTape j).tr := by
  unfold tablePubInfo at hinfo
  dsimp only at hinfo
  cases hres : (callPrefixRun T Env () C owner.val (td.draw table real sim)).result with
  | inl _ => rw [hres] at hinfo; cases hinfo
  | inr h =>
    rw [hres] at hinfo
    dsimp only at hinfo
    cases hal : @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) with
    | false => simp only [hal, Bool.false_eq_true, ↓reduceIte] at hinfo; cases hinfo
    | true =>
      simp only [hal, ↓reduceIte] at hinfo
      let d := td.draw table real sim
      let z := callPrefixRun T Env () C owner.val d
      let x := T.base.publicOf d.family h.c h.r
      let row := rd.lookup x
      let p := prm row
      let rseed := rd.proj row (sim owner)
      cases hcd : rowCallDraw p (adapterView p.variant p.available x h.ss) rseed.simCoins
          (effective z.final.patches d.oracle x.pubBytes) rseed.publicTape with
      | inl _ => rw [hcd] at hinfo; cases hinfo
      | inr opt =>
        rw [hcd] at hinfo
        cases opt with
        | none => cases hinfo
        | some triple =>
          rcases triple with ⟨j', pub', replay'⟩
          dsimp only at hinfo
          simp only [Option.some.injEq, Prod.mk.injEq] at hinfo
          rcases hinfo with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨h, hres, hal, hcd, rfl⟩

end PrefixDefs

end AspisRR.TablePrefix

#check @AspisRR.TablePrefix.tablePriorReadsOf
#check @AspisRR.TablePrefix.tableEarlierPatchesOf
#check @AspisRR.TablePrefix.tableRowOf
#check @AspisRR.TablePrefix.tableViewOf
#check @AspisRR.TablePrefix.tableDigOf
#check @AspisRR.TablePrefix.tablePubInfo
#check @AspisRR.TablePrefix.callPrefixRawReads_subset_tablePriorReadsOf
#check @AspisRR.TablePrefix.anchor_mem_tablePriorReadsOf
#check @AspisRR.TablePrefix.tablePubInfo_extract
#print axioms AspisRR.TablePrefix.callPrefixRawReads_subset_tablePriorReadsOf
#print axioms AspisRR.TablePrefix.anchor_mem_tablePriorReadsOf
#print axioms AspisRR.TablePrefix.tablePubInfo_extract
