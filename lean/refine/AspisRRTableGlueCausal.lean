import AspisRRTableGlueSys
import AspisRRTableCoreLeaf
import AspisRRTablePrefixIndep

/-! Table-provider `hOwnerCausal` (`tbl8`, Part 4):
`tablePubInfo_replaceSeed_draw` extracts `rowCallDraw` at `(tableRowOf, tableViewOf, tableDigOf)`
and `rd.proj row seed`, and `table_hOwnerCausal` discharges the exact 3-conjunct `hOwnerCausal`
hypothesis of `earlier_below_root_patch_boundD_guarded_lawInd` via `core_leafStale`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableGlue

open HonestCall HonestCall.Rev2
open V1Close
open PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4
open AspisRR.Seam.Generic AspisRR.Seam3.Generic
open AspisRR.Table AspisRR.TableB4 AspisRR.TableCore AspisRR.TablePrefix

attribute [local irreducible] callDraw execute treeTasks

section TableCausal
variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

/-- If `tablePubInfo` at `replaceSeed simRest owner seed` returns `some (j, pub, replay, before)`,
then `rowCallDraw` at the `simRest`-determined `(tableRowOf, tableViewOf, tableDigOf)` and the
owner's seed projection `rd.proj row seed` returns `.inr (some (j, pub, replay))`. -/
theorem tablePubInfo_replaceSeed_draw
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (defaultRow : Fin m) (defaultView : PublicView)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → TSeed) (seed : TSeed)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication)
    (replay : List (Bytes × State)) (before : TreeReader)
    (hinfo : tablePubInfo prm T rd Env C td owner table real (replaceSeed simRest owner seed) =
      some (j, pub, replay, before)) :
    let row := tableRowOf prm T rd Env C td defaultRow owner table real simRest
    let rseed := rd.proj row seed
    rowCallDraw (prm row)
      (tableViewOf prm T rd Env C td defaultView owner table real simRest)
      rseed.simCoins
      (tableDigOf T Env C td owner table real simRest)
      rseed.publicTape = .inr (some (j, pub, replay)) := by
  rw [tablePubInfo_replaceSeed prm T rd Env C td owner table real simRest seed] at hinfo
  dsimp only at hinfo
  cases hres : (callPrefixRun T Env () C owner.val (td.draw table real simRest)).result with
  | inl _ => rw [hres] at hinfo; cases hinfo
  | inr h =>
    rw [hres] at hinfo
    dsimp only at hinfo
    cases hal : @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) with
    | false => simp only [hal, Bool.false_eq_true, ↓reduceIte] at hinfo; cases hinfo
    | true =>
      simp only [hal, ↓reduceIte] at hinfo
      have hrow : tableRowOf prm T rd Env C td defaultRow owner table real simRest =
          rd.lookup (T.base.publicOf (td.draw table real simRest).family h.c h.r) := by
        unfold tableRowOf; dsimp only; rw [hres]
      have hview : tableViewOf prm T rd Env C td defaultView owner table real simRest =
          let x := T.base.publicOf (td.draw table real simRest).family h.c h.r
          let p := prm (rd.lookup x)
          adapterView p.variant p.available x h.ss := by
        unfold tableViewOf; dsimp only; rw [hres]
      have hdig : tableDigOf T Env C td owner table real simRest =
          effective (callPrefixRun T Env () C owner.val (td.draw table real simRest)).final.patches
            (td.draw table real simRest).oracle
            (T.base.publicOf (td.draw table real simRest).family h.c h.r).pubBytes := by
        unfold tableDigOf; dsimp only; rw [hres]; simp only [hal, ↓reduceIte]
      dsimp only
      rw [hrow, hview, hdig]
      generalize hcd : rowCallDraw
          (prm (rd.lookup (T.base.publicOf (td.draw table real simRest).family h.c h.r)))
          (adapterView
            (prm (rd.lookup (T.base.publicOf (td.draw table real simRest).family h.c h.r))).variant
            (prm (rd.lookup (T.base.publicOf (td.draw table real simRest).family h.c h.r))).available
            (T.base.publicOf (td.draw table real simRest).family h.c h.r) h.ss)
          (rd.proj (rd.lookup (T.base.publicOf (td.draw table real simRest).family h.c h.r)) seed).simCoins
          (effective (callPrefixRun T Env () C owner.val (td.draw table real simRest)).final.patches
            (td.draw table real simRest).oracle
            (T.base.publicOf (td.draw table real simRest).family h.c h.r).pubBytes)
          (rd.proj (rd.lookup (T.base.publicOf (td.draw table real simRest).family h.c h.r)) seed).publicTape =
          res at hinfo
      cases res with
      | inl _ => cases hinfo
      | inr opt =>
        cases opt with
        | none => cases hinfo
        | some tri =>
          rcases tri with ⟨j', pub', replay'⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hinfo
          rcases hinfo with ⟨rfl, rfl, rfl, _⟩
          rfl

/-- `hOwnerCausal` for `tableSlotSys` (exact shape of `earlier_below_root_patch_boundD_guarded_lawInd`
with `rowOf := tableRowOf`, `viewOf := tableViewOf`, `digOf := tableDigOf`, and `rd.proj`). -/
theorem table_hOwnerCausal
    (Env : EnvP F TSeed) (C : CampP F) (D : Finset Bytes) (calls Nr Pcap : Nat)
    (defaultState : State) (td : TableDraw D calls TSeed)
    (defaultRow : Fin m) (defaultView : PublicView)
    (hPriorLen : ∀ owner table real sim,
      (tablePriorReadsOf T Env C td owner table real sim).length ≤ Nr)
    (hPatchLen : ∀ owner table real sim,
      (tableEarlierPatchesOf T Env C td owner table real sim).length ≤ calls * Pcap)
    (hD_card : Nr + calls * Pcap < D.card) :
    ∀ (owner : Fin calls) (table : ↥D → State) (real simRest : Fin calls → TSeed) (seed : TSeed),
      let row := tableRowOf prm T rd Env C td defaultRow owner table real simRest
      let Pj := prm row
      let rseed := rd.proj row seed
      (tableSlotSys prm T rd Env C D calls defaultState td owner real
        (replaceSeed simRest owner seed)).priorReads table =
        tablePriorReadsOf T Env C td owner table real simRest ∧
      (tableSlotSys prm T rd Env C D calls defaultState td owner real
        (replaceSeed simRest owner seed)).earlierPatches table =
        tableEarlierPatchesOf T Env C td owner table real simRest ∧
      (LevelPriorHit (tableSlotSys prm T rd Env C D calls defaultState td owner real
        (replaceSeed simRest owner seed)) table 0 →
        ∃ z ∈ outputReads62 (callDraw pivot Pj.g Pj.base Pj.words Pj.layout Pj.tower Pj.ext
          Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
          (tableViewOf prm T rd Env C td defaultView owner table real simRest)
          rseed.simCoins
          (tableDigOf T Env C td owner table real simRest)
          id rseed.publicTape),
          z.1 ∈ tablePriorReadsOf T Env C td owner table real simRest ++
            tableEarlierPatchesOf T Env C td owner table real simRest) := by
  intro owner table real simRest seed
  have hpr : tablePriorReadsOf T Env C td owner table real (replaceSeed simRest owner seed) =
      tablePriorReadsOf T Env C td owner table real simRest :=
    tablePriorReadsOf_replaceSeed T Env C td owner table real simRest seed
  have hep : tableEarlierPatchesOf T Env C td owner table real (replaceSeed simRest owner seed) =
      tableEarlierPatchesOf T Env C td owner table real simRest :=
    tableEarlierPatchesOf_replaceSeed T Env C td owner table real simRest seed
  refine ⟨hpr, hep, ?_⟩
  intro hHit
  have hSeenLt :
      (tablePriorReadsOf T Env C td owner table real (replaceSeed simRest owner seed) ++
        tableEarlierPatchesOf T Env C td owner table real (replaceSeed simRest owner seed)).length <
        D.card := by
    rw [List.length_append, hpr, hep]
    have h1 := hPriorLen owner table real simRest
    have h2 := hPatchLen owner table real simRest
    omega
  obtain ⟨z, hz_mem, hz_seen⟩ := core_leafStale
    (prm (tableRowOf prm T rd Env C td defaultRow owner table real simRest))
    D defaultState
    (fun t => tablePubInfo prm T rd Env C td owner t real (replaceSeed simRest owner seed))
    (fun t => tablePriorReadsOf T Env C td owner t real (replaceSeed simRest owner seed))
    (fun t => tableEarlierPatchesOf T Env C td owner t real (replaceSeed simRest owner seed))
    table
    (tableViewOf prm T rd Env C td defaultView owner table real simRest)
    (rd.proj (tableRowOf prm T rd Env C td defaultRow owner table real simRest) seed).simCoins
    (tableDigOf T Env C td owner table real simRest)
    (rd.proj (tableRowOf prm T rd Env C td defaultRow owner table real simRest) seed).publicTape
    hSeenLt
    (fun j pub replay before hinfo =>
      tablePubInfo_replaceSeed_draw prm T rd Env C td defaultRow defaultView owner table
        real simRest seed j pub replay before hinfo)
    hHit
  rw [hpr, hep] at hz_seen
  exact ⟨z, hz_mem, hz_seen⟩

end TableCausal
end AspisRR.TableGlue

#check @AspisRR.TableGlue.tablePubInfo_replaceSeed_draw
#check @AspisRR.TableGlue.table_hOwnerCausal
#print axioms AspisRR.TableGlue.table_hOwnerCausal
