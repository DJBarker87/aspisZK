import AspisRRTableGlueCausal

/-! Table-provider `hLeafSelfColl` (`tbl8`, Part 5):
`table_hLeafSelfColl` discharges the exact `hLeafSelfColl` hypothesis of
`earlier_below_root_patch_boundD_guarded_lawInd` (with `leafCoord := rplLeafCoordT`
and `rowOf := tableRowOf`) via `core_leafSelfColl` and `tablePubInfo_replaceSeed_draw`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableGlue

open HonestCall HonestCall.Rev2
open V1Close
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4
open AspisRR.Table AspisRR.TableB4 AspisRR.TableCore AspisRR.TablePrefix

attribute [local irreducible] callDraw execute treeTasks

section TableLeaf
variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

/-- `hLeafSelfColl` for `tableSlotSys` (exact shape of `earlier_below_root_patch_boundD_guarded_lawInd`
with `leafCoord := rplLeafCoordT`, `rowOf := tableRowOf`, and `rd.proj`). -/
theorem table_hLeafSelfColl
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (hMatch : ∀ row : Fin m, RowCallDrawOpeningsMatch (prm row))
    (Env : EnvP F TSeed) (C : CampP F) (D : Finset Bytes) (calls : Nat)
    (defaultState : State) (td : TableDraw D calls TSeed)
    (defaultRow : Fin m) (defaultView : PublicView) :
    ∀ (owner : Fin calls) (table : ↥D → State) (real simRest : Fin calls → TSeed) (seed : TSeed),
      let row := tableRowOf prm T rd Env C td defaultRow owner table real simRest
      let tape := (rd.proj row seed).publicTape
      LevelSelfColl (tableSlotSys prm T rd Env C D calls defaultState td owner real
        (replaceSeed simRest owner seed)) table 0 →
      ∃ (k : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
        rplLeafCoordT (tape k).tc p₁ ≠ rplLeafCoordT (tape k).tc p₂ ∧
        (tape k).tr (rplLeafCoordT (tape k).tc p₁) =
        (tape k).tr (rplLeafCoordT (tape k).tc p₂) := by
  intro owner table real simRest seed
  dsimp only
  intro hColl
  exact core_leafSelfColl
    (prm (tableRowOf prm T rd Env C td defaultRow owner table real simRest))
    hBytesInj
    (hMatch (tableRowOf prm T rd Env C td defaultRow owner table real simRest))
    D defaultState
    (fun t => tablePubInfo prm T rd Env C td owner t real (replaceSeed simRest owner seed))
    (fun t => tablePriorReadsOf T Env C td owner t real (replaceSeed simRest owner seed))
    (fun t => tableEarlierPatchesOf T Env C td owner t real (replaceSeed simRest owner seed))
    table
    (tableViewOf prm T rd Env C td defaultView owner table real simRest)
    (rd.proj (tableRowOf prm T rd Env C td defaultRow owner table real simRest) seed).simCoins
    (tableDigOf T Env C td owner table real simRest)
    (rd.proj (tableRowOf prm T rd Env C td defaultRow owner table real simRest) seed).publicTape
    (fun j pub replay before hinfo =>
      tablePubInfo_replaceSeed_draw prm T rd Env C td defaultRow defaultView owner table
        real simRest seed j pub replay before hinfo)
    hColl

end TableLeaf
end AspisRR.TableGlue

#check @AspisRR.TableGlue.table_hLeafSelfColl
#print axioms AspisRR.TableGlue.table_hLeafSelfColl
