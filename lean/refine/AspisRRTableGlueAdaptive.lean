import AspisRRTableGlueSys
import AspisRRTableCoreAdaptive
import AspisRRTablePrefixLocal
import RplRootData

/-! Table-provider `AdaptiveSound` (`tbl8`, Part 3):
`table_hAdaptive` combines `core_adaptiveSound` (`AspisRRTableCoreAdaptive`),
prefix locality (`AspisRRTablePrefixLocal`), and `callDraw_leaf_coherent` (`RplRootData`). -/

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
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4 ManySpend.Rpl.Root
open AspisRR.Table AspisRR.TableB4 AspisRR.TableCore AspisRR.TablePrefix

attribute [local irreducible] callDraw execute treeTasks

section TableAdaptive
variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

/-- `hAdaptive` for `tableSlotSys` (exact shape of `earlier_below_root_patch_boundD_guarded_lawInd`).
Leaf coherence is discharged internally by `callDraw_leaf_coherent` (`RplRootData`). -/
theorem table_hAdaptive
    (Env : EnvP F TSeed) (C : CampP F) (D : Finset Bytes) (calls Nr Pcap : Nat)
    (defaultState : State) (td : TableDraw D calls TSeed)
    (hPriorLen : ∀ owner table real sim,
      (tablePriorReadsOf T Env C td owner table real sim).length ≤ Nr)
    (hPatchLen : ∀ owner table real sim,
      (tableEarlierPatchesOf T Env C td owner table real sim).length ≤ calls * Pcap)
    (hD_card : Nr + calls * Pcap < D.card)
    (hD_nodes : ∀ l r : State, AspisRR.BlitzB2cW2.node l r ∈ D)
    (hD_leaves : ∀ (row : Fin m) v pc dig tape j pub replay,
      rowCallDraw (prm row) v pc dig tape = .inr (some (j, pub, replay)) →
      ∀ q ∈ pub.openings, ∀ t : Fin 3,
        AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
          (opening q t).leaf.payload (opening q t).leaf.salt ∈ D)
    (hOpenLen : ∀ row : Fin m, RowOpenLen22 (prm row)) :
    ∀ (owner : Fin calls) (real sim : Fin calls → TSeed),
      AdaptiveSound Nr calls Pcap defaultState
        (tableSlotSys prm T rd Env C D calls defaultState td owner real sim) := by
  intro owner real sim
  exact core_adaptiveSound D Nr calls Pcap defaultState
    (fun table => tablePubInfo prm T rd Env C td owner table real sim)
    (fun table => tablePriorReadsOf T Env C td owner table real sim)
    (fun table => tableEarlierPatchesOf T Env C td owner table real sim)
    (fun table => hPriorLen owner table real sim)
    (fun table => hPatchLen owner table real sim)
    hD_card
    hD_nodes
    (fun table j pub replay before hinfo => by
      obtain ⟨h, _, _, hcd, _⟩ :=
        tablePubInfo_extract prm T rd Env C td owner table real sim j pub replay before hinfo
      exact hD_leaves _ _ _ _ _ j pub replay hcd)
    (fun table j pub replay before hinfo => by
      obtain ⟨h, _, _, hcd, _⟩ :=
        tablePubInfo_extract prm T rd Env C td owner table real sim j pub replay before hinfo
      let d := td.draw table real sim
      let x := T.base.publicOf d.family h.c h.r
      let p := prm (rd.lookup x)
      exact callDraw_leaf_coherent pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        _ _ _ _ j pub replay hcd)
    (fun table j pub replay before hinfo => by
      obtain ⟨h, _, _, hcd, _⟩ :=
        tablePubInfo_extract prm T rd Env C td owner table real sim j pub replay before hinfo
      exact hOpenLen _ _ _ _ _ j pub replay hcd)
    (fun table a w ha => tablePriorReadsOf_update T Env C td owner table a w real sim ha)
    (fun table a w ha => tableEarlierPatchesOf_update T Env C td owner table a w real sim ha)
    (fun table a w ha => tablePubInfo_update prm T rd Env C td owner table a w real sim ha)

end TableAdaptive
end AspisRR.TableGlue

#check @AspisRR.TableGlue.table_hAdaptive
#print axioms AspisRR.TableGlue.table_hAdaptive
