import AspisRRTableGlueSys
import AspisRRTableCoreCover
import AspisRRTablePrefixBridge
import RplRootData

/-! Table-provider `hHitCover` (`tbl8`, Part 6):
`table_hHitCover` discharges both halves of the `hHitCover` hypothesis of
`earlier_below_root_patch_boundD_guarded_lawInd` at `call := tableCall prm T rd Env C`,
via `table_shown_call_prefix_bridge`, `core_hitCover1`, `core_hitCover2`, and
`callDraw_bounded` / `callDraw_leaf_coherent` (`RplRootData`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableGlue

open HonestCall HonestCall.Rev2
open V1Close
open PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealDelivered AspisRR.RealReuseKS AspisRR.RealSimSplit
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll7
open AspisRR.Seam.Generic AspisRR.Seam3.Generic
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4 ManySpend.Rpl.Root ManySpend.Rpl.Root3
open AspisRR.Table AspisRR.TableB4 AspisRR.TableCore AspisRR.TablePrefix

attribute [local irreducible] callDraw execute treeTasks tableCall

private theorem effective_eq_oracle_of_not_mem
    (ps : List (Bytes × State × Nat)) (O : Bytes → State) (a : Bytes)
    (hna : a ∉ ps.map Prod.fst) :
    effective ps O a = O a := by
  have hnone : findPatch ps a = none := by
    induction ps with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hna
      simp only [findPatch, Ne.symm hna.1, ↓reduceIte]
      exact ih hna.2
  simp only [effective, hnone]

section TableHit
variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

/-- `hHitCover` (both halves, the second under `¬ SlotStale`) for `tableSlotSys` at
`call := tableCall prm T rd Env C` (exact shape of `earlier_below_root_patch_boundD_guarded_lawInd`).
Boundedness and leaf coherence are discharged internally by `callDraw_bounded` and
`callDraw_leaf_coherent` (`RplRootData`). -/
theorem table_hHitCover
    (Env : EnvP F TSeed) (C : CampP F) (D : Finset Bytes) (calls : Nat)
    (defaultState : State) (td : TableDraw D calls TSeed)
    (hD_nodes : ∀ l r : State, AspisRR.BlitzB2cW2.node l r ∈ D)
    (hD_leaves : ∀ (row : Fin m) v pc dig tape j pub replay,
      rowCallDraw (prm row) v pc dig tape = .inr (some (j, pub, replay)) →
      ∀ q ∈ pub.openings, ∀ t : Fin 3,
        AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
          (opening q t).leaf.payload (opening q t).leaf.salt ∈ D)
    (hOpenLen : ∀ row : Fin m, RowOpenLen22 (prm row))
    (hExecTree : TableExecuteReceiptsMatchTreeValOn) :
    ∀ (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed),
      let d := td.draw table real sim
      (LeafHitAtD HonestCall.Draw.oracle
          (fun d' k => ShownByD (simJournal T Env () C d') k)
          (fun d' k a => InstalledBy (simJournal T Env () C d') k a)
          AspisRR.RealReuseKS.RootShape
          (fun d' k => patchesBeforeCall (simJournal T Env () C d') k)
          (tableCall prm T rd Env C) owner.val d →
        LevelPriorHit
          (tableSlotSys prm T rd Env C D calls defaultState td owner real sim) table 0) ∧
      (¬ SlotStale (tableSlotSys prm T rd Env C D calls defaultState td owner real sim) table →
        NodeHitAtD HonestCall.Draw.oracle
          (fun d' k => ShownByD (simJournal T Env () C d') k)
          (fun d' k a => InstalledBy (simJournal T Env () C d') k a)
          AspisRR.RealReuseKS.RootShape
          (fun d' k => patchesBeforeCall (simJournal T Env () C d') k)
          (tableCall prm T rd Env C) owner.val d →
        ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
          (tableSlotSys prm T rd Env C D calls defaultState td owner real sim).nodeAddrAt
              defaultState table p h ∈
            (tableSlotSys prm T rd Env C D calls defaultState td owner real sim).earlierPatches
              table) := by
  intro owner table real sim
  dsimp only
  constructor
  · rintro ⟨addr, hshown, hinst, hroot, op, hop, hleaf_mem⟩
    obtain ⟨h, j, pub, replay, t, _, _, _, hpatches_map, _, hpub, hcd, hcall, _, _⟩ :=
      table_shown_call_prefix_bridge prm T rd Env C td owner table real sim addr hshown hinst hroot
    rw [hcall] at hop
    rw [hpatches_map] at hleaf_mem
    let d := td.draw table real sim
    let z := callPrefixRun T Env () C owner.val d
    let row := rd.lookup (T.base.publicOf d.family h.c h.r)
    exact core_hitCover1 D defaultState
      (fun t' => tablePubInfo prm T rd Env C td owner t' real sim)
      (fun t' => tablePriorReadsOf T Env C td owner t' real sim)
      (fun t' => tableEarlierPatchesOf T Env C td owner t' real sim)
      table j pub replay _ hpub
      (hOpenLen row _ _ _ _ j pub replay hcd)
      t (effective z.final.patches d.oracle) op hop hleaf_mem
  · rintro hnotStale ⟨addr, hshown, hinst, hroot, op, hop, l, r, hread, hpatch_mem⟩
    obtain ⟨h, j, pub, replay, t, _, _, _, hpatches_map, _, hpub, hcd, hcall, _, _⟩ :=
      table_shown_call_prefix_bridge prm T rd Env C td owner table real sim addr hshown hinst hroot
    rw [hcall] at hop hread
    rw [hpatches_map] at hpatch_mem
    let d := td.draw table real sim
    let z := callPrefixRun T Env () C owner.val d
    let row := rd.lookup (T.base.publicOf d.family h.c h.r)
    let p := prm row
    have hBounded : ∀ t' k, k ∈ positions pub t' → k < 2 ^ treeHeightX :=
      callDraw_bounded pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        _ _ _ _ j pub replay hcd
    have hCoh : LeafCoherent pub :=
      callDraw_leaf_coherent pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        _ _ _ _ j pub replay hcd
    have hK_agree : ∀ a ∈ D, a ∉ tableEarlierPatchesOf T Env C td owner table real sim →
        effective z.final.patches d.oracle a = ManySpend.Rpl.B4.tableLookup defaultState table a := by
      intro a haD hna
      rw [effective_eq_oracle_of_not_mem z.final.patches d.oracle a hna]
      dsimp only [d]
      rw [td.oracle_eq]
      simp only [haD, ↓reduceDIte, ManySpend.Rpl.B4.tableLookup]
    exact core_hitCover2 D defaultState
      (fun t' => tablePubInfo prm T rd Env C td owner t' real sim)
      (fun t' => tablePriorReadsOf T Env C td owner t' real sim)
      (fun t' => tableEarlierPatchesOf T Env C td owner t' real sim)
      table j pub replay _ hpub
      hD_nodes
      (hD_leaves row _ _ _ _ j pub replay hcd)
      hBounded hCoh
      (hOpenLen row _ _ _ _ j pub replay hcd)
      hExecTree
      (effective z.final.patches d.oracle) hK_agree
      t op hop l r hread hpatch_mem hnotStale

end TableHit
end AspisRR.TableGlue

#check @AspisRR.TableGlue.table_hHitCover
#print axioms AspisRR.TableGlue.table_hHitCover
