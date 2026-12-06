import AspisRRTableCoreSys
import AspisRRTableB4Defs

/-! Abstract hit-cover lemmas (`tbl6`): `core_hitCover1`, `core_hitCover2_guarded`,
and `core_hitCover2`, formulated directly with `pub`, `t`, `K`, `execute`, and
`TableExecuteReceiptsMatchTreeValOn` without `simJournal`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableCore

open PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2 ManySpend.Rpl.Root3
open ManySpend.Rpl.B4
open AspisRR.TableB4

attribute [local irreducible] execute treeTasks

/-- Abstract `hHitCover.1`: if an opened leaf of a published call is in `earlierPatches table`,
then `LevelPriorHit (coreSlotSys ...) table 0`. -/
theorem core_hitCover1
    (D : Finset Bytes) (defaultState : State)
    (info : (↥D → State) → Option CoreInfo)
    (priorReads earlierPatches : (↥D → State) → List Bytes)
    (table : ↥D → State)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication)
    (replay : List (Bytes × State)) (before : ManySpend.Rpl.TreeReader)
    (hinfo : info table = some (j, pub, replay, before))
    (hOpenLen : pub.openings.length ≤ 22)
    (t : Fin 3) (K : Bytes → State)
    (op : AspisRR.BlitzB2cW2.Opening Bytes State 17)
    (hop : op ∈ (publishedOwn (replacePublication (execute K (treeTasks pub) before).1 pub) t).map childOf)
    (hleaf_mem : openingLeaf op ∈ earlierPatches table) :
    LevelPriorHit (coreSlotSys D defaultState info priorReads earlierPatches) table 0 := by
  obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hop
  unfold publishedOwn publishedOwnAt replacePublication at hp0
  obtain ⟨qRep, hqRep_mem, rfl⟩ := List.mem_map.mp hp0
  obtain ⟨qElt, hqElt_mem, rfl⟩ := List.mem_map.mp hqRep_mem
  have hpos : 0 < pub.openings.length := List.length_pos_of_mem hqElt_mem
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hqElt_mem
  have hidx22 : idx < 22 := lt_of_lt_of_le hidx_lt hOpenLen
  let pFin : Fin pathsPerCall := ⟨t.val * 22 + idx, by unfold pathsPerCall; have := t.isLt; omega⟩
  have ht_eq : (⟨pFin.val / 22, by have := pFin.isLt; unfold pathsPerCall at this; omega⟩ : Fin 3) = t := by
    apply Fin.ext; dsimp [pFin]; omega
  have hmod_eq : (pFin.val % 22) % pub.openings.length = idx := by
    have h1 : pFin.val % 22 = idx := by dsimp [pFin]; omega
    rw [h1, Nat.mod_eq_of_lt hidx_lt]
  refine ⟨pFin, ⟨0, by unfold levelsPerCall; omega⟩, rfl, ?_⟩
  apply List.mem_append_right
  have hca : (coreSlotSys D defaultState info priorReads earlierPatches).childAddr table pFin
      ⟨0, by unfold levelsPerCall; omega⟩ =
      AspisRR.Fixed.saltedLeafAddress (opening qElt t).leaf.tag
        (opening qElt t).leaf.payload (opening qElt t).leaf.salt := by
    dsimp only [coreSlotSys]
    rw [hinfo]
    simp only [hpos, ↓reduceDIte, recChildAddrT, ht_eq, hmod_eq, hidx_eq]
  rw [hca, ← openingLeaf_childOf_replace (execute K (treeTasks pub) before).1 qElt t]
  exact hleaf_mem

/-- Abstract `hHitCover.2` guarded by `¬ LevelPriorHit (coreSlotSys ...) table 0`:
if a node read of a published call's own paths is in `earlierPatches table`, then some
raw-oracle `nodeAddrAt` of `coreSlotSys` is in `earlierPatches table`. -/
theorem core_hitCover2_guarded
    (D : Finset Bytes) (defaultState : State)
    (info : (↥D → State) → Option CoreInfo)
    (priorReads earlierPatches : (↥D → State) → List Bytes)
    (table : ↥D → State)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication)
    (replay : List (Bytes × State)) (before : ManySpend.Rpl.TreeReader)
    (hinfo : info table = some (j, pub, replay, before))
    (hD_nodes : ∀ l r : State, AspisRR.BlitzB2cW2.node l r ∈ D)
    (hD_leaves : ∀ q ∈ pub.openings, ∀ t' : Fin 3,
      AspisRR.Fixed.saltedLeafAddress (opening q t').leaf.tag
        (opening q t').leaf.payload (opening q t').leaf.salt ∈ D)
    (hBounded : ∀ t' k, k ∈ positions pub t' → k < 2 ^ treeHeightX)
    (hCoh : LeafCoherent pub)
    (hOpenLen : pub.openings.length ≤ 22)
    (hExecTree : TableExecuteReceiptsMatchTreeValOn)
    (K : Bytes → State)
    (hK_agree : ∀ a ∈ D, a ∉ earlierPatches table → K a = tableLookup defaultState table a)
    (t : Fin 3)
    (op : AspisRR.BlitzB2cW2.Opening Bytes State 17)
    (hop : op ∈ (publishedOwn (replacePublication (execute K (treeTasks pub) before).1 pub) t).map childOf)
    (l r : State)
    (hread : AspisRR.BlitzB2cW2.node l r ∈ AspisRR.BlitzB2cW2.Opening.reads AspisRR.BlitzB2cW2.node K op)
    (hpatch_mem : AspisRR.BlitzB2cW2.node l r ∈ earlierPatches table)
    (hnoLeaf : ¬ LevelPriorHit (coreSlotSys D defaultState info priorReads earlierPatches) table 0) :
    ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
      (coreSlotSys D defaultState info priorReads earlierPatches).nodeAddrAt defaultState table p h ∈
        earlierPatches table := by
  let S := coreSlotSys D defaultState info priorReads earlierPatches
  obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hop
  have hp0' : p0 ∈ own (execute K (treeTasks pub) before).1 pub t := by
    rwa [published_own_eq] at hp0
  have ha_tail : AspisRR.BlitzB2cW2.node l r ∈
      (AspisRR.BlitzB2cW2.Opening.reads AspisRR.BlitzB2cW2.node K p0).tail := by
    rw [ManySpend.Rpl.Root.reads_tail_eq_childOf]
    exact hread
  have haux : (AspisRR.BlitzB2cW2.node l r, K (AspisRR.BlitzB2cW2.node l r)) ∈ aux K before pub t :=
    own_below_logged K before pub hBounded hCoh t p0 hp0' (AspisRR.BlitzB2cW2.node l r) ha_tail
  have hexec : (AspisRR.BlitzB2cW2.node l r, K (AspisRR.BlitzB2cW2.node l r)) ∈
      (execute K (treeTasks pub) before).2.map Prod.snd := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp haux
    exact List.mem_map.mpr ⟨e, (List.mem_filter.mp he).1, heq⟩
  obtain ⟨t₀, q₀, k₀, hq₀_mem, hnode_eq⟩ := hExecTree K before pub l r hBounded hCoh hexec
  by_contra hnone
  push_neg at hnone
  have hK_eq_raw : ∀ (h' : Nat), h' ≤ k₀.val → ∀ (t₁ : Fin 3) (q₁ : PVSim.Causal.QueryOpening8),
      q₁ ∈ pub.openings →
      K (treeNodeAddrT (tableLookup defaultState table) pub before h' t₁ ((opening q₁ t₁).position / 2 ^ h')) =
      tableLookup defaultState table
        (treeNodeAddrT (tableLookup defaultState table) pub before h' t₁ ((opening q₁ t₁).position / 2 ^ h')) := by
    intro h' hh' t₁ q₁ hq₁
    obtain ⟨p₁, hca₁, hna₁, _⟩ := coreSlotSys_mkPath D defaultState info priorReads earlierPatches
      table j pub replay before hinfo hCoh hOpenLen t₁ q₁ hq₁
    have ha_in_D : treeNodeAddrT (tableLookup defaultState table) pub before h' t₁
        ((opening q₁ t₁).position / 2 ^ h') ∈ D := by
      cases h' with
      | zero =>
        simp only [treeNodeAddrT, Nat.pow_zero, Nat.div_one]
        rw [pubLeafAddrAtT_eq_of_coherent pub hCoh t₁ q₁ hq₁]
        exact hD_leaves q₁ hq₁ t₁
      | succ m => exact hD_nodes _ _
    have ha_not_ep : treeNodeAddrT (tableLookup defaultState table) pub before h' t₁
        ((opening q₁ t₁).position / 2 ^ h') ∉ earlierPatches table := by
      cases h' with
      | zero =>
        intro hmem
        apply hnoLeaf
        refine ⟨p₁, ⟨0, by unfold levelsPerCall; omega⟩, rfl, ?_⟩
        rw [hca₁ ⟨0, by unfold levelsPerCall; omega⟩]
        exact List.mem_append_right _ hmem
      | succ m =>
        have hm_lt : m < levelsPerCall := lt_of_lt_of_le (Nat.lt_of_succ_le hh') (Nat.le_of_lt k₀.isLt)
        have hnot := hnone p₁ ⟨m, hm_lt⟩
        rw [hna₁ ⟨m, hm_lt⟩] at hnot
        exact hnot
    exact hK_agree _ ha_in_D ha_not_ep
  have htv := treeValT_agree_up_to K (tableLookup defaultState table) pub before k₀.val hK_eq_raw
  obtain ⟨p₀, _, hna₀, _⟩ := coreSlotSys_mkPath D defaultState info priorReads earlierPatches
    table j pub replay before hinfo hCoh hOpenLen t₀ q₀ hq₀_mem
  have haddr_eq : AspisRR.BlitzB2cW2.node l r = S.nodeAddrAt defaultState table p₀ k₀ := by
    rw [hnode_eq, hna₀ k₀]
    simp only [treeNodeAddrT]
    rw [htv t₀ _, htv t₀ _]
  exact hnone p₀ k₀ (haddr_eq ▸ hpatch_mem)

/-- Abstract `hHitCover.2` under `¬ SlotStale (coreSlotSys ...) table`. -/
theorem core_hitCover2
    (D : Finset Bytes) (defaultState : State)
    (info : (↥D → State) → Option CoreInfo)
    (priorReads earlierPatches : (↥D → State) → List Bytes)
    (table : ↥D → State)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication)
    (replay : List (Bytes × State)) (before : ManySpend.Rpl.TreeReader)
    (hinfo : info table = some (j, pub, replay, before))
    (hD_nodes : ∀ l r : State, AspisRR.BlitzB2cW2.node l r ∈ D)
    (hD_leaves : ∀ q ∈ pub.openings, ∀ t' : Fin 3,
      AspisRR.Fixed.saltedLeafAddress (opening q t').leaf.tag
        (opening q t').leaf.payload (opening q t').leaf.salt ∈ D)
    (hBounded : ∀ t' k, k ∈ positions pub t' → k < 2 ^ treeHeightX)
    (hCoh : LeafCoherent pub)
    (hOpenLen : pub.openings.length ≤ 22)
    (hExecTree : TableExecuteReceiptsMatchTreeValOn)
    (K : Bytes → State)
    (hK_agree : ∀ a ∈ D, a ∉ earlierPatches table → K a = tableLookup defaultState table a)
    (t : Fin 3)
    (op : AspisRR.BlitzB2cW2.Opening Bytes State 17)
    (hop : op ∈ (publishedOwn (replacePublication (execute K (treeTasks pub) before).1 pub) t).map childOf)
    (l r : State)
    (hread : AspisRR.BlitzB2cW2.node l r ∈ AspisRR.BlitzB2cW2.Opening.reads AspisRR.BlitzB2cW2.node K op)
    (hpatch_mem : AspisRR.BlitzB2cW2.node l r ∈ earlierPatches table)
    (hnotStale : ¬ SlotStale (coreSlotSys D defaultState info priorReads earlierPatches) table) :
    ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
      (coreSlotSys D defaultState info priorReads earlierPatches).nodeAddrAt defaultState table p h ∈
        earlierPatches table :=
  core_hitCover2_guarded D defaultState info priorReads earlierPatches table
    j pub replay before hinfo hD_nodes hD_leaves hBounded hCoh hOpenLen hExecTree
    K hK_agree t op hop l r hread hpatch_mem
    (fun h0 => hnotStale ⟨0, Nat.zero_le _, Or.inl h0⟩)

end AspisRR.TableCore

#check @AspisRR.TableCore.core_hitCover1
#print axioms AspisRR.TableCore.core_hitCover1
#check @AspisRR.TableCore.core_hitCover2_guarded
#print axioms AspisRR.TableCore.core_hitCover2_guarded
#check @AspisRR.TableCore.core_hitCover2
#print axioms AspisRR.TableCore.core_hitCover2
