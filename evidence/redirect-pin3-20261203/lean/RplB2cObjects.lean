import RplB2cInterface
import RplB2cPositionsCore
import RplB2cRun

/-! Concrete objects built from the actual RP_L reader and publication.
Execution-to-receipt geometry is an explicit remaining obligation. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.Rpl.B2c
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal PVSim.Prelude
open AspisRR.BlitzB2cW3
open PTOP.ComposeReplayX

abbrev WTree := AspisRR.BlitzB2cW2.PartialTree
abbrev WOpening := AspisRR.BlitzB2cW2.Opening

def labels (tr : TreeReader) (t : Fin 3) (n k : Nat) : State :=
  let s := treeSlot t n k
  tr s.1 s.2

def positions (pub : PVSim.Causal.Publication) (t : Fin 3) : List Nat :=
  pub.openings.map fun q => (opening q t).position

def own (tr : TreeReader) (pub : PVSim.Causal.Publication) (t : Fin 3) :
    List (WOpening Bytes State 18) :=
  pub.openings.map fun q =>
    let o := opening q t
    path (AspisRR.Fixed.saltedLeafAddress o.leaf.tag o.leaf.payload o.leaf.salt)
      (fun n => labels tr t n (siblingIndex8 (o.position / 2^n))) 18 o.position

def opened (pub : PVSim.Causal.Publication) (t : Fin 3) : Finset Nat :=
  (positions pub t).toFinset

def subtree (tr : TreeReader) (pub : PVSim.Causal.Publication) (t : Fin 3)
    (k : Nat) : WTree State 17 :=
  buildPartial (labels tr t) (occupied (positions pub t)) 17 k

def rootPatch (tr : TreeReader) (t : Fin 3) : Bytes × State :=
  (AspisRR.Fixed.nodeAddress (labels tr t 17 0) (labels tr t 17 1), labels tr t 18 0)

def initialTargets (tr : TreeReader) (pub : PVSim.Causal.Publication) (t : Fin 3) : List State :=
  siblingTargets (positions pub t) (labels tr t) treeHeightX

theorem node_original (a b : State) :
    AspisRR.BlitzB2cW2.node a b = [0x12] ++ bytes a ++ [0xFF] ++ bytes b := rfl

theorem sibling_original (n : Nat) : sibling n = siblingIndex8 n := rfl

theorem rootPatch_mem (tr : TreeReader) (t : Fin 3) : rootPatch tr t ∈ topPatches tr := by
  exact List.mem_map.mpr ⟨t,List.mem_finRange t,rfl⟩

theorem rootPatch_subtrees (tr : TreeReader) (pub : PVSim.Causal.Publication) (t : Fin 3) :
    rootPatch tr t = (AspisRR.BlitzB2cW2.node (subtree tr pub t 0).root
      (subtree tr pub t 1).root, labels tr t 18 0) := by
  simp only [subtree, partial_root, rootPatch, AspisRR.BlitzB2cW2.node]
  rfl

theorem own_positions (tr : TreeReader) (pub : PVSim.Causal.Publication) (t : Fin 3)
    (bounded : ∀ j ∈ positions pub t, j < 2^18) :
    (own tr pub t).map AspisRR.BlitzB2cW2.Opening.position = positions pub t := by
  simp only [own, positions, List.map_map]
  apply List.map_congr_left
  intro q hq
  exact path_position _ _ _ _ (bounded _ (List.mem_map.mpr ⟨q,hq,rfl⟩))

theorem provider_positions (tr : TreeReader) (pub : PVSim.Causal.Publication) (t : Fin 3)
    (bounded : ∀ j ∈ positions pub t, j < 2^18) (count : pub.openings.length ≤ 22) :
    ProviderPositions (labels tr t 18 0) (subtree tr pub t 0) (subtree tr pub t 1)
      (own tr pub t) (opened pub t) := by
  refine ⟨congrArg List.toFinset (own_positions tr pub t bounded), ?_, ?_⟩
  · intro j hj
    exact List.mem_toFinset.mpr (two_subtrees_positions (positions pub t) (labels tr t) 17 _ j hj)
  · exact (List.toFinset_card_le _).trans (by simpa only [positions, List.length_map] using count)

theorem initialTargets_length (tr : TreeReader) (pub : PVSim.Causal.Publication) (t : Fin 3) :
    (initialTargets tr pub t).length = pub.openings.length * treeHeightX := by
  rw [initialTargets, siblingTargets_length]
  simp only [positions, List.length_map]

/-- The remaining frontier premise is slot separation, not a secrecy assumption.
It says tasks never write a coordinate absent from the opened paths. -/
theorem provider_frontier_of_slot_separation (K : Bytes → State) (before : TreeReader)
    (pub : PVSim.Causal.Publication) (t : Fin 3)
    (nonempty : positions pub t ≠ []) (bounded : ∀ j ∈ positions pub t, j < 2^18)
    (separate : ∀ n < treeHeightX, ∀ j ∈ positions pub t,
      occupied (positions pub t) n (sibling (j / 2^n)) = false →
      ∀ task ∈ treeTasks pub, task.target ≠ treeSlot t n (sibling (j / 2^n))) :
    let after := (execute K (treeTasks pub) before).1
    ProviderFrontier (subtree after pub t 0) (subtree after pub t 1)
      (initialTargets before pub t) := by
  dsimp only
  intro d hd
  have parent : occupied (positions pub t) 18 0 = true := root_occupied _ _ nonempty bounded
  have one : ∀ k, k < 2 → ∀ d ∈ (subtree (execute K (treeTasks pub) before).1 pub t k).frontier,
      d ∈ initialTargets before pub t := by
    intro k hk d hd
    obtain ⟨n,i,hn,empty,hparent,he⟩ := partial_frontier_edge
      (labels (execute K (treeTasks pub) before).1 t) (occupied (positions pub t)) 17 k
      (by simpa only [show k/2 = 0 by omega] using parent) d hd
    obtain ⟨j,hj,hi⟩ := vacant_is_sibling (positions pub t) n i empty hparent
    have depth : n < treeHeightX := by change n < 18; omega
    have untouched := execute_untouched K (treeTasks pub) before (treeSlot t n i)
      (by rw [hi]; exact separate n depth j hj (hi ▸ empty))
    have value : d = labels before t n (sibling (j / 2^n)) := by
      rw [he]
      simpa only [labels, hi] using untouched
    exact List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr
      ⟨n,List.mem_range.mpr depth,value.symm⟩⟩
  rcases List.mem_append.mp hd with hl | hr
  · exact one 0 (by decide) d hl
  · exact one 1 (by decide) d hr

#print axioms node_original
#print axioms sibling_original
#print axioms rootPatch_mem
#print axioms rootPatch_subtrees
#print axioms own_positions
#print axioms provider_positions
#print axioms initialTargets_length
#print axioms provider_frontier_of_slot_separation
end ManySpend.Rpl.B2c
