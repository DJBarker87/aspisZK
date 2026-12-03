import RplB2cConstruction
import RplB2cPathEval

/-! The read-ownership and closing bridge. Leaf-address coherence is explicit
until supplied from the successful field sampler's repeated-address equations. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.B2c
open PVSim PVSim.Causal PVSim.Prelude V1Close PTOP.ComposeReplayX
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3

def leafAddress (o : TreeOpening8) : Bytes :=
  AspisRR.Fixed.saltedLeafAddress o.leaf.tag o.leaf.payload o.leaf.salt

def LeafCoherent (pub : PVSim.Causal.Publication) : Prop :=
  ∀ q ∈ pub.openings, ∀ r ∈ pub.openings, ∀ t : Fin 3,
    (opening q t).position = (opening r t).position → leafAddress (opening q t) = leafAddress (opening r t)

theorem task_leaf_address (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (coherent : LeafCoherent pub)
    (q : QueryOpening8) (hq : q ∈ pub.openings) (t : Fin 3)
    (a : Task) (ha : a ∈ treeTasks pub) (same : a.target = treeSlot t 0 (opening q t).position)
    (tr : TreeReader) : a.address tr = leafAddress (opening q t) := by
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    have hs := slot_injective u t 0 0 _ _ (by change 0 ≤ 18; omega) (by change 0 ≤ 18; omega)
      (by simpa [PModel.width] using bounded u _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
      (by simpa [PModel.width] using bounded t _ (List.mem_map.mpr ⟨q,hq,rfl⟩)) same
    obtain ⟨rfl,_,pos⟩ := hs
    exact coherent r hr q hq u pos
  · obtain ⟨l,hl,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    have hl' := List.mem_range.mp hl
    have hs := slot_injective u t (l+1) 0 _ _ (by omega) (by change 0 ≤ 18; omega)
      (quotient_width _ _ (by omega) (bounded u _ (List.mem_map.mpr ⟨r,hr,rfl⟩)))
      (by simpa [PModel.width] using bounded t _ (List.mem_map.mpr ⟨q,hq,rfl⟩)) same
    omega

theorem opened_leaf_value (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (coherent : LeafCoherent pub)
    (q : QueryOpening8) (hq : q ∈ pub.openings) (t : Fin 3) :
    K (leafAddress (opening q t)) = labels (execute K (treeTasks pub) before).1 t 0 (opening q t).position := by
  have taskmem : Task.leaf (treeSlot t 0 (opening q t).position) (opening q t).leaf.tag
      (opening q t).leaf.payload (opening q t).leaf.salt ∈ treeTasks pub := by
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨t,List.mem_finRange t,rfl⟩⟩
  obtain ⟨e,he,hs,hv⟩ := execute_written K (treeTasks pub) before (treeSlot t 0 (opening q t).position)
    ⟨_,taskmem,rfl⟩
  have ha := (receipt_final_address K (treeTasks pub) (treeTasks_ordered pub bounded) before e he).trans
    (task_leaf_address pub bounded coherent q hq t e.1 (execute_task_mem K _ _ e he) hs _)
  have val := execute_consistent K (treeTasks pub) before e he
  rw [ha] at val
  exact val.symm.trans hv

theorem opened_node_value (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX)
    (q : QueryOpening8) (hq : q ∈ pub.openings) (t : Fin 3) (n : Nat) (hn : n+1 < treeHeightX) :
    let lab := labels (execute K (treeTasks pub) before).1 t
    K (node (lab n (2*((opening q t).position/2^(n+1))))
      (lab n (2*((opening q t).position/2^(n+1))+1))) = lab (n+1) ((opening q t).position/2^(n+1)) := by
  have receipt := node_receipt K before pub bounded t n ((opening q t).position/2^(n+1)) hn (by
    simp only [occupied,decide_eq_true_eq]
    exact ⟨(opening q t).position,List.mem_map.mpr ⟨q,hq,rfl⟩,rfl⟩)
  exact (aux_consistent K before pub t _ receipt).symm

theorem own_chain_mem (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX)
    (q : QueryOpening8) (hq : q ∈ pub.openings) (t : Fin 3) (n : Nat) (hn : n < 18) :
    let after := (execute K (treeTasks pub) before).1
    let p := path (leafAddress (opening q t))
      (fun m => labels after t m (sibling ((opening q t).position/2^m))) 18 (opening q t).position
    chainAddress node K (leafAddress (opening q t))
      (fun m => labels after t m (sibling ((opening q t).position/2^m))) (opening q t).position n ∈
      (p.reads node K).tail := by
  have hb := bounded t _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
  change (opening q t).position < 2^18 at hb
  simpa only [Nat.reduceAdd,Nat.mod_eq_of_lt hb] using path_mod_below node K (leafAddress (opening q t))
    (fun m => labels (execute K (treeTasks pub) before).1 t m (sibling ((opening q t).position/2^m)))
    (opening q t).position 17 n (by omega)

theorem own_chain_node (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (coherent : LeafCoherent pub)
    (q : QueryOpening8) (hq : q ∈ pub.openings) (t : Fin 3) (n : Nat) (hn : n ≤ 17) :
    let lab := labels (execute K (treeTasks pub) before).1 t
    chainAddress node K (leafAddress (opening q t)) (fun m => lab m (sibling ((opening q t).position/2^m)))
      (opening q t).position (n+1) =
      node (lab n (2*((opening q t).position/2^(n+1)))) (lab n (2*((opening q t).position/2^(n+1))+1)) := by
  apply chain_node_address node K _ _ _ n (opened_leaf_value K before pub bounded coherent q hq t)
  intro m hm
  exact opened_node_value K before pub bounded q hq t m (by change m+1 < 18; omega)

theorem provider_closing (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (coherent : LeafCoherent pub) (t : Fin 3) :
    let after := (execute K (treeTasks pub) before).1
    ProviderClosingPoint K (rootPatch after t) (labels after t 18 0)
      (subtree after pub t 0) (subtree after pub t 1) (own after pub t) := by
  dsimp only [ProviderClosingPoint]
  refine ⟨rootPatch_subtrees _ pub t,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have hb := bounded t _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
  change (opening q t).position < 2^18 at hb
  have ha := path_mod_address node K (leafAddress (opening q t))
    (fun m => labels (execute K (treeTasks pub) before).1 t m (sibling ((opening q t).position/2^m)))
    (opening q t).position 18
  rw [Nat.mod_eq_of_lt hb, own_chain_node K before pub bounded coherent q hq t 17 (by omega)] at ha
  have divzero : (opening q t).position/2^18 = 0 := Nat.div_eq_of_lt hb
  simpa only [divzero,Nat.mul_zero,Nat.zero_add,rootPatch,leafAddress,sibling_original,
    AspisRR.BlitzB2cW2.node,AspisRR.Fixed.nodeAddress,AspisRR.RoundKS9.nodeC] using ha

theorem task_on_own_path (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (coherent : LeafCoherent pub)
    (a : Task) (ha : a ∈ treeTasks pub) (t : Fin 3) (ht : InTree t a) :
    ∃ p ∈ own (execute K (treeTasks pub) before).1 pub t,
      a.address (execute K (treeTasks pub) before).1 ∈ (p.reads node K).tail := by
  obtain ⟨n,k,hn,hk,same⟩ := ht
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    have hs := slot_injective u t 0 n _ k (by change 0 ≤ 18; omega) (by omega)
      (by simpa [PModel.width] using bounded u _ (List.mem_map.mpr ⟨q,hq,rfl⟩)) hk same
    obtain ⟨rfl,rfl,rfl⟩ := hs
    refine ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
    exact own_chain_mem K before pub bounded q hq u 0 (by omega)
  · obtain ⟨l,hl,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    have hl' := List.mem_range.mp hl
    have hs := slot_injective u t (l+1) n _ k (by omega) (by omega)
      (quotient_width _ _ (by omega) (bounded u _ (List.mem_map.mpr ⟨q,hq,rfl⟩))) hk same
    obtain ⟨rfl,rfl,rfl⟩ := hs
    refine ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
    change l+1 < 18 at hn
    have mem := own_chain_mem K before pub bounded q hq u (l+1) (by omega)
    dsimp only at mem
    rw [own_chain_node K before pub bounded coherent q hq u l (by omega)] at mem
    exact mem

theorem provider_below_reads (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (coherent : LeafCoherent pub) (t : Fin 3) :
    ProviderBelowReads K (own (execute K (treeTasks pub) before).1 pub t) (aux K before pub t) := by
  intro av hav
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hav
  have he' := List.mem_filter.mp he
  have ht : InTree t e.1 := by simpa using he'.2
  obtain ⟨p,hp,ha⟩ := task_on_own_path K before pub bounded coherent e.1 (execute_task_mem K _ _ e he'.1) t ht
  rw [← receipt_final_address K (treeTasks pub) (treeTasks_ordered pub bounded) before e he'.1] at ha
  exact ⟨p,hp,ha⟩

#print axioms opened_leaf_value
#print axioms opened_node_value
#print axioms own_chain_mem
#print axioms own_chain_node
#print axioms provider_closing
#print axioms task_on_own_path
#print axioms provider_below_reads
end ManySpend.Rpl.B2c
