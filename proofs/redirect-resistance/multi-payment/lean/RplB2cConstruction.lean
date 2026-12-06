import RplB2cOrder

/-! Exact per-tree logs and construction receipts, including duplicate tasks. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.B2c
open PVSim PVSim.Causal PVSim.Prelude V1Close PTOP.ComposeReplayX
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3

def InTree (t : Fin 3) (a : Task) : Prop :=
  ∃ n k, n < treeHeightX ∧ k < PModel.width treeHeightX n ∧ a.target = treeSlot t n k

def aux (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication) (t : Fin 3) :
    List (Bytes × State) := logFor (fun a => decide (InTree t a)) K (treeTasks pub) before

theorem receipt_in_aux (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (t : Fin 3) (e : Receipt) (he : e ∈ (execute K (treeTasks pub) before).2) (ht : InTree t e.1) :
    e.2 ∈ aux K before pub t := by
  exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,by simpa using ht⟩,rfl⟩

theorem aux_consistent (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (t : Fin 3) : ∀ av ∈ aux K before pub t, av.2 = K av.1 :=
  logFor_consistent _ K (treeTasks pub) before

theorem task_at_node (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX)
    (a : Task) (ha : a ∈ treeTasks pub) (t : Fin 3) (n k : Nat)
    (hn : n+1 < treeHeightX) (hk : k < PModel.width treeHeightX (n+1))
    (same : a.target = treeSlot t (n+1) k) :
    a = .node (treeSlot t (n+1) k) (treeSlot t n (2*k)) (treeSlot t n (2*k+1)) := by
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    have hs := slot_injective u t 0 (n+1) _ k (by change 0 ≤ 18; omega) (by omega)
      (by simpa [PModel.width] using bounded u _ (List.mem_map.mpr ⟨q,hq,rfl⟩)) hk same
    omega
  · obtain ⟨l,hl,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    have hl' := List.mem_range.mp hl
    have hs := slot_injective u t (l+1) (n+1) _ k (by omega) (by omega)
      (quotient_width _ _ (by omega) (bounded u _ (List.mem_map.mpr ⟨q,hq,rfl⟩))) hk same
    obtain ⟨rfl,eq,idx⟩ := hs
    have leq : l = n := by omega
    subst l
    simp only [idx, Nat.add_sub_cancel]

theorem task_at_leaf (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX)
    (a : Task) (ha : a ∈ treeTasks pub) (t : Fin 3) (k : Nat)
    (hk : k < 2^treeHeightX) (same : a.target = treeSlot t 0 k) :
    ∃ tag payload salt, a = .leaf (treeSlot t 0 k) tag payload salt := by
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    refine ⟨(opening q u).leaf.tag,(opening q u).leaf.payload,(opening q u).leaf.salt,?_⟩
    dsimp only
    rw [show treeSlot u 0 (opening q u).position = treeSlot t 0 k from same]
  · obtain ⟨l,hl,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    have hl' := List.mem_range.mp hl
    have hs := slot_injective u t (l+1) 0 _ k (by omega) (by change 0 ≤ 18; omega)
      (quotient_width _ _ (by omega) (bounded u _ (List.mem_map.mpr ⟨q,hq,rfl⟩))) hk same
    omega

theorem node_receipt (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX)
    (t : Fin 3) (n k : Nat) (hn : n+1 < treeHeightX)
    (occ : occupied (positions pub t) (n+1) k = true) :
    let after := (execute K (treeTasks pub) before).1
    (node (labels after t n (2*k)) (labels after t n (2*k+1)), labels after t (n+1) k) ∈
      aux K before pub t := by
  obtain ⟨j,hj,hjk⟩ : ∃ j ∈ positions pub t, j/2^(n+1) = k := by
    simpa only [occupied, decide_eq_true_eq] using occ
  have hk : k < PModel.width treeHeightX (n+1) := hjk ▸ quotient_width j (n+1) (by omega) (bounded t j hj)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
  have taskmem : Task.node (treeSlot t (n+1) k) (treeSlot t n (2*k)) (treeSlot t n (2*k+1)) ∈ treeTasks pub := by
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨n,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨q,hq,List.mem_map.mpr ⟨t,List.mem_finRange t,?_⟩⟩
    simp only [hjk, Nat.add_sub_cancel]
  obtain ⟨e,he,hs,hv⟩ := execute_written K (treeTasks pub) before (treeSlot t (n+1) k)
    ⟨_,taskmem,rfl⟩
  have shape := task_at_node pub bounded e.1 (execute_task_mem K _ _ e he) t n k hn hk hs
  have ha := receipt_final_address K (treeTasks pub) (treeTasks_ordered pub bounded) before e he
  have hm := receipt_in_aux K before pub t e he ⟨n+1,k,hn,hk,hs⟩
  have pair : e.2 = (node (labels (execute K (treeTasks pub) before).1 t n (2*k))
      (labels (execute K (treeTasks pub) before).1 t n (2*k+1)),
      labels (execute K (treeTasks pub) before).1 t (n+1) k) := by
    apply Prod.ext
    · rw [ha,shape]; rfl
    · exact hv
  rw [pair] at hm
  exact hm

theorem leaf_receipt (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX)
    (t : Fin 3) (k : Nat) (occ : occupied (positions pub t) 0 k = true) :
    ∃ a, SaltedLeaf a ∧ (a,labels (execute K (treeTasks pub) before).1 t 0 k) ∈ aux K before pub t := by
  obtain ⟨j,hj,hjk⟩ : ∃ j ∈ positions pub t, j = k := by
    simpa only [occupied, decide_eq_true_eq, pow_zero, Nat.div_one] using occ
  subst j
  have hk := bounded t k hj
  obtain ⟨q,hq,hqk⟩ := List.mem_map.mp hj
  have taskmem : Task.leaf (treeSlot t 0 k) (opening q t).leaf.tag
      (opening q t).leaf.payload (opening q t).leaf.salt ∈ treeTasks pub := by
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨t,List.mem_finRange t,by dsimp only; rw [hqk]⟩⟩
  obtain ⟨e,he,hs,hv⟩ := execute_written K (treeTasks pub) before (treeSlot t 0 k) ⟨_,taskmem,rfl⟩
  obtain ⟨tag,payload,salt,shape⟩ := task_at_leaf pub bounded e.1 (execute_task_mem K _ _ e he) t k hk hs
  have ha := receipt_final_address K (treeTasks pub) (treeTasks_ordered pub bounded) before e he
  have hm := receipt_in_aux K before pub t e he ⟨0,k,by change 0 < 18; omega,hk,hs⟩
  refine ⟨e.2.1,⟨tag,payload,salt,?_⟩,?_⟩
  · rw [ha,shape]; rfl
  · have pair : e.2 = (e.2.1,labels (execute K (treeTasks pub) before).1 t 0 k) := Prod.ext rfl hv
    rw [← pair]
    exact hm

/-- Bounded receipt premises suffice; no node at or above the patched root is required. -/
theorem partial_recorded_bounded {D A : Type} (node : D → D → A) (log : List (A × D))
    (lab : Nat → Nat → D) (occ : Nat → Nat → Bool) (n k : Nat)
    (receipts : ∀ m < n, ∀ j, occ (m+1) j = true →
      (node (lab m (2*j)) (lab m (2*j+1)),lab (m+1) j) ∈ log) :
    (buildPartial lab occ n k).Recorded node log := by
  induction n generalizing k with
  | zero => simp only [buildPartial]; split <;> trivial
  | succ n ih =>
    by_cases h : occ (n+1) k = true
    · simp only [buildPartial,h,if_true,PartialTree.Recorded,partial_root]
      exact ⟨receipts n (by omega) k h,ih _ (fun m hm => receipts m (by omega)),
        ih _ (fun m hm => receipts m (by omega))⟩
    · simp only [buildPartial,h,if_false,PartialTree.Recorded]; trivial

theorem partial_leaf_recorded {D A : Type} (leaf : A → Prop) (log : List (A × D))
    (lab : Nat → Nat → D) (occ : Nat → Nat → Bool)
    (receipts : ∀ k, occ 0 k = true → ∃ a, leaf a ∧ (a,lab 0 k) ∈ log) (n k : Nat) :
    AspisRR.BlitzB2cW3.PartialTree.LeafRecorded leaf log (buildPartial lab occ n k) := by
  induction n generalizing k with
  | zero =>
    by_cases h : occ 0 k = true
    · simp only [buildPartial,h,if_true,AspisRR.BlitzB2cW3.PartialTree.LeafRecorded]
      exact receipts k h
    · simp only [buildPartial,h,if_false,AspisRR.BlitzB2cW3.PartialTree.LeafRecorded]; trivial
  | succ n ih =>
    by_cases h : occ (n+1) k = true
    · simp only [buildPartial,h,if_true,AspisRR.BlitzB2cW3.PartialTree.LeafRecorded]
      exact ⟨ih _,ih _⟩
    · simp only [buildPartial,h,if_false,AspisRR.BlitzB2cW3.PartialTree.LeafRecorded]; trivial

theorem provider_construction (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (t : Fin 3) :
    let after := (execute K (treeTasks pub) before).1
    ProviderConstruction (subtree after pub t 0) (subtree after pub t 1) (aux K before pub t) := by
  dsimp only [ProviderConstruction,subtree]
  exact ⟨partial_recorded_bounded _ _ _ _ 17 0 (fun m hm k hk =>
      node_receipt K before pub bounded t m k (by change m+1 < 18; omega) hk),
    partial_recorded_bounded _ _ _ _ 17 1 (fun m hm k hk =>
      node_receipt K before pub bounded t m k (by change m+1 < 18; omega) hk),
    partial_leaf_recorded _ _ _ _ (leaf_receipt K before pub bounded t) 17 0,
    partial_leaf_recorded _ _ _ _ (leaf_receipt K before pub bounded t) 17 1⟩

#print axioms aux_consistent
#print axioms task_at_node
#print axioms task_at_leaf
#print axioms node_receipt
#print axioms leaf_receipt
#print axioms partial_recorded_bounded
#print axioms partial_leaf_recorded
#print axioms provider_construction
end ManySpend.Rpl.B2c
