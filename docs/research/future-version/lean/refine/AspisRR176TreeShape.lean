import AspisRR176Addresses

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round176
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

/-- Syntax of an honest binary hash computation. Leaves name coordinates. -/
inductive HashTree where
  | leaf : Nat → HashTree
  | node : HashTree → HashTree → HashTree
  deriving DecidableEq

namespace HashTree

def leaves : HashTree → List Nat
  | .leaf i => [i]
  | .node l r => leaves l ++ leaves r

def nodes : HashTree → List HashTree
  | .leaf i => [.leaf i]
  | .node l r => nodes l ++ nodes r ++ [.node l r]

def cells : HashTree → Nat
  | .leaf _ => 1
  | .node l r => cells l + cells r + 1

def value (leafAddress : Nat → Bytes) (H : Bytes → State) : HashTree → State
  | .leaf i => H (leafAddress i)
  | .node l r => H (Fixed.nodeAddress (value leafAddress H l) (value leafAddress H r))

def address (leafAddress : Nat → Bytes) (H : Bytes → State) : HashTree → Bytes
  | .leaf i => leafAddress i
  | .node l r => Fixed.nodeAddress (value leafAddress H l) (value leafAddress H r)

def inputs (leafAddress : Nat → Bytes) (H : Bytes → State) (tree : HashTree) : List Bytes :=
  tree.nodes.map (address leafAddress H)

theorem value_address (leafAddress : Nat → Bytes) (H : Bytes → State) (tree : HashTree) :
    tree.value leafAddress H = H (tree.address leafAddress H) := by cases tree <;> rfl

theorem self_node (tree : HashTree) : tree ∈ tree.nodes := by
  cases tree with
  | leaf i => exact List.mem_cons_self
  | node l r => exact List.mem_append_right _ List.mem_cons_self

theorem cells_positive (tree : HashTree) : 0 < tree.cells := by
  cases tree <;> simp only [cells] <;> omega

theorem subtree_cells (tree sub : HashTree) (mem : sub ∈ tree.nodes) : sub.cells ≤ tree.cells := by
  induction tree with
  | leaf i => cases List.mem_singleton.mp mem; exact le_rfl
  | node l r il ir =>
    rcases List.mem_append.mp mem with child | last
    · rcases List.mem_append.mp child with left | right
      · have h := il left; dsimp only [cells]; omega
      · have h := ir right; dsimp only [cells]; omega
    · cases List.mem_singleton.mp last; exact le_rfl

theorem subtree_leaves_subset (tree sub : HashTree) (mem : sub ∈ tree.nodes) :
    ∀ i ∈ sub.leaves, i ∈ tree.leaves := by
  induction tree with
  | leaf j => cases List.mem_singleton.mp mem; exact fun _ h => h
  | node l r il ir =>
    rcases List.mem_append.mp mem with child | last
    · rcases List.mem_append.mp child with left | right
      · exact fun i hi => List.mem_append_left _ (il left i hi)
      · exact fun i hi => List.mem_append_right _ (ir right i hi)
    · cases List.mem_singleton.mp last; exact fun _ h => h

theorem leaves_nonempty (tree : HashTree) : ∃ i, i ∈ tree.leaves := by
  induction tree with
  | leaf i => exact ⟨i,List.mem_cons_self⟩
  | node l r il _ =>
    obtain ⟨i,hi⟩ := il
    exact ⟨i,List.mem_append_left _ hi⟩

theorem nodes_nodup (tree : HashTree) (distinct : tree.leaves.Nodup) : tree.nodes.Nodup := by
  induction tree with
  | leaf i => simp only [nodes,List.nodup_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_self]
  | node l r il ir =>
    have dl : l.leaves.Nodup := (List.nodup_append.mp distinct).1
    have dr : r.leaves.Nodup := (List.nodup_append.mp distinct).2.1
    have disjoint : ∀ sub ∈ l.nodes, ∀ other ∈ r.nodes, sub ≠ other := by
      intro sub hl other hr eq
      subst other
      obtain ⟨i,hi⟩ := leaves_nonempty sub
      exact (List.nodup_append.mp distinct).2.2 i
        (subtree_leaves_subset l sub hl i hi) i (subtree_leaves_subset r sub hr i hi) rfl
    have childDistinct : (l.nodes ++ r.nodes).Nodup := List.nodup_append.mpr ⟨il dl,ir dr,disjoint⟩
    have rootOut : .node l r ∉ l.nodes ++ r.nodes := by
      intro mem
      rcases List.mem_append.mp mem with hl | hr
      · have h := subtree_cells l (.node l r) hl
        have pos := cells_positive r
        dsimp only [cells] at h; omega
      · have h := subtree_cells r (.node l r) hr
        have pos := cells_positive l
        dsimp only [cells] at h; omega
    exact List.nodup_append.mpr ⟨childDistinct,by simp,
      by
        intro sub mem other ho eq
        cases List.mem_singleton.mp ho
        exact rootOut (eq ▸ mem)⟩

theorem parent_values_injective (a b c d : State)
    (eq : Fixed.nodeAddress a b = Fixed.nodeAddress c d) : a = c ∧ b = d := by
  constructor
  · apply ReadScope.bytes_injective
    simpa only [parent_touch_candidate] using congrArg touchCandidate eq
  · have suffix (x y : State) : Round123.seedSuffix (Fixed.nodeAddress x y) = bytes y := by
      simp [Round123.seedSuffix,Fixed.nodeAddress,List.append_assoc,bytes_length,List.drop_append]
    apply ReadScope.bytes_injective
    simpa only [suffix] using congrArg Round123.seedSuffix eq

/-- Local oracle injectivity extends from addresses to full hash expressions.
The leaf/node frame lengths make unequal-height expressions incompatible. -/
theorem values_injective (leafAddress : Nat → Bytes) (H : Bytes → State)
    (a b : HashTree)
    (width : ∀ i, (leafAddress i).length = 514)
    (distinct : ∀ i ∈ a.leaves ++ b.leaves, ∀ j ∈ a.leaves ++ b.leaves,
      leafAddress i = leafAddress j → i = j)
    (clean : ∀ x ∈ a.inputs leafAddress H ++ b.inputs leafAddress H,
      ∀ y ∈ a.inputs leafAddress H ++ b.inputs leafAddress H,
      H x = H y → x = y)
    (same : a.value leafAddress H = b.value leafAddress H) : a = b := by
  induction a generalizing b with
  | leaf i =>
    have eq := clean _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,self_node _,rfl⟩))
      _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,self_node _,rfl⟩)) (by simpa only [value_address] using same)
    cases b with
    | leaf j =>
      have ij := distinct i (by simp [leaves]) j (by simp [leaves]) eq
      rw [ij]
    | node l r =>
      have len := congrArg List.length eq
      simp only [address,width,Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length] at len
      omega
  | node l r il ir =>
    have eq := clean _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,self_node _,rfl⟩))
      _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,self_node _,rfl⟩)) (by simpa only [value_address] using same)
    cases b with
    | leaf j =>
      have len := congrArg List.length eq
      simp only [address,width,Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length] at len
      omega
    | node u v =>
      have childEq : l.value leafAddress H = u.value leafAddress H ∧
          r.value leafAddress H = v.value leafAddress H := parent_values_injective _ _ _ _ eq
      have inclL : ∀ input ∈ l.inputs leafAddress H ++ u.inputs leafAddress H,
          input ∈ (HashTree.node l r).inputs leafAddress H ++ (HashTree.node u v).inputs leafAddress H := by
        simp only [inputs,nodes,List.map_append,List.mem_append]
        tauto
      have inclR : ∀ input ∈ r.inputs leafAddress H ++ v.inputs leafAddress H,
          input ∈ (HashTree.node l r).inputs leafAddress H ++ (HashTree.node u v).inputs leafAddress H := by
        simp only [inputs,nodes,List.map_append,List.mem_append]
        tauto
      have left := il u (by
        intro i hi j hj eq
        apply distinct i ?_ j ?_ eq
        all_goals simp only [leaves,List.mem_append] at *; tauto)
        (fun x hx y hy eq => clean x (inclL x hx) y (inclL y hy) eq) childEq.1
      have right := ir v (by
        intro i hi j hj eq
        apply distinct i ?_ j ?_ eq
        all_goals simp only [leaves,List.mem_append] at *; tauto)
        (fun x hx y hy eq => clean x (inclR x hx) y (inclR y hy) eq) childEq.2
      rw [left,right]

#print axioms value_address
#print axioms nodes_nodup
#print axioms values_injective
end HashTree
end AspisRR.Round176
end
