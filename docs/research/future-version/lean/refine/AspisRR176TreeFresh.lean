import AspisRR176TreeShape

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round176
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

namespace HashTree

theorem subtree_nodes_subset (tree sub : HashTree) (mem : sub ∈ tree.nodes) :
    ∀ node ∈ sub.nodes, node ∈ tree.nodes := by
  induction tree with
  | leaf i => cases List.mem_singleton.mp mem; exact fun _ h => h
  | node l r il ir =>
    rcases List.mem_append.mp mem with child | last
    · rcases List.mem_append.mp child with left | right
      · exact fun node h => List.mem_append_left _ (List.mem_append_left _ (il left node h))
      · exact fun node h => List.mem_append_left _ (List.mem_append_right _ (ir right node h))
    · cases List.mem_singleton.mp last; exact fun _ h => h

theorem subtree_inputs_subset (leafAddress : Nat → Bytes) (H : Bytes → State)
    (tree sub : HashTree) (mem : sub ∈ tree.nodes) :
    ∀ input ∈ sub.inputs leafAddress H, input ∈ tree.inputs leafAddress H := by
  intro input hi
  obtain ⟨node,hn,rfl⟩ := List.mem_map.mp hi
  exact List.mem_map.mpr ⟨node,subtree_nodes_subset tree sub mem node hn,rfl⟩

/-- Distinct leaf coordinates and local hash injectivity imply distinct
logical tree input addresses. This is proved before any law is renewed. -/
theorem inputs_nodup (leafAddress : Nat → Bytes) (H : Bytes → State) (tree : HashTree)
    (width : ∀ i, (leafAddress i).length = 514)
    (leafNodup : tree.leaves.Nodup)
    (leafInjective : ∀ i ∈ tree.leaves, ∀ j ∈ tree.leaves,
      leafAddress i = leafAddress j → i = j)
    (clean : ∀ x ∈ tree.inputs leafAddress H, ∀ y ∈ tree.inputs leafAddress H,
      H x = H y → x = y) : (tree.inputs leafAddress H).Nodup := by
  apply (List.nodup_map_iff_inj_on (nodes_nodup tree leafNodup)).mpr
  intro a ha b hb eq
  apply values_injective leafAddress H a b width
  · intro i hi j hj same
    have lift (k : Nat) (hk : k ∈ a.leaves ++ b.leaves) : k ∈ tree.leaves := by
      rcases List.mem_append.mp hk with left | right
      · exact subtree_leaves_subset tree a ha k left
      · exact subtree_leaves_subset tree b hb k right
    exact leafInjective i (lift i hi) j (lift j hj) same
  · intro x hx y hy same
    have lift (input : Bytes) (hi : input ∈ a.inputs leafAddress H ++ b.inputs leafAddress H) :
        input ∈ tree.inputs leafAddress H := by
      rcases List.mem_append.mp hi with left | right
      · exact subtree_inputs_subset leafAddress H tree a ha input left
      · exact subtree_inputs_subset leafAddress H tree b hb input right
    exact clean x (lift x hx) y (lift y hy) same
  · simpa only [value_address,eq]

def perfect : Nat → Nat → HashTree
  | 0,i => .leaf i
  | n+1,i => .node (perfect n (2*i)) (perfect n (2*i+1))

theorem perfect_leaf_bounds (n i j : Nat) (mem : j ∈ (perfect n i).leaves) :
    i*2^n ≤ j ∧ j < (i+1)*2^n := by
  induction n generalizing i with
  | zero => cases List.mem_singleton.mp mem; simp
  | succ n ih =>
    rcases List.mem_append.mp mem with left | right
    · have h := ih (2*i) left
      rw [pow_succ]
      constructor <;> nlinarith [Nat.two_pow_pos n]
    · have h := ih (2*i+1) right
      rw [pow_succ]
      constructor <;> nlinarith [Nat.two_pow_pos n]

theorem perfect_leaves_nodup (n i : Nat) : (perfect n i).leaves.Nodup := by
  induction n generalizing i with
  | zero => simp only [perfect,leaves,List.nodup_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_self]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨ih (2*i),ih (2*i+1),?_⟩
    intro a ha b hb eq
    subst b
    have l := perfect_leaf_bounds n (2*i) a ha
    have r := perfect_leaf_bounds n (2*i+1) a hb
    omega

/-- The syntax is the existing indexed honest tree, with the identical
postorder input sequence. No concrete height is normalized. -/
theorem perfect_value (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (n i : Nat) :
    (perfect n i).value (Round163Core.indexedAddress σ b) H =
      Round163Core.indexedValue σ b H n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [perfect,value,ih,Round163Core.indexedValue]

theorem perfect_inputs (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (n i : Nat) :
    (perfect n i).inputs (Round163Core.indexedAddress σ b) H =
      (Round163Core.indexedLog σ b H n i).map Prod.fst := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [inputs,perfect,nodes,List.map_append,List.map_cons,List.map_nil,address,
      perfect_value,Round163Core.indexedLog]
    rw [← ih (2*i),← ih (2*i+1)]
    rfl

/-- A local fresh-tree criterion stated on the original indexed log.
The clean hypothesis is address-output injectivity, not an independence law. -/
theorem indexed_inputs_nodup (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat)
    (salts : ∀ j ∈ (perfect n i).leaves, ∀ k ∈ (perfect n i).leaves,
      σ b j = σ b k → j = k)
    (clean : ∀ x ∈ (Round163Core.indexedLog σ b H n i).map Prod.fst,
      ∀ y ∈ (Round163Core.indexedLog σ b H n i).map Prod.fst, H x = H y → x = y) :
    ((Round163Core.indexedLog σ b H n i).map Prod.fst).Nodup := by
  rw [← perfect_inputs]
  apply inputs_nodup _ H _ (fun j => by
    rw [indexed_address_frame]
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length])
    (perfect_leaves_nodup n i)
  · intro j hj k hk eq
    apply salts j hj k hk
    exact Round124.address_salt
      (Round163Core.indexedLeaf σ b j b.label b.root)
      (Round163Core.indexedLeaf σ b k b.label b.root) eq
  · simpa only [perfect_inputs] using clean

#print axioms inputs_nodup
#print axioms perfect_leaf_bounds
#print axioms perfect_leaves_nodup
#print axioms perfect_value
#print axioms perfect_inputs
#print axioms indexed_inputs_nodup
end HashTree
end AspisRR.Round176
end
