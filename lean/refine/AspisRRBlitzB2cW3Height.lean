import AspisRRBlitzB2cW2Descent

/-! Depth recognition from typed leaves and actual provider construction
receipts. No provider premise mentions a verifier or accepted query. -/
set_option autoImplicit false
namespace AspisRR.BlitzB2cW3
open AspisRR.BlitzB2cW2

namespace PartialTree
variable {A D : Type}
/-- The provider's expanded leaf digests are backed by leaf-grammar reads. -/
def LeafRecorded (leaf : A → Prop) (log : List (A × D)) :
    {n : Nat} → BlitzB2cW2.PartialTree D n → Prop
  | _, .sealed _ => True
  | _, .leaf d => ∃ a, leaf a ∧ (a,d) ∈ log
  | _, .branch _ l r => LeafRecorded leaf log l ∧ LeafRecorded leaf log r
end PartialTree

namespace Opening
variable {A D : Type}
def LeafTyped (leaf : A → Prop) : {n : Nat} → BlitzB2cW2.Opening A D n → Prop
  | _, .leaf a => leaf a
  | _, .left child _ => LeafTyped leaf child
  | _, .right _ child => LeafTyped leaf child

/-- Different path depths cannot authenticate the same provider subtree
outside collision/frontier events when leaf and node addresses are disjoint. -/
theorem depth_eq {n m : Nat} (node : D → D → A) (leaf : A → Prop) (H : A → D)
    (log : List (A × D))
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (binding : ∀ a b, (a,H a) ∈ log → (b,H b) ∈ log → H a = H b → a = b)
    (node_inj : ∀ a b c d, node a b = node c d → a = c ∧ b = d)
    (separate : ∀ a, leaf a → ∀ l r, a ≠ node l r)
    (tree : BlitzB2cW2.PartialTree D n) (p : BlitzB2cW2.Opening A D m)
    (built : tree.Recorded node log) (leaves : PartialTree.LeafRecorded leaf log tree)
    (typed : LeafTyped leaf p)
    (logged : ∀ a ∈ p.reads node H, (a,H a) ∈ log)
    (noFrontier : ∀ a ∈ p.reads node H, H a ∉ tree.frontier)
    (root : p.digest node H = tree.root) : m = n := by
  induction tree generalizing m with
  | sealed d =>
    have bad := noFrontier _ (BlitzB2cW2.Opening.address_mem node H p)
    exact False.elim (bad (by simpa only [← BlitzB2cW2.Opening.digest_eq node H p,
      root, BlitzB2cW2.PartialTree.root, BlitzB2cW2.PartialTree.frontier] using List.mem_singleton_self d))
  | leaf d =>
    obtain ⟨a, ha, receipt⟩ := leaves
    have value : H a = d := (consistent _ receipt).symm
    have stored : (a,H a) ∈ log := by rw [value]; exact receipt
    cases p with
    | leaf b => rfl
    | left child sibling =>
      have eq := binding _ a (logged _ List.mem_cons_self) stored (root.trans value.symm)
      exact False.elim (separate a ha _ _ eq.symm)
    | right sibling child =>
      have eq := binding _ a (logged _ List.mem_cons_self) stored (root.trans value.symm)
      exact False.elim (separate a ha _ _ eq.symm)
  | branch d l r il ir =>
    have value : H (node l.root r.root) = d := (consistent _ built.1).symm
    have stored : (node l.root r.root,H (node l.root r.root)) ∈ log := by
      rw [value]; exact built.1
    cases p with
    | leaf a =>
      have eq := binding a _ (logged _ List.mem_cons_self) stored (root.trans value.symm)
      exact False.elim (separate a typed _ _ eq)
    | left child sibling =>
      have eq := binding _ _ (logged _ List.mem_cons_self) stored (root.trans value.symm)
      have children := node_inj _ _ _ _ eq
      exact congrArg Nat.succ (il child built.2.1 leaves.1 typed
        (fun a ha => logged a (List.mem_cons_of_mem _ ha))
        (fun a ha hm => noFrontier a (List.mem_cons_of_mem _ ha) (List.mem_append_left _ hm)) children.1)
    | right sibling child =>
      have eq := binding _ _ (logged _ List.mem_cons_self) stored (root.trans value.symm)
      have children := node_inj _ _ _ _ eq
      exact congrArg Nat.succ (ir child built.2.2 leaves.2 typed
        (fun a ha => logged a (List.mem_cons_of_mem _ ha))
        (fun a ha hm => noFrontier a (List.mem_cons_of_mem _ ha) (List.mem_append_right _ hm)) children.2)

/-- A hit of a provider's top address occurs at its own depth. The programmed
top answer is not used: comparison begins at the two children. -/
theorem top_depth_eq {n m : Nat} (node : D → D → A) (leaf : A → Prop) (H : A → D)
    (log : List (A × D))
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (binding : ∀ a b, (a,H a) ∈ log → (b,H b) ∈ log → H a = H b → a = b)
    (node_inj : ∀ a b c d, node a b = node c d → a = c ∧ b = d)
    (separate : ∀ a, leaf a → ∀ l r, a ≠ node l r)
    (l r : BlitzB2cW2.PartialTree D n) (p : BlitzB2cW2.Opening A D (m+1))
    (built : l.Recorded node log ∧ r.Recorded node log)
    (leaves : PartialTree.LeafRecorded leaf log l ∧ PartialTree.LeafRecorded leaf log r)
    (typed : LeafTyped leaf p)
    (logged : ∀ a ∈ (p.reads node H).tail, (a,H a) ∈ log)
    (noFrontier : ∀ a ∈ (p.reads node H).tail, H a ∉ l.frontier ++ r.frontier)
    (top : p.address node H = node l.root r.root) : m = n := by
  cases p with
  | left child sibling =>
    exact depth_eq node leaf H log consistent binding node_inj separate l child built.1 leaves.1 typed
      logged (fun a ha hm => noFrontier a ha (List.mem_append_left _ hm))
      (node_inj _ _ _ _ top).1
  | right sibling child =>
    exact depth_eq node leaf H log consistent binding node_inj separate r child built.2 leaves.2 typed
      logged (fun a ha hm => noFrontier a ha (List.mem_append_right _ hm))
      (node_inj _ _ _ _ top).2
end Opening

open FS AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisRR.RealReuseKS

def SaltedLeaf (a : Bytes) : Prop :=
  ∃ (tag : Fin 256) (payload : Bytes) (salt : State),
    a = AspisRR.Fixed.saltedLeafAddress tag payload salt

/-- Depth recognition at the EXISTING collision/target events. Only the
provider's actual leaf receipts are added to the old construction premises. -/
theorem closing_depth_or_bad {O : Type} {m : Nat}
    (iv : State) (Q : Nat) (H : Bytes → State) (lane : View Bytes State O)
    (targets : List State) (l r : BlitzB2cW2.PartialTree State 17)
    (p : BlitzB2cW2.Opening Bytes State (m+1))
    (consistent : ∀ av ∈ lane.1, av.2 = H av.1)
    (budget : firstReads emptyTable lane.1 ≤ Q)
    (built : l.Recorded node lane.1 ∧ r.Recorded node lane.1)
    (leaves : PartialTree.LeafRecorded SaltedLeaf lane.1 l ∧
      PartialTree.LeafRecorded SaltedLeaf lane.1 r)
    (typed : Opening.LeafTyped SaltedLeaf p)
    (logged : ∀ a ∈ (p.reads node H).tail, (a,H a) ∈ lane.1)
    (frontier : ∀ d ∈ l.frontier ++ r.frontier, d ∈ targets)
    (top : p.address node H = node l.root r.root) :
    m = 17 ∨ BinCombinedMerkleCollision.Coll iv Q lane ∨ TargetHit targets lane := by
  classical
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q lane
  · exact Or.inr (Or.inl coll)
  by_cases hit : TargetHit targets lane
  · exact Or.inr (Or.inr hit)
  left
  apply Opening.top_depth_eq node SaltedLeaf H lane.1 consistent
    (fun a b ha hb eq => (AspisRR.Round50.recorded_equal_or_collision iv Q H lane
      consistent budget a b ha hb eq).resolve_right coll)
    binary_node_injective _ l r p built leaves typed logged _ top
  · rintro a ⟨tag, payload, salt, rfl⟩ left right
    exact leaf_ne_node tag payload salt left right
  · intro a ha hd
    exact hit ⟨(a,H a), logged a ha, frontier _ hd⟩

#check @closing_depth_or_bad
#print axioms closing_depth_or_bad

#check @Opening.depth_eq
#print axioms Opening.depth_eq
#check @Opening.top_depth_eq
#print axioms Opening.top_depth_eq
end AspisRR.BlitzB2cW3
