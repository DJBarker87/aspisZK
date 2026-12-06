import AspisRRBlitzB2cW2Tree
import AspisRRRealReuseKS
import AspisRRKS23Auth

/-! Partial-tree descent instantiated at the real separated-node grammar and
EXISTING collision and fixed-target events. No new exceptional probability. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2cW2
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.RealReuseKS
attribute [local instance] Classical.propDecidable

abbrev node := AspisRR.RoundKS9.nodeC 0xFF

theorem binary_node_injective (a b c d : State) (eq : node a b = node c d) :
    a = c ∧ b = d := by
  have pair := AspisRR.RoundKS23.node_injective
    (a₁ := fun i => if i = 0 then a else b) (a₂ := fun i => if i = 0 then c else d)
    (by simpa only [AspisRR.RoundKS23.node, ite_true, show (1 : Fin 2) ≠ 0 by decide,
      ite_false] using eq)
  exact ⟨by simpa using congrFun pair 0, by simpa using congrFun pair 1⟩

/-- The ordinary below-root part uses the already charged Coll and TargetHit.
Every sealed frontier digest must actually be in the fixed draw target list. -/
theorem path_inside_or_bad {O : Type} {n : Nat}
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (targets : List State) (tree : PartialTree State n) (p : Opening Bytes State n)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (built : tree.Recorded node v.1)
    (logged : ∀ a ∈ p.reads node H, (a, H a) ∈ v.1)
    (frontier : ∀ d ∈ tree.frontier, d ∈ targets)
    (root : p.digest node H = tree.root) :
    p.Inside tree ∨ BinCombinedMerkleCollision.Coll iv Q v ∨ TargetHit targets v := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr (Or.inl coll)
  by_cases hit : TargetHit targets v
  · exact Or.inr (Or.inr hit)
  left
  apply Opening.inside_of_no_frontier node H v.1 consistent
    (fun a b ha hb eq => (AspisRR.Round50.recorded_equal_or_collision iv Q H v
      consistent budget a b ha hb eq).resolve_right coll)
    binary_node_injective tree p built logged _ root
  intro a ha hd
  exact hit ⟨(a, H a), logged a ha, frontier _ hd⟩

/-- The programmed top is deliberately NOT required to be a plain-oracle read.
Equality of its ADDRESS gives its two children. Only the child path is logged.
This is the precise useful local theorem for a root-closing patch. -/
theorem below_programmed_top {O : Type} {n : Nat}
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (targets : List State) (root : State) (l r : PartialTree State n)
    (p : Opening Bytes State (n+1))
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (leftBuilt : l.Recorded node v.1) (rightBuilt : r.Recorded node v.1)
    (logged : ∀ a ∈ (p.reads node H).tail, (a, H a) ∈ v.1)
    (frontier : ∀ d ∈ l.frontier ++ r.frontier, d ∈ targets)
    (top : p.address node H = node l.root r.root) :
    p.position ∈ Opening.positions (.branch root l r) ∨
      BinCombinedMerkleCollision.Coll iv Q v ∨ TargetHit targets v := by
  have inside : p.Inside (.branch root l r) ∨
      BinCombinedMerkleCollision.Coll iv Q v ∨ TargetHit targets v := by
    cases p with
    | left child sibling =>
      have children := binary_node_injective _ _ _ _ top
      exact path_inside_or_bad iv Q H v targets l child consistent budget leftBuilt logged
        (fun d hd => frontier d (List.mem_append_left _ hd)) children.1
    | right sibling child =>
      have children := binary_node_injective _ _ _ _ top
      exact path_inside_or_bad iv Q H v targets r child consistent budget rightBuilt logged
        (fun d hd => frontier d (List.mem_append_right _ hd)) children.2
  exact inside.imp (Opening.inside_position p (.branch root l r)) id

/-- OPEN, ONE verifier path check. At a root-kind patched read, identify that
read as the final (depth 18) node of this path, and transport its 18 below-top
reads to the plain lane. Node address shape alone cannot establish this. -/
def VerifierTopPathResidual (K H : Bytes → State) (laneLog : List (Bytes × State))
    (patchedAddress : Bytes) (p : Opening Bytes State 18) : Prop :=
  p.address node K = patchedAddress ∧
  p.address node H = patchedAddress ∧
  ∀ a ∈ (p.reads node H).tail, (a, H a) ∈ laneLog

/-- OPEN, ONE provider construction: its below-root partial trees are recorded
and every opaque frontier is protected by the actual fixed target list.
This does not claim any verifier opening belongs to the tree. -/
def ProviderFrontierResidual {n : Nat} (l r : PartialTree State n)
    (laneLog : List (Bytes × State)) (targets : List State) : Prop :=
  l.Recorded node laneLog ∧ r.Recorded node laneLog ∧
    ∀ d ∈ l.frontier ++ r.frontier, d ∈ targets

#check @binary_node_injective
#print axioms binary_node_injective
#check @path_inside_or_bad
#print axioms path_inside_or_bad
#check @below_programmed_top
#print axioms below_programmed_top
#print VerifierTopPathResidual
#print ProviderFrontierResidual
end AspisRR.BlitzB2cW2
end
