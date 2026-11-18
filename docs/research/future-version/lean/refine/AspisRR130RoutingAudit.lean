import AspisRR129CoverageObstruction
import AspisRR80DescentAudit
import AspisRR64MissingLabelSHA2

/-! Routing audit. Existing events and the exact Round128 coverage relation
are unchanged. These local results do not assert an accepted-game inclusion. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round130
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- The earlier prediction branch really is the existing Coll. The child
read and parent read are in the same consistent, budgeted log. -/
theorem earlier_parent_collision {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (children : BinMerkle32Path.Children) (slot : Fin 2) (a : Bytes)
    (childRead : Read v.1 a)
    (parentRead : Read v.1 (Fixed.nodeAddress (children 0) (children 1)))
    (answer : H a = children slot)
    (notEarlier : ¬ Before v.1 a (Fixed.nodeAddress (children 0) (children 1))) :
    BinCombinedMerkleCollision.Coll iv Q v := by
  by_contra off
  apply notEarlier
  have parent := parentRead
  have eta : (![children 0,children 1] : BinMerkle32Path.Children) = children := by
    funext i; fin_cases i <;> rfl
  rw [← Round51.node_address,eta] at parent ⊢
  exact BinRawByteCollisionTargets.child_before_node iv H v.1 Q
    consistent budget off children slot a childRead parent answer

/-- A node query containing a hidden label is not a query of that leaf's
salted preimage. This refutes the proposed material-body identification;
it does not assert absence of the full semantic event on an accepted game. -/
theorem parent_not_leaf_preimage (calls : List (Invocation SRun))
    (l : Leaf) (left right answer : State) :
    ¬ Round64.UnseenPreimage calls [(Fixed.nodeAddress left right,answer)]
      l.address l := by
  rintro ⟨_,mem,_⟩
  have eq := List.mem_singleton.mp mem
  have addr := congrArg Prod.fst eq
  have byte : (0x10 : Fin 256) = 0x12 :=
    Option.some.inj (congrArg List.head? addr)
  exact (by decide : (0x10 : Fin 256) ≠ 0x12) byte

/-- Even a fresh ACTUAL first parent does not remove the counterfactual
cached parent from Round128's universal two-run premise. The baseline and
owning cache entry are retained exactly, with the complete height18 builder. -/
theorem actual_first_parent_fresh_but_universal_coverage_false
    (kind : Tree) (own : Leaf) (source : Round84.SourceLeaf kind own)
    (position : own.position = 0) :
    let t := Round129.baseline own.address
    t own.address = none ∧
    put t own.address (fun _ => 1)
      (Fixed.nodeAddress (Round129.labels (fun _ => 1) 0)
        (Round129.labels (fun _ => 1) 1)) = none ∧
    ¬ (∀ v w, FreshCoverage
      (Round128.LeafSubstitution
        (Round128.replaceLeaf (fun _ _ => 0) own.position v)
        (Round128.replaceLeaf (fun _ _ => 0) own.position w))
      (Round128.nodes (Round89.treeHeight kind)
        (Round128.replaceLeaf (fun _ _ => 0) own.position v) 0)
      (Round128.nodes (Round89.treeHeight kind)
        (Round128.replaceLeaf (fun _ _ => 0) own.position w) 0)
      (put t own.address v) (put t own.address w)) := by
  intro t
  obtain ⟨fresh,obstruction⟩ :=
    Round129.height18_coverage_obstruction kind own source position
  refine ⟨fresh,?_,obstruction⟩
  have sep := (Round129.source_leaf_ne_parent kind own source
    (Round129.labels (fun _ => 1) 0) (Round129.labels (fun _ => 1) 1)).symm
  have different := Round129.changed_parent.symm
  have sep' : Fixed.nodeAddress (fun _ => 1) (fun _ => 0) ≠ own.address := by
    simpa [Round129.labels,Round128.replaceLeaf] using sep
  have different' : Fixed.nodeAddress (fun _ => 1) (fun _ => 0) ≠
      Fixed.nodeAddress (fun _ => 0) (fun _ => 0) := by
    simpa [Round129.labels,Round128.replaceLeaf] using different
  simp [put,t,Round129.baseline,Round129.labels,Round128.replaceLeaf,sep',different']

#print axioms earlier_parent_collision
#print axioms parent_not_leaf_preimage
#print axioms actual_first_parent_fresh_but_universal_coverage_false
end AspisRR.Round130
