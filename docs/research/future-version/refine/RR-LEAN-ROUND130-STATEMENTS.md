# Round 130 — complete source statements and definitions

All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR130RoutingAudit.lean

SHA256: 0a5f28cef89a43b82a236092366b2446c6a600b373da606fcdb54dbd32c622c2

```lean
   1: import AspisRR129CoverageObstruction
   2: import AspisRR80DescentAudit
   3: import AspisRR64MissingLabelSHA2
   4: 
   5: /-! Routing audit. Existing events and the exact Round128 coverage relation
   6: are unchanged. These local results do not assert an accepted-game inclusion. -/
   7: set_option autoImplicit false
   8: noncomputable section
   9: namespace AspisRR.Round130
  10: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
  11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  13: open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  14: open AspisRR.VisitTrace
  15: attribute [local instance] Classical.propDecidable
  16: 
  17: /-- The earlier prediction branch really is the existing Coll. The child
  18: read and parent read are in the same consistent, budgeted log. -/
  19: theorem earlier_parent_collision {O : Type} (iv : State) (Q : Nat)
  20:     (H : Bytes → State) (v : View Bytes State O)
  21:     (consistent : ∀ q ∈ v.1, q.2 = H q.1)
  22:     (budget : firstReads emptyTable v.1 ≤ Q)
  23:     (children : BinMerkle32Path.Children) (slot : Fin 2) (a : Bytes)
  24:     (childRead : Read v.1 a)
  25:     (parentRead : Read v.1 (Fixed.nodeAddress (children 0) (children 1)))
  26:     (answer : H a = children slot)
  27:     (notEarlier : ¬ Before v.1 a (Fixed.nodeAddress (children 0) (children 1))) :
  28:     BinCombinedMerkleCollision.Coll iv Q v := by
  29:   by_contra off
  30:   apply notEarlier
  31:   have parent := parentRead
  32:   have eta : (![children 0,children 1] : BinMerkle32Path.Children) = children := by
  33:     funext i; fin_cases i <;> rfl
  34:   rw [← Round51.node_address,eta] at parent ⊢
  35:   exact BinRawByteCollisionTargets.child_before_node iv H v.1 Q
  36:     consistent budget off children slot a childRead parent answer
  37: 
  38: /-- A node query containing a hidden label is not a query of that leaf's
  39: salted preimage. This refutes the proposed material-body identification;
  40: it does not assert absence of the full semantic event on an accepted game. -/
  41: theorem parent_not_leaf_preimage (calls : List (Invocation SRun))
  42:     (l : Leaf) (left right answer : State) :
  43:     ¬ Round64.UnseenPreimage calls [(Fixed.nodeAddress left right,answer)]
  44:       l.address l := by
  45:   rintro ⟨_,mem,_⟩
  46:   have eq := List.mem_singleton.mp mem
  47:   have addr := congrArg Prod.fst eq
  48:   have byte : (0x10 : Fin 256) = 0x12 :=
  49:     Option.some.inj (congrArg List.head? addr)
  50:   exact (by decide : (0x10 : Fin 256) ≠ 0x12) byte
  51: 
  52: /-- Even a fresh ACTUAL first parent does not remove the counterfactual
  53: cached parent from Round128's universal two-run premise. The baseline and
  54: owning cache entry are retained exactly, with the complete height18 builder. -/
  55: theorem actual_first_parent_fresh_but_universal_coverage_false
  56:     (kind : Tree) (own : Leaf) (source : Round84.SourceLeaf kind own)
  57:     (position : own.position = 0) :
  58:     let t := Round129.baseline own.address
  59:     t own.address = none ∧
  60:     put t own.address (fun _ => 1)
  61:       (Fixed.nodeAddress (Round129.labels (fun _ => 1) 0)
  62:         (Round129.labels (fun _ => 1) 1)) = none ∧
  63:     ¬ (∀ v w, FreshCoverage
  64:       (Round128.LeafSubstitution
  65:         (Round128.replaceLeaf (fun _ _ => 0) own.position v)
  66:         (Round128.replaceLeaf (fun _ _ => 0) own.position w))
  67:       (Round128.nodes (Round89.treeHeight kind)
  68:         (Round128.replaceLeaf (fun _ _ => 0) own.position v) 0)
  69:       (Round128.nodes (Round89.treeHeight kind)
  70:         (Round128.replaceLeaf (fun _ _ => 0) own.position w) 0)
  71:       (put t own.address v) (put t own.address w)) := by
  72:   intro t
  73:   obtain ⟨fresh,obstruction⟩ :=
  74:     Round129.height18_coverage_obstruction kind own source position
  75:   refine ⟨fresh,?_,obstruction⟩
  76:   have sep := (Round129.source_leaf_ne_parent kind own source
  77:     (Round129.labels (fun _ => 1) 0) (Round129.labels (fun _ => 1) 1)).symm
  78:   have different := Round129.changed_parent.symm
  79:   have sep' : Fixed.nodeAddress (fun _ => 1) (fun _ => 0) ≠ own.address := by
  80:     simpa [Round129.labels,Round128.replaceLeaf] using sep
  81:   have different' : Fixed.nodeAddress (fun _ => 1) (fun _ => 0) ≠
  82:       Fixed.nodeAddress (fun _ => 0) (fun _ => 0) := by
  83:     simpa [Round129.labels,Round128.replaceLeaf] using different
  84:   simp [put,t,Round129.baseline,Round129.labels,Round128.replaceLeaf,sep',different']
  85: 
  86: #print axioms earlier_parent_collision
  87: #print axioms parent_not_leaf_preimage
  88: #print axioms actual_first_parent_fresh_but_universal_coverage_false
  89: end AspisRR.Round130
```
