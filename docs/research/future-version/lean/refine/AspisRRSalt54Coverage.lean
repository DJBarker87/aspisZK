import AspisRRSalt53Marker

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt54
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50

/-- Every indexed leaf of a valid address-parameterised build has its actual receipt. -/
theorem covered_leaf_receipt (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : Round50.TreeBuild n) (i j : Nat) (l : Leaf)
    (good : valid node x h r id t root i b) (member : (j,l) ∈ b.leaves) :
    l.instanceId = id ∧ l.root = root ∧
      ∃ v p c o, r.eventAt j = some (.commit t l v p c o) ∧
        receivedAt node x h r j l.address v = l.label := by
  induction b generalizing i with
  | leaf k q =>
    have eq := List.mem_singleton.mp member
    have ej : j = k := congrArg Prod.fst eq
    have el : l = q := congrArg Prod.snd eq
    subst j
    subst l
    exact ⟨good.1,good.2.1,good.2.2.2⟩
  | node k a b v ia ib =>
    rcases List.mem_append.mp member with ha | hb
    · exact ia (2*i) good.2.2.2.1 ha
    · exact ib (2*i+1) good.2.2.2.2 hb

/-- Every indexed internal node of a valid build has an actual node event. -/
theorem covered_node_event (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (k : Nat) (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : Round50.TreeBuild n) (i : Nat) (q : NodeReceipt)
    (good : valid node x h r id t root i b) (member : q ∈ b.nodes k id t i) :
    q.call = k ∧ ∃ le re v p c o,
      r.eventAt q.event = some (.buildNode q.instanceId q.tree q.level q.index le re
        q.left q.right v p c o) := by
  induction b generalizing i with
  | leaf j l => cases member
  | node j a b value ia ib =>
    rcases List.mem_cons.mp member with eq | mem
    · subst q
      obtain ⟨v,p,c,o,atEvent,_⟩ := good.2.2.1
      exact ⟨rfl,a.event,b.event,v,p,c,o,atEvent⟩
    · rcases List.mem_append.mp mem with ha | hb
      · exact ia (2*i) good.2.2.2.1 ha
      · exact ib (2*i+1) good.2.2.2.2 hb

/-- A leaf listed by the nodeC stage build has its recorded label receipt. -/
theorem stage_leaf_receipt (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (j : Nat) (l : Leaf)
    (member : (j,l) ∈ (RoundSalt47.build nodeC
      (stageLeaf D tape h m y c id root K) K n 0 0).leaves) :
    l.instanceId = id ∧ l.root = root ∧
      ∃ v pole flag origin, (stageRun D tape h m y c id root K n).eventAt j =
        some (.commit (famT (stageFamily y)) l v pole flag origin) ∧
        receivedAt nodeC x start (stageRun D tape h m y c id root K n)
          j l.address v = l.label := by
  exact covered_leaf_receipt nodeC x start _ id _ root _ 0 j l
    (RoundSalt53.stage_valid D tape h start m y c id root K n x agree) member

/-- A node listed by the nodeC stage build has its matching structured event. -/
theorem stage_node_event (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (q : NodeReceipt)
    (member : q ∈ (RoundSalt47.build nodeC
      (stageLeaf D tape h m y c id root K) K n 0 0).nodes 0 id (famT (stageFamily y)) 0) :
    q.call = 0 ∧ ∃ le re v pole flag origin,
      (stageRun D tape h m y c id root K n).eventAt q.event =
        some (.buildNode q.instanceId q.tree q.level q.index le re q.left q.right v pole flag origin) := by
  exact covered_node_event nodeC x start _ 0 id _ root _ 0 q
    (RoundSalt53.stage_valid D tape h start m y c id root K n x agree) member

#print axioms covered_leaf_receipt
#print axioms covered_node_event
#print axioms stage_leaf_receipt
#print axioms stage_node_event
end AspisRR.RoundSalt54
end
