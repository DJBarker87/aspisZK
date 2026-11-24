import AspisRRSalt54Coverage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt55
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.Round50

/-- The whole-tree consumer uses the same address function as its replay. -/
def WellFormedTree (node : NodeAddress) (x : Public) (h : History) (r : SRun) : Prop :=
  (∀ t l, Round49.Saved r t l → ∃ (n : Nat) (b : TreeBuild n) (done : Nat),
    b.root = l.root ∧ valid node x h r l.instanceId t l.root 0 b ∧
    b.event < done ∧ r.eventAt done = some (.treeBuilt l.instanceId t n b.event l.root) ∧
    ∀ j q, (∃ v p c o, r.eventAt j = some (.commit t q v p c o) ∧
      q.instanceId = l.instanceId) ↔ (j,q) ∈ b.leaves) ∧
  (∀ j id t level index le re left right answer pole commit origin,
    r.eventAt j = some (.buildNode id t level index le re left right answer pole commit origin) →
    ∃ (n : Nat) (b : TreeBuild n) (done : Nat) (root : State),
      b.root = root ∧ valid node x h r id t root 0 b ∧ b.event < done ∧
      r.eventAt done = some (.treeBuilt id t n b.event root) ∧
      NodeReceipt.mk 0 j id t level index left right ∈ b.nodes 0 id t 0) ∧
  (∀ done id t n rootEvent root,
    r.eventAt done = some (.treeBuilt id t n rootEvent root) →
    ∃ b : TreeBuild n, b.event = rootEvent ∧ b.root = root ∧
      valid node x h r id t root 0 b ∧ rootEvent < done)

theorem wellFormedTree_old (x : Public) (h : History) (r : SRun) :
    WellFormedTree Fixed.nodeAddress x h r ↔ Round50.WellFormedTree x h r := by
  simp only [WellFormedTree, Round50.WellFormedTree, valid_old]

#print axioms wellFormedTree_old
end AspisRR.RoundSalt55
end
