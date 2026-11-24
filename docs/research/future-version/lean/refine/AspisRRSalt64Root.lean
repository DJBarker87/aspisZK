import AspisRRSalt63Replay

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt64
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt62 AspisRR.RoundSalt63
open AspisRR.Round89 (cellCount)

/-- Attach the result of a completed tree to its leaf events. -/
def attachRoot (root : State) (e : SEvent) : SEvent :=
  match e with
  | .commit t l v p c o => .commit t {l with root := root} v p c o
  | other => other

theorem attachRoot_commit (root : State) (e : SEvent) (t : Tree) (l : Leaf)
    (v : State) (p c : Bool) (o : State × List Bytes)
    (h : attachRoot root e = .commit t l v p c o) : l.root = root := by
  cases e <;> simp_all [attachRoot]
  rcases h with ⟨_, hl, _⟩
  cases hl
  rfl

/-- Buffer the online events, attach the returned root, then add the marker. -/
def rootedStage (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (n : Nat) : Program Bytes State (List SEvent × State) :=
  bind (online node family id leaf n 0 0) fun out =>
    .done (out.1.map (attachRoot out.2) ++
      [.treeBuilt id family n (cellCount n - 1) out.2], out.2)

theorem rootedStage_observation (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n : Nat) :
    let actual := eval K (rootedStage node family id leaf n)
    let plain := eval K (program node (fun j => (leaf j).address) n 0)
    actual.1 = plain.1 ∧ actual.2.2 = plain.2 := by
  have h := online_observation node family id leaf K n 0 0
  dsimp only at h ⊢
  simp only [rootedStage, eval_bind, eval, List.append_nil]
  exact h

#print axioms attachRoot_commit
#print axioms rootedStage_observation
end AspisRR.RoundSalt64
end
