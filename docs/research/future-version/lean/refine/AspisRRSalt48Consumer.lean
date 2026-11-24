import AspisRRSalt47Build

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt48
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46 AspisRR.Round50

/-- Replay structured node queries at the supplied address; all other events
retain their existing execution, including saves and opening installation. -/
def step (node : NodeAddress) (x : Public) (s : Acc) (e : SEvent) : Acc :=
  match e with
  | .buildNode _ _ _ _ _ _ l r v _ _ _ => readOne s (node l r, v)
  | _ => e.erase.foldl (PVSim.Round23.step x) s

theorem step_old (x : Public) (s : Acc) (e : SEvent) :
    step Fixed.nodeAddress x s e = e.erase.foldl (PVSim.Round23.step x) s := by
  cases e <;> rfl

theorem fold_old (x : Public) (es : List SEvent) (s : Acc) :
    es.foldl (step Fixed.nodeAddress x) s =
      (es.flatMap SEvent.erase).foldl (PVSim.Round23.step x) s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp only [List.foldl_cons, step_old, List.flatMap_cons, List.foldl_append, ih]

def receivedAt (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (j : Nat) (address : Bytes) (fallback : State) : State :=
  (((r.events.take j).foldl (step node x) ⟨h.table,[],[],[],false⟩).table address).getD fallback

theorem receivedAt_old (x : Public) (h : History) (r : SRun) (j : Nat)
    (address : Bytes) (fallback : State) :
    receivedAt Fixed.nodeAddress x h r j address fallback =
      Round50.receivedAt x h r j address fallback := by
  simp only [receivedAt, Round50.receivedAt, fold_old]

def valid (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) :
    {n : Nat} → Nat → TreeBuild n → Prop
  | _, i, .leaf j l =>
      l.instanceId = id ∧ l.root = root ∧ l.position = i ∧
      ∃ v p c o, r.eventAt j = some (.commit t l v p c o) ∧
        receivedAt node x h r j l.address v = l.label
  | n+1, i, .node j a b value =>
      a.event < j ∧ b.event < j ∧
      (∃ v p c o, r.eventAt j = some (.buildNode id t n i a.event b.event
        a.root b.root v p c o) ∧
        receivedAt node x h r j (node a.root b.root) v = value) ∧
      valid node x h r id t root (2*i) a ∧ valid node x h r id t root (2*i+1) b

theorem valid_old (x : Public) (h : History) (r : SRun) (id : CommitmentId)
    (t : Tree) (root : State) {n : Nat} (b : TreeBuild n) (i : Nat) :
    valid Fixed.nodeAddress x h r id t root i b ↔ b.valid x h r id t root i := by
  induction b generalizing i with
  | leaf j l => simp only [valid, TreeBuild.valid, receivedAt_old]
  | node j a b v ia ib => simp only [valid, TreeBuild.valid, receivedAt_old, ia, ib]

#print axioms step_old
#print axioms fold_old
#print axioms receivedAt_old
#print axioms valid_old
end AspisRR.RoundSalt48
end
