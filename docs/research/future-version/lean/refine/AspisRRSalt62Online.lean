import AspisRRSalt61Visit

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt62
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.Round89 (cellCount)

/-- An online tree records the answers delivered by the oracle, with indexed child events. -/
def online (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) : Nat → Nat → Nat → Program Bytes State (List SEvent × State)
  | 0, i, _ => .ask (leaf i).address fun v =>
      .done ([.commit family {leaf i with label := v} v false false (v, [])], v)
  | n+1, i, off => bind (online node family id leaf n (2*i) off) fun l =>
      bind (online node family id leaf n (2*i+1) (off+cellCount n)) fun r =>
        .ask (node l.2 r.2) fun v => .done
          (l.1 ++ r.1 ++ [.buildNode id family n i (off+cellCount n-1)
            (off+cellCount n+cellCount n-1) l.2 r.2 v false false (v, [])], v)

/-- The online output agrees with the earlier indexed event grammar whenever its
leaf templates already carry the oracle's answers. -/
theorem online_eval (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (x : Public)
    (labels : ∀ i, (leaf i).label = K (leaf i).address) (n i off : Nat) :
    eval K (online node family id leaf n i off) =
      ((eval K (program node (fun j => (leaf j).address) n i)).1,
       (events node family id leaf K n i off, value node leaf K n i)) := by
  induction n generalizing i off with
  | zero =>
    simp only [online, program, eval, events, value]
    rw [← labels i]
  | succ n ih =>
    have hv : ∀ j, (eval K (program node (fun t => (leaf t).address) n j)).2 =
        value node leaf K n j := fun j => congrArg Prod.snd (replay node family id leaf K n j 0 x)
    simp only [online, program, eval_bind, ih, eval, events, value, hv, List.append_assoc]

#print axioms online_eval
end AspisRR.RoundSalt62
end
