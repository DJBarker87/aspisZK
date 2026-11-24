import AspisRRSalt68Visit
import AspisRRSalt62Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt69
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt62 AspisRR.RoundSalt64
open AspisRR.Round89 (cellCount)

def corrected (leaf : Nat → Leaf) (K : Bytes → State) (root : State) (i : Nat) : Leaf :=
  {leaf i with label := K (leaf i).address, root := root}

theorem value_corrected (node : NodeAddress) (leaf : Nat → Leaf) (K : Bytes → State)
    (root : State) (n i : Nat) :
    value node (corrected leaf K root) K n i = value node leaf K n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [value, ih]

theorem events_attach (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    (events node family id (corrected leaf K 0) K n i off).map (attachRoot root) =
      events node family id (corrected leaf K root) K n i off := by
  induction n generalizing i off with
  | zero => simp [events, attachRoot, corrected, value, Leaf.address]
  | succ n ih =>
    simp only [events, List.map_append, List.map_cons, List.map_nil, ih, attachRoot,
      value_corrected]

#print axioms value_corrected
#print axioms events_attach
end AspisRR.RoundSalt69
end
