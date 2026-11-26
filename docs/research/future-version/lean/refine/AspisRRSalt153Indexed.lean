import AspisRRSalt153Executed
import AspisRRSalt47Build
import AspisRR325Semantics

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt153
open AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt149 AspisRR.RoundSalt152
attribute [local irreducible] forcedBuild endObservation enrichedCall

/-- Indexed leaf data of a retained completed family. The instance coordinate
keeps the call, attempt and family, and the label is the oracle answer. -/
def indexedLeaf (m k : Nat) (f : Fin 3) (H : Bytes → State) (b : Built) (i : Nat) : Leaf :=
  let t := familyAt b f
  { instanceId := ⟨8*m+k,f⟩, root := t.tree.2, position := i,
    tag := Round84.treeTag (famT f.val), payload := t.payload i,
    salt := t.salts[i]?.getD 0,
    label := H (famAddr f.val t.payload (fun j => t.salts[j]?.getD 0) i) }

def indexedStage (m k : Nat) (f : Fin 3) (H : Bytes → State) (b : Built) :
    Round50.TreeBuild 18 :=
  RoundSalt47.build nodeC (indexedLeaf m k f H b) H 18 0 0

/-- Metadata and label equation do not evaluate the height-18 tree. -/
theorem indexed_leaf_fields (m k : Nat) (f : Fin 3) (H : Bytes → State)
    (b : Built) (i : Nat) :
    (indexedLeaf m k f H b i).instanceId = ⟨8*m+k,f⟩ ∧
    (indexedLeaf m k f H b i).position = i ∧
    (indexedLeaf m k f H b i).label = H (indexedLeaf m k f H b i).address := by
  exact ⟨rfl,rfl,rfl⟩

/-- Transfer the exact indexed leaf witness and its existing same-instance
KnownLabel exclusion. This does not install a new invocation history. -/
theorem executed_indexed_exclusion {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (f : Fin 3) (H : Bytes → State)
    (t : AttemptTrace) (b : Built) (calls : List (Invocation SRun))
    (event : Nat) (l : Leaf)
    (entered : (k.val,t) ∈ (eval H (enrichedCall D m.val (tapeOf s m.val))).2.attempts)
    (completed : t.built = some b)
    (witness : (event,l) ∈ (indexedStage m.val k.val f H b).leaves ∧
      ¬ Round325.Semantics.KnownLabel nodeC calls l.instanceId l.label) :
    (event,l) ∈ (indexedStage m.val k.val f H
      (eval H (forcedBuild D m.val (tapeOf s m.val) k.val)).2).leaves ∧
      ¬ Round325.Semantics.KnownLabel nodeC calls l.instanceId l.label := by
  have eq := executed_completed_diagnostic D m.val (tapeOf s m.val) k.val H t b entered completed
  exact ⟨eq ▸ witness.1,witness.2⟩

#print axioms indexed_leaf_fields
#print axioms executed_indexed_exclusion
end AspisRR.RoundSalt153
end
