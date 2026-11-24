import AspisRRSalt86Commit

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt86
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt85

theorem stageLists_length (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height k : Nat) (y : Yc) : (stageLists D tape h K height k y).length = k := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => simp only [stageLists, List.length_cons, ih]

theorem stage_member_index (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height k : Nat) (y : Yc) (stage : List SEvent)
    (mem : stage ∈ stageLists D tape h K height k y) :
    ∃ i, i < k ∧ stage = stageEntry D tape h K height (stageState D tape h K height i y) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have bound : i < k := by
    by_contra notBound
    have none : (stageLists D tape h K height k y)[i]? = none :=
      List.getElem?_eq_none (by rw [stageLists_length]; omega)
    rw [none] at hi
    contradiction
  have eq := stageLists_lookup D tape h K height i k y bound
  rw [hi] at eq
  exact ⟨i, bound, Option.some.inj eq⟩

/-- A commit and a marker sharing an identifier belong to the same stage entry. -/
theorem same_id_stage (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height k : Nat) (y : Yc) (a b : List SEvent)
    (ha : a ∈ stageLists D tape h K height k y)
    (hb : b ∈ stageLists D tape h K height k y)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (family : Tree) (n rootEvent : Nat) (root : State)
    (hc : SEvent.commit t l v p c o ∈ a)
    (hm : SEvent.treeBuilt l.instanceId family n rootEvent root ∈ b) : a = b := by
  obtain ⟨i, _, rfl⟩ := stage_member_index D tape h K height k y a ha
  obtain ⟨j, _, rfl⟩ := stage_member_index D tape h K height k y b hb
  have eq := commit_marker_stage_unique D tape h K height i j y t l v p c o family n rootEvent root hc hm
  rw [eq]

#print axioms stageLists_length
#print axioms stage_member_index
#print axioms same_id_stage
end AspisRR.RoundSalt86
end
