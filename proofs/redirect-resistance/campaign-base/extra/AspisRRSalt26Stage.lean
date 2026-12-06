import AspisRRSalt26Inventory

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt26
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt25

structure Stage where
  y : Yc
  challenge : State
  root : State
  log : List (Bytes × State)

def saves (D : R3Data) (tape : RTape) (h : History) (m : Nat) (s : Stage) : List SEvent :=
  stageSaves D tape h m s.y s.challenge s.root s.log

/-- Every commit in an arbitrary sequence of executed-stage save lists has
its exact stage, position, family and leaf address. -/
theorem stage_list_exact (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (stages : List Stage) (t : Tree) (l : Leaf) (v : State) (p q : Bool)
    (o : State × List Bytes)
    (mem : SEvent.commit t l v p q o ∈ stages.flatMap (saves D tape h m)) :
    ∃ s ∈ stages, ∃ u < 262144,
      l = stageLeaf D tape h m s.y s.challenge s.root s.log u ∧
      t = famT (s.y.s % 3) ∧ l.address = addrC D tape h m s.y s.challenge u := by
  obtain ⟨s, hs, _, he⟩ := stage_inventory stages (saves D tape h m)
    (fun s e (_ : Unit) => e ∈ saves D tape h m s)
    (fun _ _ he => ⟨(), he⟩) _ mem
  obtain ⟨u, hu, hl, ht, ha⟩ := stageSaves_exact D tape h m s.y s.challenge s.root s.log t l v p q o he
  exact ⟨s, hs, u, hu, hl, ht, ha⟩

#print axioms stage_list_exact
end AspisRR.RoundSalt26
end
