import AspisRRSalt11Code
import AspisRR89JointConstruction

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt25
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
attribute [local instance] Classical.propDecidable

/-- Payload selected by the actual stage, including its captured challenge. -/
def stagePayload (D : R3Data) (m : Nat) (y : Yc) (c : State) : Nat → Bytes :=
  if y.s % 3 = 0 then D.payW m (y.s / 3) 0 []
  else if y.s % 3 = 1 then D.payW m (y.s / 3) 1 [y.r0]
  else D.payW m (y.s / 3) 2 [y.r0, y.r1, c]

/-- A recorded leaf of a captured tree stage. The call and attempt jointly identify its instance. -/
def stageLeaf (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c root : State) (log : List (Bytes × State)) (u : Nat) : Leaf :=
  let f := y.s % 3
  { instanceId := ⟨8 * m + y.s / 3, ⟨f, Nat.mod_lt _ (by decide)⟩⟩
    root := root
    position := u
    tag := Round84.treeTag (famT f)
    payload := stagePayload D m y c u
    salt := salt3 D tape h m (y.s / 3) f u
    label := Round89.replayOracle log (addrC D tape h m y c u) }

/-- The leaf's salt and input are exactly those used by the corresponding stage. -/
theorem stageLeaf_address (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c root : State) (log : List (Bytes × State)) (u : Nat) :
    (stageLeaf D tape h m y c root log u).address = addrC D tape h m y c u := by
  have bound : y.s % 3 < 3 := Nat.mod_lt _ (by decide)
  have cases : y.s % 3 = 0 ∨ y.s % 3 = 1 ∨ y.s % 3 = 2 := by omega
  rcases cases with h0 | h1 | h2 <;>
    simp [stageLeaf, stagePayload, addrC, famAddr, Leaf.address, *]

/-- One save for each leaf position of the captured tree. -/
def stageSaves (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c root : State) (log : List (Bytes × State)) : List SEvent :=
  (List.range 262144).map fun u =>
    let l := stageLeaf D tape h m y c root log u
    SEvent.commit (famT (y.s % 3)) l l.label false false (l.label, [])

/-- Every stage save has an exact position and its tree's actual input. -/
theorem stageSaves_exact (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c root : State) (log : List (Bytes × State)) (t : Tree) (l : Leaf)
    (v : State) (p q : Bool) (o : State × List Bytes)
    (mem : SEvent.commit t l v p q o ∈ stageSaves D tape h m y c root log) :
    ∃ u < 262144, l = stageLeaf D tape h m y c root log u ∧
      t = famT (y.s % 3) ∧ l.address = addrC D tape h m y c u := by
  obtain ⟨u, hu, eq⟩ := List.mem_map.mp mem
  have hl : u < 262144 := List.mem_range.mp hu
  cases eq
  exact ⟨u, hl, rfl, rfl, stageLeaf_address D tape h m y c root log u⟩

#print axioms stageLeaf_address
#print axioms stageSaves_exact
end AspisRR.RoundSalt25
end
