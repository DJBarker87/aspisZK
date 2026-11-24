import AspisRRSalt30Labels

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt30
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt25

attribute [local irreducible] Round176.HashTree.perfect TT3

theorem stageLeaf_label (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c root : State) (log : List (Bytes × State)) (u : Nat) :
    (stageLeaf D tape h m y c root log u).label =
      Round89.replayOracle log (addrC D tape h m y c u) := by
  simp only [stageLeaf]

/-- Every saved leaf's recovered label is the oracle answer at its address. -/
theorem saved_label_eq {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (RoundSalt28.genR3S' D tape C dec)).2.2.2 t l) :
    l.label = H l.address := by
  obtain ⟨m, h, s, u, hm, hh, hs, hu, hl, ht, ha⟩ :=
    RoundSalt29.saved_exactR3 D tape C dec H t l saved
  have mem := stage_address_covered D tape h H _ _ _ hs u hu
  have consistent := RoundSalt29.stage_log_consistent D tape h H _ _ _ hs
  have eq := Round89.replayOracle_eq H s.log consistent _ _ mem
  calc
    l.label = (stageLeaf D tape h m s.y s.challenge s.root s.log u).label := congrArg Leaf.label hl
    _ = Round89.replayOracle s.log (addrC D tape h m s.y s.challenge u) := stageLeaf_label D tape h m s.y s.challenge s.root s.log u
    _ = H l.address := by rw [ha, ← hh]; exact eq

#print axioms stageLeaf_label
#print axioms saved_label_eq
end AspisRR.RoundSalt30
end
