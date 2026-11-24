import AspisRRSalt29Inventory

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt29
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6
open AspisRR.RoundSalt11 AspisRR.RoundSalt25

/-- Every saved leaf in the campaign belongs to an evaluated stage of a call. -/
theorem saved_exactR3 {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (RoundSalt28.genR3S' D tape C dec)).2.2.2 t l) :
    ∃ (m : Nat) (h : History) (s : RoundSalt26.Stage) (u : Nat),
      m < n ∧ h.replies.length = m ∧
      s ∈ RoundSalt27.stages (RoundSalt28.step D tape h) H
        (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ ∧ u < 262144 ∧
      l = stageLeaf D tape h m s.y s.challenge s.root s.log u ∧
      t = AspisRR.RoundSalt8.famT (s.y.s % 3) ∧
      l.address = addrC D tape h m s.y s.challenge u := by
  let cc : CodeFam := fun tp => RoundSalt28.callCode D tp
  have origin := campaign_save_origin cc D.P D.acc tape C dec H t l saved
  obtain ⟨m, h, hlt, hrep, sv⟩ := origin
  obtain ⟨v, p, q, o, hm⟩ := sv
  dsimp only [stepCG, cc, RoundSalt28.callCode] at hm
  obtain ⟨s, hs, u, hu, hl, ht, ha⟩ :=
    RoundSalt28.chain_saved_exact D tape Round155.fixedPublic h H _ _ t l v p q o hm
  refine ⟨m, h, s, u, hlt, hrep, hs, hu, ?_, ht, ?_⟩
  · simpa only [hrep] using hl
  · simpa only [hrep] using ha

#print axioms saved_exactR3
end AspisRR.RoundSalt29
end
