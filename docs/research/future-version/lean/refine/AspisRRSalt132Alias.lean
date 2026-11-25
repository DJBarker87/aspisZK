import AspisRRSalt132Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt132
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8
open AspisRR.RoundSalt11 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46 AspisRR.RoundSalt74

/-- An alias between distinct saved coordinates is charged by a seed or oracle-output collision. -/
theorem saved_alias_collision {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (halias : Round67.DuplicateHonestLeaf (run K (genI nodeC D (tapeOf seeds) C dec))) :
    ¬ Function.Injective seeds ∨ RoundSalt131.SaltOutputCollision D seeds K := by
  by_cases distinct : Function.Injective seeds
  · right
    have inventory := RoundSalt102.fresh_inventory D seeds distinct C dec
    obtain ⟨t,u,l,l',hl,hl',hne,heq⟩ := halias
    obtain ⟨i,ci,si,li⟩ := inventory.2 K t l hl
    obtain ⟨j,cj,sj,lj⟩ := inventory.2 K u l' hl'
    have hij : i ≠ j := by
      intro h
      apply hne
      rw [ci, cj, h]
    refine ⟨i,j,fun h => hij (inventory.1 h), ?_⟩
    exact si.symm.trans ((Round124.address_salt l l' heq).trans sj)
  · exact Or.inl distinct

#print axioms saved_alias_collision
end AspisRR.RoundSalt132
end
