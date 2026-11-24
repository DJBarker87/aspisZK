import AspisRRSalt101Inventory

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt101
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt15 AspisRR.RoundSalt16 AspisRR.RoundSalt17
open AspisRR.RoundSalt46 AspisRR.RoundSalt74

/-- On a pre-sampled completion, every saved salt is the indexed installed value. -/
theorem presampled_saved_inventory {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (distinct : Function.Injective seeds) (C : CampN n) (dec : LiteralByteProtocol.Decoder)
    (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State)
    (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave
      (run (complete (Round102.install (derivAddress D seeds) values emptyTable) H)
        (genI nodeC D (tapeOf seeds) C dec)).2.2.2 t l) :
    ∃ i, l.salt = values i ∧
      (derivAddress D seeds i, l.salt) ∈
        (run (complete (Round102.install (derivAddress D seeds) values emptyTable) H)
          (genI nodeC D (tapeOf seeds) C dec)).1 := by
  let K := complete (Round102.install (derivAddress D seeds) values emptyTable) H
  obtain ⟨i,label,salt,log⟩ := campaign_saved_inventory D seeds C dec K t l saved
  have at_i : K (derivAddress D seeds i) = values i :=
    complete_cached _ H _ _ (Round102.install_at (derivAddress D seeds)
      ((inj_derivAll D seeds distinct).comp (Fintype.equivFin (DerivIndex n)).symm.injective)
      values emptyTable i)
  exact ⟨i,salt.trans at_i,log⟩

#print axioms presampled_saved_inventory
end AspisRR.RoundSalt101
end
