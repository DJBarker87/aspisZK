import AspisRRSalt101Visible
import AspisRRSalt96Presampling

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
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt16 AspisRR.RoundSalt17
open AspisRR.RoundSalt46 AspisRR.RoundSalt74

/-- Every campaign save uses a derivation coordinate in the finite pre-sampling inventory. -/
theorem campaign_saved_inventory {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run K (genI nodeC D (tapeOf seeds) C dec)).2.2.2 t l) :
    ∃ i : Fin (Fintype.card (DerivIndex n)),
      l.label = K l.address ∧ l.salt = K (derivAddress D seeds i) ∧
      (derivAddress D seeds i, l.salt) ∈ (run K (genI nodeC D (tapeOf seeds) C dec)).1 := by
  obtain ⟨v,hv,hs⟩ := saved
  obtain ⟨m,j,p,hm,hr,salt,table,log⟩ :=
    saved_salt_visible D (tapeOf seeds) C dec K v hv t l hs
  let x : DerivIndex n := (⟨m,hm⟩,j,p)
  let i := Fintype.equivFin (DerivIndex n) x
  have address : derivAddress D seeds i = derivA D (tapeOf seeds) m (j,p) := by
    simp only [derivAddress, i, Equiv.symm_apply_apply, x, derivAll]
  refine ⟨i, RoundSalt97.saved_label_eq D (tapeOf seeds) C dec K v hv t l hs, ?_, ?_⟩
  · rw [address]; exact salt
  · rw [address]; exact log

#print axioms campaign_saved_inventory
end AspisRR.RoundSalt101
end
