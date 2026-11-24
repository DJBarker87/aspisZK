import AspisRRSalt102Full
import AspisRR160Duplicate
import AspisRRSalt96Presampling

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt102
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt16 AspisRR.RoundSalt17
open AspisRR.RoundSalt46 AspisRR.RoundSalt74

/-- Logical coordinate associated with the finite derivation inventory. -/
def derivCoord {n : Nat} (i : Fin (Fintype.card (DerivIndex n))) : CommitmentId × Tree × Nat :=
  let x := (Fintype.equivFin (DerivIndex n)).symm i
  (⟨8*x.1.val + x.2.1.val / 3, ⟨x.2.1.val % 3, Nat.mod_lt _ (by decide)⟩⟩,
    RoundSalt8.famT (x.2.1.val % 3), x.2.2.val)

/-- Every saved coordinate is matched to its read derivation address. -/
theorem fresh_inventory {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (distinct : Function.Injective seeds) (C : CampN n) (dec : LiteralByteProtocol.Decoder) :
    Round160.FreshSaltInventory (genI nodeC D (tapeOf seeds) C dec)
      (Fintype.card (DerivIndex n)) (derivAddress D seeds) derivCoord := by
  refine ⟨(inj_derivAll D seeds distinct).comp (Fintype.equivFin (DerivIndex n)).symm.injective, ?_⟩
  intro K t l saved
  obtain ⟨v,hv,hs⟩ := saved
  obtain ⟨m,j,p,hm,id,pos,tree,hr,salt,tab,read⟩ :=
    saved_full_coordinate D (tapeOf seeds) C dec K v hv t l hs
  obtain ⟨m',h,hm',hh,hv',visible⟩ :=
    RoundSalt100.visit_sampler_visible D (tapeOf seeds) C dec K v hv
  have hreplies : v.history.replies.length = m' := by rw [hv', stepHx_replies, hh]
  have same : m = m' := hr.trans hreplies
  have read' : (derivA D (tapeOf seeds) m (j,p), l.salt) ∈
      (eval K (sampleR D.P D.acc (tapeOf seeds) m' 0)).1 := by rw [← same]; exact read
  have logmem := visible _ read'
  let x : DerivIndex n := (⟨m,hm⟩,j,p)
  let i := Fintype.equivFin (DerivIndex n) x
  have addr : derivAddress D seeds i = derivA D (tapeOf seeds) m (j,p) := by
    simp only [derivAddress, i, Equiv.symm_apply_apply, x, derivAll]
  refine ⟨i, ?_, ?_, ?_⟩
  · simp only [Round67.coordinate, derivCoord, i, Equiv.symm_apply_apply, x]
    rw [id, tree, pos]
  · rw [addr]; exact salt
  · rw [addr, ← salt]; exact logmem

#print axioms fresh_inventory
end AspisRR.RoundSalt102
end
