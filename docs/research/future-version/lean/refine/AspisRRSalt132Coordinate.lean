import AspisRRSalt102Inventory
import AspisRRSalt131Alias

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt132
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt6
open AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt13 AspisRR.RoundSalt15
open AspisRR.RoundSalt17 AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48
open AspisRR.RoundSalt49 AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70
open AspisRR.RoundSalt74

/-- A leaf in an actual executed stage uses its campaign derivation answer. -/
theorem stage_leaf_coordinate {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ RoundSalt82.visits D (tapeOf seeds) C dec K)
    (y : Yc) (mid root : State) (i : Fin 262144)
    (stage : completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
      (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root K) K 18 ∈
      RoundSalt82.visitStages D (tapeOf seeds) K v)
    (bound : y.s < 3 * nAttempts D (tapeOf seeds) v.history) (h24 : y.s < 24) :
    ∃ m : Fin n, m.val = v.history.replies.length ∧
      (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root K i.val).salt =
      K (derivAddress D seeds (Fintype.equivFin (DerivIndex n) (m, ⟨y.s,h24⟩, i))) := by
  obtain ⟨m,h,hm,hr,hh⟩ := RoundSalt100.visit_sampler_history D (tapeOf seeds) C dec K v hv
  have hrep : v.history.replies.length = m := by rw [hh, stepHx_replies, hr]
  have stop : nAttempts D (tapeOf seeds) v.history = stopIdx D.P D.acc m ((tapeOf seeds) m) K + 1 := by
    have ht : v.history.table = (eval K (sampleR D.P D.acc (tapeOf seeds) m 0)).1.foldl
        (fun tab av => put tab av.1 av.2) h.table := by rw [hh]; simp only [stepHx]
    have ha := accIdx_coherent D.P D.acc (tapeOf seeds) K m h v.history ht
    unfold nAttempts
    rw [hrep, ha]
  have executed : y.s / 3 ≤ stopIdx D.P D.acc m ((tapeOf seeds) m) K := by omega
  let j : Fin 24 := ⟨y.s,h24⟩
  have present := RoundSalt100.sampler_derivation_present D (tapeOf seeds) m K h j i executed
  have hf : fin3 (stageFamily y) = fin3 y.s := by
    apply Fin.ext
    simp only [fin3, stageFamily]
    have hmod := Nat.mod_lt y.s (by omega : 0 < 3)
    split <;> (try split) <;> omega
  have tab : v.history.table (derivA D (tapeOf seeds) m (j,i)) =
      some (K (derivA D (tapeOf seeds) m (j,i))) := by
    rw [hh]
    exact present.2
  refine ⟨⟨m,hm⟩, hrep.symm, ?_⟩
  rw [hrep]
  simp only [stageLeaf, salt3, dif_pos i.isLt, derivA, hf, j] at tab ⊢
  simpa only [derivAddress, Equiv.symm_apply_apply, derivAll, derivA, j, Option.getD_some] using congrArg (fun x => x.getD 0) tab

#print axioms stage_leaf_coordinate
end AspisRR.RoundSalt132
end
