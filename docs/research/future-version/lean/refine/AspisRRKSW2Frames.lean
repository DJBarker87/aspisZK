import AspisRRKSW2Statement

/-! Enrichment preserves every row-start sampler and its recorded answer. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSW2
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem enriched_frames_actual : EnrichedFramesActual := by
  intro D P H iv Q
  dsimp only
  intro _ _ _ _ row hrow
  obtain ⟨frame, hf, hr⟩ := AspisRR.RoundKS105.actual_frame_exists40
    separatedNode D (canon P) H row hrow
  refine ⟨frame, ?_, hf, ?_⟩
  · dsimp only [OraclePortStoredExperimentC4.enrich]
    rw [FinalDecoding.chain_enriched]
    exact hf
  · change frame ∈ (eval H (HitMass.original D (decision separatedNode) (canon P))).1.map Prod.fst at hr
    obtain ⟨⟨a,b⟩, hab, heq⟩ := List.mem_map.mp hr
    dsimp only at heq
    subst a
    have hc := FS.eval_consistent H _ (frame,b) hab
    dsimp only at hc
    subst b
    exact hab

theorem recovery_implies_enriched_frames_actual
    (_recovery : AspisRR.RoundKSW1.RecoveryAt31) : EnrichedFramesActual :=
  enriched_frames_actual

#print axioms enriched_frames_actual
#print axioms recovery_implies_enriched_frames_actual
end AspisRR.RoundKSW2
end
