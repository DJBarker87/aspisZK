import AspisRRSalt99Inventory
import AspisRRSalt15Call

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt100
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt6 AspisRR.RoundSalt8
open AspisRR.RoundSalt11 AspisRR.RoundSalt13 AspisRR.RoundSalt15

/-- An executed sampler stage places the derivation answer both in its log and its table. -/
theorem sampler_derivation_present (D : R3Data) (tape : RTape) (m : Nat)
    (K : Bytes → State) (h : History) (j : Fin 24) (i : Fin 262144)
    (executed : j.val / 3 ≤ stopIdx D.P D.acc m (tape m) K) :
    let a := derivA D tape m (j,i)
    (a, K a) ∈ (eval K (sampleR D.P D.acc tape m 0)).1 ∧
    (stepHx (eval K (sampleR D.P D.acc tape m 0)) h).table a = some (K a) := by
  dsimp only
  have member : (derivA D tape m (j,i), K (derivA D tape m (j,i))) ∈
      (eval K (sampleR D.P D.acc tape m 0)).1 := by
    rw [sampleR_eval]
    apply List.mem_append_left
    exact loopLog_cover D.P D.acc m (tape m) K 7 0 (j.val / 3)
      (Nat.zero_le _) executed _ (addrR_mem D.P m (tape m) (j.val / 3) (fin3 j.val) i)
  refine ⟨member, ?_⟩
  have keys : derivA D tape m (j,i) ∈
      ((eval K (sampleR D.P D.acc tape m 0)).1).map Prod.fst :=
    List.mem_map.mpr ⟨_, member, rfl⟩
  simp only [stepHx]
  rw [foldl_put_val K _ h.table (sampler_consistent D tape K m), if_pos keys]

#print axioms sampler_derivation_present
end AspisRR.RoundSalt100
end
