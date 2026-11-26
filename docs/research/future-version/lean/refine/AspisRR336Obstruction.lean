import AspisRR336Prestart

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round336
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round196.sampleN Round196.inputsN

/-- Actual sampler-origin receipts, before invoke. This has no adversary
queries, no seed prediction and no premise about the tape. -/
theorem sampler_derivation_origin (tape : Nat → State) (H : Bytes → State)
    (a : Nat) (h : History) (p : Fin 262144) :
    let T := lift (Tape := SRun) Origin.sampler (track (Round196.sampleN tape a 0) h)
    ∃ j : Nat, (run H T).1[j]? = some (Round196.deriveN tape a p.val,H (Round196.deriveN tape a p.val)) ∧
      (run H T).2.2.1[j]? = some Origin.sampler := by
  intro T
  have properties := Round226.run_lift_track (Tape := SRun) H Origin.sampler
    (Round196.sampleN tape a 0) h
  obtain ⟨j,found⟩ := List.getElem?_of_mem (RoundSalt7.addr_mem_N tape H a p.val p.isLt)
  have bound := (List.getElem?_eq_some_iff.mp found).1
  refine ⟨j,?_,?_⟩
  · rw [properties.1]
    exact found
  · rw [properties.2.2]
    simp only [List.getElem?_replicate,ite_eq_left bound]

/-- The derivation-read exception, if it includes the owning sampler before
invoke, has lazy mass one. This is not a mass of PrestartLeafRead. -/
theorem sampler_derivation_mass (tape : Nat → State) (a : Nat) :
    lazyMean (Round196.sampleN tape a 0) emptyTable
      (fun r => if ∃ answer, (Round196.deriveN tape a 0,answer) ∈ r.1 then (1:ℚ) else 0) = 1 := by
  calc
    _ = lazyMean (Round196.sampleN tape a 0) emptyTable (fun _ => (1:ℚ)) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      exact ite_eq_left ⟨H (Round196.deriveN tape a 0),
        RoundSalt7.addr_mem_N tape H a 0 (by omega)⟩
    _ = 1 := FS.lazyMean_const _ _ _

theorem sampler_derivation_mass_seed_averaged :
    mean (fun t : Fin 1 → State =>
      lazyMean (Round196.sampleN (Round196.extTape t) 0 0) emptyTable
        (fun r => if ∃ answer, (Round196.deriveN (Round196.extTape t) 0 0,answer) ∈ r.1
          then (1:ℚ) else 0)) = 1 := by
  simp_rw [sampler_derivation_mass]
  exact mean_const 1

/-- At the one-call size point, a certain exception exceeds the work line.
No claim about the leaf-read event's probability follows from this. -/
theorem certain_exception_exceeds_one_call : (2:ℚ) < 1 * (2:ℚ)^100 := by
  norm_num

#print axioms sampler_derivation_origin
#print axioms sampler_derivation_mass
#print axioms sampler_derivation_mass_seed_averaged
#print axioms certain_exception_exceeds_one_call
end AspisRR.Round336
end
