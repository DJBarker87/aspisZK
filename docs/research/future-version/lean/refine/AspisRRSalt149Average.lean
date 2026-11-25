import AspisRRSalt149Law

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt149
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148
attribute [local instance] Classical.propDecidable

open AspisV8R19.OracleResampling

attribute [local irreducible] mean

/-- Seed collisions too are excluded by an indicator on the original product
carrier, rather than by a premise on every sampled seed vector. -/
theorem seed_averaged_no_read_law {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (score : State → View Bytes State Input → ℚ) :
    mean (fun s : Fin (8*n) → NZ => if Function.Injective s then
      mean (fun v : Values n => mean (fun r : State =>
        if saltPairGood v (coordinate m k f i) r then
          observationMass D shown s v m k f i r (v (coordinate m k f i)) post score
        else 0)) else 0) =
    mean (fun s : Fin (8*n) → NZ => if Function.Injective s then
      mean (fun v : Values n => mean (fun r : State =>
        if saltPairGood v (coordinate m k f i) r then
          observationMass D shown s v m k f i r r post score
        else 0)) else 0) := by
  apply mean_congr
  intro s
  by_cases distinct : Function.Injective s
  · rw [ite_eq_left distinct, ite_eq_left distinct]
    exact no_read_observable_law D shown factors s distinct m k f i post score
  · rw [ite_eq_right distinct, ite_eq_right distinct]

/-- Unnormalised domination by a fresh uniform salt test of the actual view.
No assertion of uniformity conditioned on a collision-free branch is used. -/
theorem no_read_observable_domination {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (score : State → View Bytes State Input → ℚ) (nonneg : ∀ a z, 0 ≤ score a z) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r (v (coordinate m k f i)) post score
      else 0)) ≤
    mean (fun v : Values n => lazyMean (observationProgram D s m k post) (reserved D s v)
      (fun z => mean (fun a : State => score a z.2.2.2))) := by
  rw [no_read_observable_law D shown factors s distinct m k f i post score]
  apply mean_mono
  intro v
  calc
    _ ≤ mean (fun r : State => lazyMean (observationProgram D s m k post) (reserved D s v)
        (fun z => score r z.2.2.2)) := by
      apply mean_mono
      intro r
      by_cases good : saltPairGood v (coordinate m k f i) r
      · rw [ite_eq_left good]
        unfold observationMass
        apply FS.lazyMean_mono
        intro z
        unfold dataScore
        split
        · exact le_refl _
        · exact nonneg r _
      · rw [ite_eq_right good]
        have h : lazyMean (observationProgram D s m k post) (reserved D s v) (fun _ => (0:ℚ)) ≤
            lazyMean (observationProgram D s m k post) (reserved D s v)
              (fun z => score r z.2.2.2) := by
          apply FS.lazyMean_mono
          intro z
          exact nonneg r _
        rwa [FS.lazyMean_const] at h
    _ = _ := (lazyMean_mean (observationProgram D s m k post) (reserved D s v)
      (fun r z => score r z.2.2.2)).symm

#print axioms seed_averaged_no_read_law
#print axioms no_read_observable_domination
end AspisRR.RoundSalt149
end
