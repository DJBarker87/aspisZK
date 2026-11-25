import AspisRRSalt150Cut

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148 AspisRR.RoundSalt149
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

def saltTest (a : State) (z : View Bytes State Input) : ℚ :=
  if bytes a = Round123.seedSuffix z.2.stored then 1 else 0

/-- One old-salt test chosen from the actual observable view, with the full
round-149 mask. In particular the stored field may be the next unasked input
returned by beforeRead. No independence premise on that view is assumed. -/
theorem masked_old_salt_test {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r (v (coordinate m k f i)) post saltTest
      else 0)) ≤ 1/(2:ℚ)^256 := by
  have transport := no_read_observable_domination D shown factors s distinct m k f i post
    saltTest (fun _ _ => by unfold saltTest; split <;> norm_num)
  apply transport.trans
  have localBound (v : Values n) :
      lazyMean (observationProgram D s m k post) (reserved D s v)
        (fun z => mean (fun a : State => saltTest a z.2.2.2)) ≤ 1/(2:ℚ)^256 := by
    calc
      _ ≤ lazyMean (observationProgram D s m k post) (reserved D s v)
          (fun _ => 1/(2:ℚ)^256) := by
        apply FS.lazyMean_mono
        intro z
        exact Round123.uniform_seed_guess _
      _ = _ := FS.lazyMean_const _ _ _
  exact (mean_mono localBound).trans (le_of_eq (mean_const _))

#print axioms masked_old_salt_test
end AspisRR.RoundSalt150
end
