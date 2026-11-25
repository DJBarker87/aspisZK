import AspisRRSalt151Parsed

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt151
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

open AspisRR.RoundSalt150

def parsedMass {Private : Type} {n : Nat} (D : OrderedData Private) (shown : ShowPlan)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) : ℚ :=
  mean (fun s : Fin (8*n) → NZ => lazyMean (observationProgram D s m k post)
    emptyTable (fun z => ind (parsedTarget shown m k f i z.2)))

/-- Original one-call parsed-preimage mass with every exclusion listed. This
bounds the parsed material event; its identification with the instrumented
corrected terminal arm and the stored-label arm remains separate. -/
theorem parsed_mass_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    parsedMass D shown m k f i post ≤
      66/(2:ℚ)^256 + (8*n:Nat)*(Z:ℚ)/((2:ℚ)^256-1) + 2*Z/(2:ℚ)^256 +
      seedTwo n + saltTwo n + entropyTerm n := by
  have dominated : parsedMass D shown m k f i post ≤
      originalCandidateMass D shown m k f i post parsedCandidates := by
    apply mean_mono
    intro s
    apply FS.lazyMean_mono
    intro z
    unfold ind
    by_cases hit : parsedTarget shown m k f i z.2
    · simp only [ite_eq_left hit,ite_eq_left (parsed_target_included shown m k f i z.2 hit)]
      exact le_refl _
    · simp only [ite_eq_right hit]
      split <;> norm_num
  exact dominated.trans (original_candidate_bound D shown factors m k f i post
    parsedCandidates base Z budget)

#print axioms parsed_mass_bound
end AspisRR.RoundSalt151
end
