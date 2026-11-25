import AspisRRSalt151Census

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

/-- Conservative coordinate sum on the original one-call observation law.
Every coordinate gets its own two-world exclusion charge. Sharing an exclusion
or a seed-query arm across coordinates is not assumed. -/
theorem original_coordinate_sum {Private : Type} {n B W : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) (targets : Fin B → Target n)
    (post : Reply → Program Bytes State Input)
    (candidates : View Bytes State Input → Fin W → Bytes) (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    (∑ j : Fin B, originalCandidateMass D shown (targets j).1 (targets j).2.1
      (targets j).2.2.1 (targets j).2.2.2 post candidates) ≤
      (B:ℚ)*W/(2:ℚ)^256 + (B:ℚ)*Z*guessRate n +
      (B:ℚ)*seedTwo n + (B:ℚ)*saltTwo n + (B:ℚ)*entropyTerm n := by
  have b := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    original_candidate_bound D shown factors (targets j).1 (targets j).2.1
      (targets j).2.2.1 (targets j).2.2.2 post candidates base Z budget)
  apply b.trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by unfold guessRate; ring)

#print axioms original_coordinate_sum
end AspisRR.RoundSalt151
end
