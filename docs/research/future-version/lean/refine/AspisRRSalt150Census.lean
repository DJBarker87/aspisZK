import AspisRRSalt150Actual

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt145 AspisRR.RoundSalt146

def guessRate (n : Nat) : ℚ := (8*n:Nat) / ((2:ℚ)^256-1) + 2/(2:ℚ)^256

abbrev Target (n : Nat) := Fin n × (Fin 8 × (Fin 3 × Fin 262144))

/-- An explicit coordinate sum of the one-call submasses. B may be a smaller
eligible-coordinate census. This does not identify it with a campaign mass;
that history/law pairing is the separate A2/A3 obligation. -/
theorem coordinate_sum_bound {Private : Type} {n B : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) (targets : Fin B → Target n)
    (post : Reply → Program Bytes State Input) (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    (∑ j : Fin B, queriedMass D shown (targets j).1 (targets j).2.1
      (targets j).2.2.1 (targets j).2.2.2 post) ≤ (B:ℚ) * Z * guessRate n := by
  have bound := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    salt_guess_mass D shown factors (targets j).1 (targets j).2.1
      (targets j).2.2.1 (targets j).2.2.2 post base Z budget)
  apply bound.trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold guessRate
  exact le_of_eq (by ring)

#print axioms coordinate_sum_bound
end AspisRR.RoundSalt150
end
