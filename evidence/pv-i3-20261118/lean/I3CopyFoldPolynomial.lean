import I3CopyStatePolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
abbrev CopyVariant := aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1

def copyLinkWeight (link : CopyLink) (append : U64) (variant : CopyVariant) : QM31Exact :=
  baseToQ (absM31 (successfulValue (aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight link append variant)))

/-- Keep the concrete 136-link fold opaque; unfold only a symbolic successor. -/
@[irreducible] def copyFoldPolynomial (high low pattern : Nat → Polynomial QM31Exact)
    (append : U64) (variant : CopyVariant) (k : Nat) : CopyPolyState :=
  Nat.recOn k zeroCopyPolyState (fun i state => copyStepPolynomial high low pattern copyLinks[i]!
    (copyLinkWeight copyLinks[i]! append variant) state)

theorem copyFoldPolynomial_zero (high low pattern : Nat → Polynomial QM31Exact) (append : U64) (variant : CopyVariant) :
    copyFoldPolynomial high low pattern append variant 0=zeroCopyPolyState := by rw [copyFoldPolynomial]; rfl

theorem copyFoldPolynomial_succ (high low pattern : Nat → Polynomial QM31Exact) (append : U64) (variant : CopyVariant) (k : Nat) :
    copyFoldPolynomial high low pattern append variant (k+1)=copyStepPolynomial high low pattern copyLinks[k]!
      (copyLinkWeight copyLinks[k]! append variant) (copyFoldPolynomial high low pattern append variant k) := by
  rw [copyFoldPolynomial,copyFoldPolynomial]

theorem copyFoldPolynomial_degree (high low pattern : Nat → Polynomial QM31Exact) (append : U64) (variant : CopyVariant) (k : Nat)
    (hrows : ∀ row, (rowSelectorPolynomial high low row).natDegree≤1) (hp : ∀ i, (pattern i).natDegree≤1) :
    CopyPolyDegree (copyFoldPolynomial high low pattern append variant k) := by
  induction k with
  | zero => rw [copyFoldPolynomial_zero]; simp [CopyPolyDegree,zeroCopyPolyState]
  | succ k ih => rw [copyFoldPolynomial_succ]; exact copyStepPolynomial_degree high low pattern _ _ _ ih hrows hp

#print axioms copyFoldPolynomial_zero
#print axioms copyFoldPolynomial_succ
#print axioms copyFoldPolynomial_degree
end I3
