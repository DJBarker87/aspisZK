import I3PublicDigestControl
import I3EmptyRootMap
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

abbrev DigestPublic := aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic
abbrev DigestSource := aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1

abbrev digestEmptyChoice (source : DigestSource) (n : Nat) : Prop :=
  U64.wrapping_shr source.next_pair_index (digestShiftWord n) &&& 1#u64 = 0#u64

def digestBlockWord (n : Nat) := Usize.wrapping_add 34#usize (digestLevelWord n)
def digestEmptyRow (n : Nat) := Usize.wrapping_mul (digestBlockWord n) 16#usize
def digestFrontierRow (n : Nat) := Usize.wrapping_add (digestEmptyRow n) 12#usize

def digestAppendPolynomial (source : DigestSource) (high low z old : Nat → Polynomial QM31Exact) (n : Nat) :=
  if digestEmptyChoice source n then
    digestPrefixPolynomial old z (rowSelectorPolynomial high low (digestEmptyRow n)) 8
      (publicEmptyTable[(digestLevelWord n).val]!) true 8
  else
    digestPrefixPolynomial old z (rowSelectorPolynomial high low (digestFrontierRow n)) 0
      (source.frontier[(digestLevelWord n).val]!) false 8

def digestWalkPolynomial (source : DigestSource) (high low z old : Nat → Polynomial QM31Exact) : Nat → Nat → Polynomial QM31Exact
  | 0 => old
  | n+1 => digestAppendPolynomial source high low z (digestWalkPolynomial source high low z old n) n

theorem digestAppendPolynomial_degree (source : DigestSource) (high low z old : Nat → Polynomial QM31Exact)
    (hh : ∀ i, (high i).natDegree ≤ 1) (hl : ∀ i, (low i).natDegree ≤ 1)
    (hz : ∀ i, (z i).natDegree ≤ 1) (ho : ∀ i, (old i).natDegree ≤ 3) (n j : Nat) :
    (digestAppendPolynomial source high low z old n j).natDegree ≤ 3 := by
  unfold digestAppendPolynomial
  split_ifs <;> exact digestPrefixPolynomial_degree _ _ _ _ _ _ ho hz
    (rowSelectorPolynomial_degree high low _ 1 1 hh hl) 8 j

theorem digestWalkPolynomial_degree (source : DigestSource) (high low z old : Nat → Polynomial QM31Exact)
    (hh : ∀ i, (high i).natDegree ≤ 1) (hl : ∀ i, (low i).natDegree ≤ 1)
    (hz : ∀ i, (z i).natDegree ≤ 1) (ho : ∀ i, (old i).natDegree ≤ 3) (n j : Nat) :
    (digestWalkPolynomial source high low z old n j).natDegree ≤ 3 := by
  induction n generalizing j with
  | zero => exact ho j
  | succ n ih =>
    exact digestAppendPolynomial_degree source high low z _ hh hl hz
      (fun i => ih i) n j

#print axioms digestAppendPolynomial_degree
#print axioms digestWalkPolynomial_degree
end I3
