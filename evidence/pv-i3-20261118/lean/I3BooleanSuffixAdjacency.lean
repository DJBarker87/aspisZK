import I3BooleanSuffixQuery
import I3BinarySuffixBits
import I3FixedProveRound
import I3LastTerminalCheck
import I3MapOwnerBatch
import I3SemanticPackedTotalDegree
import I3SuffixBooleanCoordinates
import I3SuffixQueryReadback
import I3RoundAssignmentCount
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase

/-- The two halves of the earlier suffix enumeration are the next round's
zero and one queries, with the same fixed earlier challenge. -/
theorem boolean_suffix_adjacency (base : Nat → QM31Exact) (r a : Nat)
    (hr : r < 9) (ha : a < 2^(8-r)) (upper : Bool) (x : QM31Exact) (i : Nat) (hi : i < 10) :
    booleanSuffixQuery base r (if upper then 2^(8-r)+a else a) x i=
      booleanSuffixQuery (fun j => if j=r then x else base j) (r+1) a
        (if upper then 1 else 0) i := by
  have lead : ((if upper then 2^(8-r)+a else a)/2^(8-r))%2=
      if upper then 1 else 0 := by
    cases upper with
    | false => exact (binary_suffix_leading_bit a (8-r) ha).1
    | true => exact (binary_suffix_leading_bit a (8-r) ha).2
  have lower (k : Nat) (hk : k < 8-r) :
      ((if upper then 2^(8-r)+a else a)/2^k)%2=(a/2^k)%2 := by
    cases upper with
    | false => rfl
    | true => exact binary_suffix_lower_bit a (8-r) k hk
  have bitLead : (if ((if upper then 2^(8-r)+a else a)/2^(8-r))%2=0
      then (0 : QM31Exact) else 1)=(if upper then 1 else 0) := by
    rw [lead]
    cases upper <;> rfl
  by_cases h0 : i=r
  · subst i
    simp [booleanSuffixQuery,show ¬r=r+1 by omega,show ¬r+1<r by omega]
  by_cases h1 : i=r+1
  · subst i
    have en : 9-(r+1)=8-r := by omega
    simpa [booleanSuffixQuery,h0,en,show r+1<10 by omega] using bitLead
  by_cases ht : r+1 < i
  · have ht0 : r < i ∧ i < 10 := ⟨by omega,hi⟩
    have ht1 : r+1 < i ∧ i < 10 := ⟨ht,hi⟩
    simp only [booleanSuffixQuery,if_neg h0,if_neg h1,if_pos ht0,if_pos ht1]
    rw [lower (9-i) (by omega)]
  · have ht0 : ¬(r < i ∧ i < 10) := by omega
    have ht1 : ¬(r+1 < i ∧ i < 10) := by omega
    simp only [booleanSuffixQuery,if_neg h0,if_neg h1,if_neg ht0,if_neg ht1]

-- Fifth-pass focused dependency audit. These are component attachments;
-- no full boundary/terminal induction or I3 item closure is asserted here.
#print axioms pointwiseNativeMapModel_satisfies
#print axioms pointwiseNativeMapModel_success
#print axioms map_pointwise_owner_batch
#print axioms public_digest_polynomial
#print axioms publicDigestPolynomial_degree
#print axioms semantic_packed_polynomial
#print axioms completeSemanticPolynomial_degree
#print axioms host_oracle_polynomial
#print axioms complete_oracle_degree
#print axioms fixed_sample_sum_polynomial
#print axioms fixed_round_degree
#print axioms fixed_round_values_polynomial
#print axioms fixed_round_interpolation
#print axioms fixed_round_boundary
#print axioms fixed_prove_round_polynomial
#print axioms last_round_terminal_check
#print axioms set_suffix_boolean_coordinates
#print axioms set_suffix_query
#print axioms round_assignment_count
#print axioms binary_suffix_sum_split
#print axioms binary_suffix_eval_split
#print axioms suffix_base_boolean
#print axioms binary_suffix_leading_bit
#print axioms binary_suffix_lower_bit
#print axioms suffix_line_boolean_query
#print axioms boolean_suffix_adjacency
end I3
