import I3PublicDigestPrefixModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def digestCarryWord (index : U64) : Usize := by
  classical
  exact if h : ∃ c, aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry index=ok c
    then Classical.choose h else 0#usize

theorem digest_carry_word_eq (index : U64) (carry : Usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry index=ok carry) :
    digestCarryWord index=carry := by
  classical
  have h : ∃ c, aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry index=ok c := ⟨carry,success⟩
  simp only [digestCarryWord,dif_pos h]
  exact Result.ok_injective ((Classical.choose_spec h).symm.trans success)

def digestPublicRootPolynomial (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact) :=
  digestPublicBindingPolynomial high low z
    (digestWalkPolynomial sp.transition.live_snapshot high low z (digestPublicPrefixPolynomial sp high low z) 20)
    53#usize 11#usize sp.transition.candidate_afterstate.next_root

def publicDigestPolynomial (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact) := by
  classical
  let carry := digestCarryWord sp.transition.live_snapshot.next_pair_index
  exact if carry < 20#usize then
    digestPublicBindingPolynomial high low z (digestPublicRootPolynomial sp high low z)
      (Usize.wrapping_add 33#usize carry) 11#usize (sp.transition.candidate_afterstate.next_frontier[carry.val]!)
    else digestPublicRootPolynomial sp high low z

theorem publicDigestPolynomial_degree (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact)
    (hh : ∀ i, (high i).natDegree ≤ 1) (hl : ∀ i, (low i).natDegree ≤ 1)
    (hz : ∀ i, (z i).natDegree ≤ 1) (j : Nat) :
    (publicDigestPolynomial sp high low z j).natDegree ≤ 3 := by
  classical
  have hd := digestWalkPolynomial_degree sp.transition.live_snapshot high low z _ hh hl hz
    (digestPublicPrefixPolynomial_degree sp high low z hh hl hz) 20
  have hr : ∀ i, (digestPublicRootPolynomial sp high low z i).natDegree ≤ 3 :=
    digestPublicBindingPolynomial_degree high low z _ hh hl hz hd _ _ _
  unfold publicDigestPolynomial
  split_ifs
  · exact digestPublicBindingPolynomial_degree high low z _ hh hl hz hr _ _ _ j
  · exact hr j

#print axioms digest_carry_word_eq
#print axioms publicDigestPolynomial_degree
end I3
