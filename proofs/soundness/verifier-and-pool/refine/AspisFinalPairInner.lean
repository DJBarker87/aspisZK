import AspisFinalPairAlgebra

set_option maxHeartbeats 600000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisCircleTensorBinding
open aspis_r1_cost_probe.verifier.candidate.one_tx

theorem final_two_doubles {K : Type} [CommRing K] (x : K) :
    2*(2*x^2-1)^2-1 = doubledFactor x 2 := rfl

/-- Complete actual three-pair loop. Six recurrence factors stay symbolic;
there is no claim that the unused terminal node advanced a sixth time. -/
theorem final_pair_inner_refines (r : FinalChallenges) (pairs : PairTable)
    (node : aspis_core.field.M31) (cn : CanonM31 node)
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val))
    (capture : ∀ q : Fin 3, finalPairRow r q.val (pairs.val[q.val]'(by simp))) :
    ∃ product, query_weight_mle_pairs_loop0_loop0 ⟨0#usize,3#usize⟩ pairs node
        aspis_core.field.QM31.ONE = Result.ok product ∧
      CanonQM31 product ∧ absQM31 product = finalQueryProduct r (absM31 node) := by
  obtain ⟨i1,n1,p1,h0,hi1,he1,cn1,cp1,en1,ep1⟩ := final_pair_step r pairs
    ⟨0#usize,3#usize⟩ node aspis_core.field.QM31.ONE rfl (by simp) cr capture cn qm31_one_canon
  have vi1 : i1.start.val = 1 := by simpa using hi1
  have en1' : absM31 n1 = doubledFactor (absM31 node) 2 := by
    simpa only [UScalar.ofNatCore_val_eq,Nat.zero_lt_succ,ite_true,final_two_doubles] using en1
  have ep1' : absQM31 p1 = finalPairFactor (absQM31 (finalChallengeAt r 0))
      (absQM31 (finalChallengeAt r 1)) (absM31 node) := by simpa using ep1
  obtain ⟨i2,n2,p2,h1,hi2,he2,cn2,cp2,en2,ep2⟩ := final_pair_step r pairs
    i1 n1 p1 he1 (by omega) cr capture cn1 cp1
  have vi2 : i2.start.val = 2 := by omega
  have en2' : absM31 n2 = doubledFactor (absM31 node) 4 := by
    have hn : absM31 n2 = doubledFactor (absM31 n1) 2 := by
      simpa [vi1,final_two_doubles] using en2
    rw [hn,en1',final_doubled_shift]
  have ep2' : absQM31 p2 = absQM31 p1 * finalPairFactor (absQM31 (finalChallengeAt r 2))
      (absQM31 (finalChallengeAt r 3)) (absM31 n1) := by simpa [vi1] using ep2
  obtain ⟨i3,n3,p3,h2,hi3,he3,cn3,cp3,en3,ep3⟩ := final_pair_step r pairs
    i2 n2 p2 he2 (by omega) cr capture cn2 cp2
  have vi3 : i3.start.val = 3 := by omega
  have ep3' : absQM31 p3 = absQM31 p2 * finalPairFactor (absQM31 (finalChallengeAt r 4))
      (absQM31 (finalChallengeAt r 5)) (absM31 n2) := by simpa [vi2] using ep3
  have hnext := Final.range_next_none i3 (by simp [he3,vi3])
  have done3 : query_weight_mle_pairs_loop0_loop0 i3 pairs n3 p3 = Result.ok p3 := by
    unfold query_weight_mle_pairs_loop0_loop0
    rw [loop]
    simp [query_weight_mle_pairs_loop0_loop0.body,hnext]
  have done2 : query_weight_mle_pairs_loop0_loop0 i2 pairs n2 p2 = Result.ok p3 := by
    unfold query_weight_mle_pairs_loop0_loop0 at done3 ⊢
    rw [loop]
    simpa only [h2,bind_ok] using done3
  have done1 : query_weight_mle_pairs_loop0_loop0 i1 pairs n1 p1 = Result.ok p3 := by
    unfold query_weight_mle_pairs_loop0_loop0 at done2 ⊢
    rw [loop]
    simpa only [h1,bind_ok] using done2
  refine ⟨p3,?_,cp3,?_⟩
  · unfold query_weight_mle_pairs_loop0_loop0 at done1 ⊢
    rw [loop]
    simpa only [h0,bind_ok] using done1
  · rw [ep3',ep2',ep1',en1',en2']
    exact final_pair_product r (absM31 node)

#print axioms final_two_doubles
#print axioms final_pair_inner_refines
end AspisRefine
