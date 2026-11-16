import AspisFinalPairStep

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisCircleTensorBinding

/-- Symbolic iterate composition; no concrete recurrence is normalized. -/
theorem final_doubled_shift {K : Type} [CommRing K] (x : K) (m n : Nat) :
    doubledFactor (doubledFactor x m) n = doubledFactor x (m+n) := by
  induction n with
  | zero => simp only [doubledFactor,Nat.add_zero]
  | succ n ih => simp only [doubledFactor,ih,Nat.add_succ]; rfl

theorem final_doubled_next {K : Type} [CommRing K] (x : K) (n : Nat) :
    2*(doubledFactor x n)^2-1 = doubledFactor x (n+1) := rfl

theorem final_challenge_values (r : FinalChallenges) :
    r.val.map absQM31 = [absQM31 (finalChallengeAt r 0),absQM31 (finalChallengeAt r 1),
      absQM31 (finalChallengeAt r 2),absQM31 (finalChallengeAt r 3),
      absQM31 (finalChallengeAt r 4),absQM31 (finalChallengeAt r 5)] := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hb : i < 6 := by simpa using hi
    interval_cases i <;> simp [finalChallengeAt,List.getD]

noncomputable def finalQueryProduct (r : FinalChallenges) (node : M31Exact) : QM31Exact :=
  (List.zipWith (fun r t => 1+r*(t-1)) (r.val.map absQM31)
    ((finalQueryFactors node).map (algebraMap M31Exact QM31Exact))).prod

/-- Three paired factors are exactly the six-factor extension product. -/
theorem final_pair_product (r : FinalChallenges) (node : M31Exact) :
    finalPairFactor (absQM31 (finalChallengeAt r 0)) (absQM31 (finalChallengeAt r 1)) node *
      finalPairFactor (absQM31 (finalChallengeAt r 2)) (absQM31 (finalChallengeAt r 3)) (doubledFactor node 2) *
      finalPairFactor (absQM31 (finalChallengeAt r 4)) (absQM31 (finalChallengeAt r 5)) (doubledFactor node 4) =
        finalQueryProduct r node := by
  unfold finalQueryProduct
  rw [final_challenge_values]
  have e1 : 2*node^2-1 = doubledFactor node 1 := rfl
  have e0 : doubledFactor node 0 = node := rfl
  simp only [finalPairFactor,finalQueryFactors,List.map_cons,List.map_nil,List.zipWith_cons_cons,
    List.zipWith_nil_left,List.prod_cons,List.prod_nil,mul_one,e1,e0,final_doubled_next,map_sub,map_one]
  ring

#print axioms final_doubled_shift
#print axioms final_doubled_next
#print axioms final_challenge_values
#print axioms final_pair_product
end AspisRefine
