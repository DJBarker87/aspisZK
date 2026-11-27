import AspisFinalEqualityStep
import AspisFinalEqualityAlgebra

set_option maxHeartbeats 600000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.verifier.candidate.one_tx
open AspisFuture.StageD

/-- Inner-stage invariant: exactly the first j low/high pairs are updated. -/
def finalEqPartial (A : Nat → QM31Exact) (r : QM31Exact) (n j k : Nat) : QM31Exact :=
  if k < j then A k - A k*r
  else if n ≤ k ∧ k < n+j then A (k-n)*r else A k

/-- Actual complete inner table loop, proved by a symbolic invariant. -/
theorem final_equality_inner (r : FinalChallenges) (a : FinalEqTable)
    (n b : Usize) (it : core.ops.range.Range Usize)
    (hn : 0 < n.val ∧ n.val ≤ 32) (hb : b.val < 6)
    (he : it.end = n) (hj : it.start.val ≤ n.val)
    (ca : ∀ k : Fin 64, CanonQM31 (finalEqAt a k.val))
    (cr : CanonQM31 (finalChallengeAt r b.val))
    (A : Nat → QM31Exact)
    (ea : ∀ k : Fin 64, absQM31 (finalEqAt a k.val) =
      finalEqPartial A (absQM31 (finalChallengeAt r b.val)) n.val it.start.val k.val) :
    ∃ a', equality_tables_loop0_loop0 it r a n b = Result.ok a' ∧
      (∀ k : Fin 64, CanonQM31 (finalEqAt a' k.val)) ∧
      ∀ k : Fin 64, absQM31 (finalEqAt a' k.val) =
        finalEqPartial A (absQM31 (finalChallengeAt r b.val)) n.val n.val k.val := by
  have aux (rem : Nat) : ∀ (it : core.ops.range.Range Usize) (a : FinalEqTable),
      it.end = n → it.start.val+rem = n.val →
      (∀ k : Fin 64, CanonQM31 (finalEqAt a k.val)) →
      (∀ k : Fin 64, absQM31 (finalEqAt a k.val) =
        finalEqPartial A (absQM31 (finalChallengeAt r b.val)) n.val it.start.val k.val) →
      ∃ a', equality_tables_loop0_loop0 it r a n b = Result.ok a' ∧
        (∀ k : Fin 64, CanonQM31 (finalEqAt a' k.val)) ∧
        ∀ k : Fin 64, absQM31 (finalEqAt a' k.val) =
          finalEqPartial A (absQM31 (finalChallengeAt r b.val)) n.val n.val k.val := by
    induction rem with
    | zero =>
      intro it a he heq ca ea
      have hj : it.start.val = n.val := by omega
      have hnxt := Final.range_next_none it (by rw [he]; omega)
      refine ⟨a,?_,ca,?_⟩
      · unfold equality_tables_loop0_loop0
        rw [loop]
        simp [equality_tables_loop0_loop0.body,hnxt]
      · simpa only [hj] using ea
    | succ rem ih =>
      intro it a he heq ca ea
      have hj : it.start.val < n.val := by omega
      obtain ⟨it',a',hh,hs,he',ca',ea'⟩ := final_equality_step r a n b it hn hb he hj ca cr
      have ev : absQM31 (finalEqAt a it.start.val) = A it.start.val := by
        simpa [finalEqPartial,show ¬it.start.val < it.start.val by omega, show ¬n.val ≤ it.start.val by omega,
          show ¬(n.val ≤ it.start.val ∧ it.start.val < n.val+it.start.val) by omega]
          using ea ⟨it.start.val,by omega⟩
      have ei : ∀ k : Fin 64, absQM31 (finalEqAt a' k.val) =
          finalEqPartial A (absQM31 (finalChallengeAt r b.val)) n.val it'.start.val k.val := by
        intro k
        rw [ea',ev,hs]
        by_cases h0 : k.val = it.start.val
        · simp [h0,finalEqPartial]
        · by_cases h1 : k.val = it.start.val+n.val
          · simp [h0,h1,show n.val ≠ 0 by omega,finalEqPartial,show ¬it.start.val+n.val < it.start.val+1 by omega,
              show n.val ≤ it.start.val+n.val by omega,
              show it.start.val+n.val < n.val+(it.start.val+1) by omega,
              show it.start.val+n.val-n.val = it.start.val by omega]
          · rw [if_neg h0,if_neg h1,ea]
            have hlow : (k.val < it.start.val) ↔ (k.val < it.start.val+1) := by omega
            have hhigh : (n.val ≤ k.val ∧ k.val < n.val+it.start.val) ↔
                (n.val ≤ k.val ∧ k.val < n.val+(it.start.val+1)) := by omega
            simp only [finalEqPartial,hlow,hhigh]
      obtain ⟨out,ho,co,eo⟩ := ih it' a' he' (by omega) ca' ei
      refine ⟨out,?_,co,eo⟩
      unfold equality_tables_loop0_loop0 at ho ⊢
      rw [loop]
      simpa only [hh,bind_ok] using ho
  exact aux (n.val-it.start.val) it a he (by omega) ca ea

#print axioms final_equality_inner
end AspisRefine
