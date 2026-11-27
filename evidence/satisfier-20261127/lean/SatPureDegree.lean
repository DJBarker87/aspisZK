import SatSuffixCore

noncomputable section
namespace PTOP.Satisfier
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-- Finite Boolean aggregation of line polynomials, performed symbolically.
No concrete suffix, field value, or recurrence cell is reduced. -/
theorem degree_from_lines {K : Type} [Field K] (n : Nat) (alpha : Fin n → K)
    (O : List K → K)
    (lines : ∀ pre suffix : List K, pre.length + 1 + suffix.length = n →
      ∃ p : Polynomial K, p.natDegree ≤ 27 ∧ ∀ x, p.eval x = O (pre ++ x :: suffix)) :
    Degree27 n alpha O := by
  classical
  apply I3.degree27_of_fin42 n alpha O
  intro r
  let pre := List.ofFn (fun i : Fin r.val => alpha ⟨i.val,Nat.lt_trans i.isLt r.isLt⟩)
  let rest := n-1-r.val
  have shape (a : Nat) : pre.length + 1 + (I3.bitList42 (F := K) rest a).length = n := by
    simp only [pre,rest,I3.bitList42,List.length_ofFn]
    omega
  let term : Nat → Polynomial K := fun a => (lines pre (I3.bitList42 rest a) (shape a)).choose
  have term_degree (a : Nat) : (term a).natDegree ≤ 27 :=
    (lines pre (I3.bitList42 rest a) (shape a)).choose_spec.1
  have term_eval (a : Nat) (x : K) :
      (term a).eval x = O (pre ++ x :: I3.bitList42 rest a) :=
    (lines pre (I3.bitList42 rest a) (shape a)).choose_spec.2 x
  refine ⟨∑ a ∈ Finset.range (2^rest), term a, ?_, ?_⟩
  · exact Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ _
      (fun a _ => term_degree a))
  · intro x
    simp only [Polynomial.eval_finsetSum, term_eval]
    exact I3.sum_bitList42 rest (fun suffix => O (pre ++ x :: suffix))

/-- Degree for all columns and all public challenge values, with no platform
premise. The terminal is the selected code-attached terminal. -/
theorem degree_platform_free {L : Type} [Field L] (base : Subfield QM31Exact)
    (sp : I3.DigestPublic)
    (pub : PTOP.SpecAttempt.Public QM31Exact L (SemanticChallenges22 QM31Exact) 10 64 22)
    (hw : I3.PublicWeightsOnPoints42 pub.w) (hs : I3.PublicShiftCoordinates42 pub.shift) :
    PTOP.SpecAttemptPivot.terminalDegree
      (I3.terminal40 (I3.terminalTransport42 base (I3.canonicalEmbedding42 base)) sp) pub := by
  intro columns
  apply degree_from_lines
  intro pre suffix hlen
  exact oracle_line_polynomial base sp pub hw hs columns pre suffix hlen

#print axioms degree_from_lines
#print axioms degree_platform_free
end PTOP.Satisfier
end
