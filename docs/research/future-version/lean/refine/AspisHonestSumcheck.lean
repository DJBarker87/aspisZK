import R0P.Sumcheck

/-! Symbolic forward sumcheck construction, by dimension induction. The only
generic precondition is the existing individual-degree predicate; no verifier
check is assumed. Polynomial choice is mathematical, not an executable prover. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSumcheck
open R0P.Sumcheck Polynomial
variable {K : Type} [Field K]

/-- Choose the polynomial determined by the current prefix, before its next
challenge. No field table or hypercube is enumerated. -/
def roundPoly (d n : Nat) (G : (Fin (n+1) → K) → K)
    (hd : IndDeg d (n+1) G) : K[X] := Classical.choose hd.1

theorem roundPoly_degree (d n : Nat) (G : (Fin (n+1) → K) → K)
    (hd : IndDeg d (n+1) G) : (roundPoly d n G hd).natDegree ≤ d :=
  (Classical.choose_spec hd.1).1

theorem roundPoly_eval (d n : Nat) (G : (Fin (n+1) → K) → K)
    (hd : IndDeg d (n+1) G) (x : K) :
    (roundPoly d n G hd).eval x = bsum n (fun v => G (Fin.cons x v)) :=
  (Classical.choose_spec hd.1).2 x

def polys (d : Nat) : (n : Nat) → (G : (Fin n → K) → K) →
    IndDeg d n G → (Fin n → K) → Fin n → K[X]
  | 0, _, _, _ => fun i => i.elim0
  | n+1, G, hd, alpha => Fin.cons (roundPoly d n G hd)
      (polys d n (fun v => G (Fin.cons (alpha 0) v)) (hd.2 (alpha 0)) (Fin.tail alpha))

/-- Every boundary, transition and terminal sumcheck equation follows from
construction and the correct Boolean sum, for arbitrary challenges. -/
theorem honest_accept (d n : Nat) (G : (Fin n → K) → K)
    (hd : IndDeg d n G) (alpha : Fin n → K) :
    accept d n G (bsum n G) (polys d n G hd alpha) alpha := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (roundPoly d n G hd).natDegree ≤ d ∧
      (roundPoly d n G hd).eval 0 + (roundPoly d n G hd).eval 1 = bsum (n+1) G ∧ _
    refine ⟨roundPoly_degree d n G hd, ?_, ?_⟩
    · rw [roundPoly_eval, roundPoly_eval]; rfl
    · simp only [polys, Fin.cons_zero, Fin.tail_cons]
      rw [roundPoly_eval]
      exact ih _ (hd.2 (alpha 0)) (Fin.tail alpha)

/-- The polynomial sent at row i uses only challenges strictly before i. -/
theorem polys_causal (d n : Nat) (G : (Fin n → K) → K)
    (hd : IndDeg d n G) (alpha beta : Fin n → K) (i : Fin n)
    (hprefix : ∀ j : Fin n, j.val < i.val → alpha j = beta j) :
    polys d n G hd alpha i = polys d n G hd beta i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    revert hprefix
    refine Fin.cases (fun _ => rfl) (fun k hprefix => ?_) i
    have hhead : alpha 0 = beta 0 := hprefix 0 (Nat.zero_lt_succ k.val)
    have htail : ∀ j : Fin n, j.val < k.val → Fin.tail alpha j = Fin.tail beta j := by
      intro j hj
      exact hprefix j.succ (by simpa using Nat.succ_lt_succ hj)
    simp only [polys, Fin.cons_succ]
    simp only [hhead]
    exact ih _ (hd.2 (beta 0)) (Fin.tail alpha) (Fin.tail beta) k htail

#print axioms roundPoly_degree
#print axioms roundPoly_eval
#print axioms honest_accept
#print axioms polys_causal
end AspisRefine.HonestSumcheck
