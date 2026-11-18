import AspisRR141Programmed

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round141
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Round139 AspisGeneric
attribute [local instance] Classical.propDecidable
variable {I A O : Type}

/-- A structural worst-case ask budget, including shared asks. -/
def Bounded : Nat → Program I A O → Prop
  | _, .done _ => True
  | 0, .ask _ _ => False
  | n+1, .ask _ k => ∀ a, Bounded n (k a)

/-- Total extension of a finite sampled tape. Values beyond its length are
irrelevant to a bounded program. No infinite uniform measure is postulated. -/
def extend (default : A) : {n : Nat} → (Fin n → A) → Nat → A
  | 0, _, _ => default
  | _+1, v, 0 => v 0
  | _+1, v, j+1 => extend default (fun i => v i.succ) j

private theorem fresh_shift (shared : I → Prop) (H : I → A) (u : Nat → A)
    (p : Program I A O) (j : Nat) :
    fresh shared H u p (j+1) = fresh shared H (fun n => u (n+1)) p j := by
  induction p generalizing j with
  | done _ => rfl
  | ask i k ih => simp only [fresh,ih]

/-- Finite tape law, including shared reads, adaptive branches and early
termination. Each coordinate and the external coins are sampled just once.
Shared reads consume a dummy coordinate; summing it contributes mass one. -/
theorem finite_tape_law [Fintype A] [Nonempty A]
    (shared : I → Prop) (H : I → A) (default : A) (n : Nat)
    (p : Program I A O) (bounded : Bounded n p) (test : View I A O → ℚ) :
    mean (fun v : Fin n → A => test (fresh shared H (extend default v) p 0)) =
      freshMean shared H p test := by
  induction n generalizing p test with
  | zero =>
    cases p with
    | done o => simp [fresh,freshMean,mean_const]
    | ask i k => exact False.elim bounded
  | succ n ih =>
    cases p with
    | done o => simp [fresh,freshMean,mean_const]
    | ask i k =>
      rw [mean_vector_succ]
      have ext : ∀ (a : A) (v : Fin n → A),
          (fun j => extend default (Fin.cons a v) (j+1)) = extend default v := by
        intro a v
        funext j
        simp only [extend,Fin.cons_succ]
      simp only [fresh,extend,Fin.cons_zero,fresh_shift,ext]
      by_cases hs : shared i
      · simp only [hs,ite_true,freshMean]
        rw [ih (k (H i)) (bounded (H i)) (fun r => test ((i,H i)::r.1,r.2))]
        exact mean_const _
      · simp only [hs,ite_false,freshMean]
        apply mean_congr
        intro a
        exact ih (k a) (bounded a) (fun r => test ((i,a)::r.1,r.2))

#print axioms finite_tape_law
end AspisRR.Round141
