import PublicTapeSelected
import RplJointCore
noncomputable section
namespace ManySpend.RplProduct
open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
set_option autoImplicit false

theorem tape_marginal {S : Type} (L : Law S) : ∀ (n : Nat) (k : Fin n) (test : S → ℚ),
    expectation (tapeLaw L n) (fun tape => test (tape k)) = expectation L test := by
  intro n
  induction n with
  | zero => intro k; exact Fin.elim0 k
  | succ n ih =>
    intro k test
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [tapeLaw, expectation_bind, expectation_push, Fin.cons_zero, expectation_const]
    · simp only [tapeLaw, expectation_bind, expectation_push, Fin.cons_succ, ih, expectation_const]

theorem tape_redraw {S : Type} (L : Law S) (n : Nat) (k : Fin n)
    (test : (Fin n → S) → ℚ) :
    expectation (tapeLaw L n) test = expectation (tapeLaw L n) (fun original =>
      expectation (tapeLaw L n) (fun fresh => test (replaceSeed original k (fresh k)))) := by
  have h (original : Fin n → S) := tape_marginal L n k (fun s => test (replaceSeed original k s))
  simp only [h]
  exact tapeLaw_selected L n k test
open Classical

def resampleTape {S : Type} {n : Nat} (k : Nat) (original fresh : Fin n → S) : Fin n → S :=
  if hk : k < n then replaceSeed original ⟨k,hk⟩ (fresh ⟨k,hk⟩) else original

theorem tape_redraw_nat {S : Type} (L : Law S) (n k : Nat) (test : (Fin n → S) → ℚ) :
    expectation (tapeLaw L n) test = expectation (tapeLaw L n) (fun original =>
      expectation (tapeLaw L n) (fun fresh => test (resampleTape k original fresh))) := by
  by_cases hk : k < n
  · simp only [resampleTape, dif_pos hk]
    exact tape_redraw L n ⟨k,hk⟩ test
  · simp only [resampleTape, dif_neg hk, expectation_const]

end ManySpend.RplProduct
end
#print axioms ManySpend.RplProduct.tape_marginal
#print axioms ManySpend.RplProduct.tape_redraw

#print axioms ManySpend.RplProduct.tape_redraw_nat
