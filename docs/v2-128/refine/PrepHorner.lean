import PrepMultiply
import WideScan
import Order
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section

open AspisV2.aspis_r1_cost_probe.f5w24_verify

def wideCoeff (a : Coeffs27) (j : ℕ) := a.val[j]?.getD Quintic.ZERO

def hornerTail (a : Coeffs27) (t acc : F) (n : ℕ) :=
  acc * t^n + ∑ k ∈ Finset.range n, absF (wideCoeff a (k+1)) * t^k

theorem horner_step (a : Coeffs27) (t acc : F) (n : ℕ) :
    hornerTail a t (acc*t + absF (wideCoeff a (n+1))) n = hornerTail a t acc (n+1) := by
  rw [hornerTail,hornerTail,Finset.sum_range_succ,pow_succ]
  ring

theorem read_coeff (a : Coeffs27) (j : Usize) (h : j.val < 27) :
    Array.index_usize a j = Result.ok (wideCoeff a j.val) := by
  have lt : j.val < a.val.length := by rw [a.property]; exact h
  simp [Array.index_usize,wideCoeff,List.getElem?_eq_getElem lt]

theorem horner_wide (a : Coeffs27) (b : Multiplier) (acc : Quintic) (j : Usize)
    (ok : ∀ k, 0 < k → k < 27 → CanonF (wideCoeff a k))
    (h : built b) (ha : CanonF acc) (hj : 0 < j.val) (bound : j.val ≤ 27) :
    ∃ z, wide_round_f5_loop2 a b acc j = Result.ok z ∧ CanonF z ∧
      absF z = hornerTail a (absF b.value) (absF acc) (j.val-1) := by
  generalize eq : j.val-1 = n
  induction n generalizing j acc with
  | zero =>
    have stop : ¬ j > 1#usize := show ¬1 < j.val by omega
    refine ⟨acc,?_,ha,by simp [hornerTail]⟩
    unfold wide_round_f5_loop2
    rw [loop]
    simp only [wide_round_f5_loop2.body,stop,↓reduceIte,bind_ok]
  | succ n ih =>
    have live : j > 1#usize := show 1 < j.val by omega
    have next := pred_val j hj
    have index := read_coeff a (predIx j) (by omega)
    obtain ⟨v,ev,cv,rv⟩ := prepared_mul_add b acc _ h ha (ok (predIx j).val (by omega) (by omega))
    obtain ⟨z,run,cz,rz⟩ := ih v (predIx j) cv (by omega) (by omega) (by omega)
    refine ⟨z,?_,cz,?_⟩
    · unfold wide_round_f5_loop2 at run ⊢
      unfold predIx at index ev run
      rw [loop]
      simp only [wide_round_f5_loop2.body,live,↓reduceIte,bind_lift,index,ev,bind_ok]
      simp only [wide_round_f5_loop2.body,bind_lift] at run
      exact run
    · rw [rz,rv,next,eq,horner_step]

#print axioms horner_step
#print axioms read_coeff
#print axioms horner_wide
end
end V2.Refine
