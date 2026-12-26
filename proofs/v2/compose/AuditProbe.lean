import compose.Security
import f10.Withdrawal

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
namespace V2.Compose
open Aeneas Aeneas.Std AspisV2Pool
open V2.Funds2.RuntimeRows24 V2.Funds3.WholeDispatch24 V2.Funds5 V2.Funds5P V2.Funds10

theorem stack_required {p sys v cb cl s t es} (run : HistoryW24 p sys v cb cl s t es)
    (ne : es ≠ []) :
    ∃ sh, processor.runtime_stack_height_v1 = .ok sh ∧
      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok sh := by
  induction run with
  | nil => exact False.elim (ne rfl)
  | root step _ _ =>
    obtain ⟨a,ix,call,_⟩ := step
    exact (process_instruction_complete_dispatch _ _ _ call).1
  | fees _ _ _ ih | rollback _ _ _ ih => exact ih ne

theorem old_inventory_excludes_drop {p sys v cb rb cl s t es seen created}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : HistoryW24 p sys v cb cl s t es)
    (cr : PairLeafCR seen) (nz : PairLeafZeroPreimage seen)
    (x : Extraction es seen created) : cash v s ≤ cash v t := by
  obtain ⟨_,_,bal⟩ := note_conservation_w24 sdk run cr nz x
  omega

open V2.Redirect2 V2Model
abbrev workBudget : ℕ := 2^112

theorem one_submission :
    0 < starkTerm Qpriv 1 + shaTerm Qpriv ∧
    starkTerm Qpriv 1 + shaTerm Qpriv < 1 / 2^37 ∧
    starkTerm Qpriv 1 + shaTerm Qpriv + 3 * level (workBudget + Extract10.overhead 1 1) <
      1 / 2^14 := by
  have sub : (2 : ℝ) ^ (-(267 : ℝ)/2) < 1 / 2^133 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : -(267 : ℝ)/2 < -133)
    norm_num [Real.rpow_neg] at h ⊢
    exact h
  have smaller : (2 : ℝ) ^ (-(668 : ℝ)/5) < 3 / (4 * 2^133) := by
    have h : (2 : ℝ) ^ (-(668 : ℝ)/5) < 2 ^ (-(267 : ℝ)/2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have sq : ((2 : ℝ) ^ (-(267 : ℝ)/2)) ^ 2 = 1 / 2^267 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(267 : ℝ)/2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_neg]
    apply h.trans
    by_contra! bad
    have := pow_le_pow_left₀ (by positivity) bad 2
    rw [sq] at this
    rw [show 267 = 133 + 134 by decide, pow_add] at this
    norm_num at this
  have sha : shaTerm Qpriv < 1 / 2^62 := by
    unfold shaTerm Qpriv
    rw [Nat.choose_two_right]
    norm_num
  have bound : starkTerm Qpriv 1 + shaTerm Qpriv < 1 / 2^37 := by
    unfold starkTerm
    simp only [Qpriv, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at *
    linarith only [smaller,sub,sha]
  refine ⟨by unfold starkTerm shaTerm; positivity,bound,?_⟩
  refine lt_trans (add_lt_add_left bound _) ?_
  norm_num [level,workBudget,Extract10.overhead]

#print axioms stack_required
#print axioms old_inventory_excludes_drop
#print axioms one_submission
end V2.Compose
