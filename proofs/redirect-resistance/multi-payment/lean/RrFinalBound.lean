import RplBoundTerms15
import RplBoundTerm6
import RplBoundUniform

/-! Numeric reduction for the relayer-pin FixD redirect-resistance bound:
- Proves `B4Prime b.calls (Nr b) 120 * 2^100 ≤ 1/10^5 * (w + s + c)` (matching
  `AspisRR.Seam3.Provider.rpl_hPriorLen`, whose bound is `Nr b = NrJournal b + b.submissions * 1111`),
  and combines with `term1_linear_bound`, `term2_linear_bound`, `term4_linear_bound`,
  `term5_linear_bound`, `term6_linear_bound_29` (all at relayer `providerReadCap = 28,423,216`)
  to obtain `≤ (b.work + b.submissions + b.calls) / 2^101`.
- Proves `Nr b + b.calls * 120 < 2^512` under the budget bounds for `card_lt_dom_of_fullCarrier`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace ManySpend.RrFinal

open ManySpend.RplBound

theorem term3_nr_linear_bound (b : HonestCall.Budget) (hc : b.calls ≤ 2^32) :
    ManySpend.Rpl.B4.B4Prime b.calls (Nr b) 120 * (2 : ℚ)^100 ≤
      (1 : ℚ) / 10^5 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by
  unfold Nr NrJournal S_reads I_reads
  rw [ManySpend.Rpl.B4.B4Prime_eq]
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ)^32 := by exact_mod_cast hc
  set w : ℚ := (b.work : ℚ)
  set s : ℚ := (b.submissions : ℚ)
  set c : ℚ := (b.calls : ℚ)
  have hcast : ((b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111 : Nat) : ℚ) =
      w + 1252 * c + 2222 * s := by
    dsimp [w, s, c]; push_cast; ring
  rw [hcast]
  have hsum : w + 1252 * c + 2222 * s + c * 120 ≤ 2222 * (w + s + c) := by linarith
  have hc_sum : c * (w + 1252 * c + 2222 * s + c * 120) ≤ (2 : ℚ)^32 * (2222 * (w + s + c)) :=
    mul_le_mul hcU hsum (by linarith) (by positivity)
  have hc2 : c * (c * 120) ≤ (2 : ℚ)^32 * (120 * c) :=
    mul_le_mul hcU (by linarith) (by positivity) (by positivity)
  linarith

/-- Explicit FixD bound with `B4 = B4Prime b.calls (Nr b) 120` (exact output of
`AspisRR.Seam3.Provider.rpl_hPriorLen`) is `≤ (b.work + b.submissions + b.calls) / 2^101`. -/
theorem fixD_explicit_nr_le_101bit (b : HonestCall.Budget) (initLen : Nat)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^29) (hinit : initLen ≤ 2^32) :
    term1Klevel b + term2Root b + ManySpend.Rpl.B4.B4Prime b.calls (Nr b) 120 +
      term4B3w b + term5Swap b + term6Eps0 b initLen ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 := by
  have hc32 : b.calls ≤ 2^32 := le_trans hc (by norm_num)
  have h1 := term1_linear_bound b hpos hw hs hc32
  have h2 := term2_linear_bound b hw hs hc32
  have h3 := term3_nr_linear_bound b hc32
  have h4 := term4_linear_bound b hc32
  have h5 := term5_linear_bound b hc32
  have h6 := term6_linear_bound_29 b initLen hc hinit
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcnt : ((b.work + b.submissions + b.calls : Nat) : ℚ) =
      (b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ) := by
    push_cast; ring
  rw [hcnt]
  have hsum : (term1Klevel b + term2Root b + ManySpend.Rpl.B4.B4Prime b.calls (Nr b) 120 +
      term4B3w b + term5Swap b + term6Eps0 b initLen) * (2 : ℚ)^100 ≤
      (1 : ℚ) / 2 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by
    linarith
  linarith

/-- Explicit FixD bound with `B4 = term3B4 b` reduces directly to `uniform_101bit_calls_le_29`. -/
theorem fixD_explicit_le_101bit (b : HonestCall.Budget) (initLen : Nat)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^29) (hinit : initLen ≤ 2^32) :
    B_explicit b initLen ≤ ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 :=
  uniform_101bit_calls_le_29 b initLen hpos hw hs hc hinit

/-- Algebraic reorganization of FixD's explicit terms (at `card State = 2^256`, `extra = []`,
`K = 1408`, `P = 10464`, `S = 1252 * b.calls`, `I = 1111 * b.submissions`, `N = b.calls`,
`B4 = B4Prime b.calls (Nr b) 120`) into `term1 + term2 + B4 + term4 + term5 + term6`. -/
theorem fixD_rhs_reorg (b : HonestCall.Budget) (initLen : Nat)
    (hCard : Fintype.card AspisV8R19.SourceDuplexStep.State = 2^256) :
    AspisRR.BlitzLevelBridge.Klevel b.work b.calls (b.work + 1252 * b.calls + 1111 * b.submissions) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * (((b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111 : Nat) : ℚ) *
          AspisRR.RealCaseR.kernelC 1408) +
        AspisR1.BinCombinedMerkleCollision.kappa (b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111) +
        (((b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111 : Nat) : ℚ) *
          ((0 + b.calls * 10464 : Nat) : ℚ) / (Fintype.card AspisV8R19.SourceDuplexStep.State : ℚ)) +
        (((b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111 : Nat) : ℚ) *
          16842752 / (Fintype.card AspisV8R19.SourceDuplexStep.State : ℚ))) +
      ManySpend.Rpl.B4.B4Prime b.calls (b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111) 120 +
      ManySpend.RplHiddenW.B3w b (1252 * b.calls) (1111 * b.submissions) +
      (ManySpend.RplBound.eps0Unrounded b.calls 1111 0 0 initLen 0 b +
        (b.calls : ℚ) *
          ((((b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111 + b.calls * 10464 : Nat) : ℚ) *
              ManySpend.SimFresh.epsPProved +
            (ManySpend.SimFresh.epsPProved + ManySpend.SimCons.epsCProved)))) =
    term1Klevel b + term2Root b + ManySpend.Rpl.B4.B4Prime b.calls (Nr b) 120 +
      term4B3w b + term5Swap b + term6Eps0 b initLen := by
  rw [hCard]
  unfold term1Klevel term2Root term4B3w term5Swap term6Eps0
  unfold Nr NrJournal S_reads I_reads M_targets epsRead delta0
  simp only [Nat.zero_add, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Budget ceiling gives `Nr b + b.calls * 120 < 2^512`, discharging `card_lt_dom_of_fullCarrier`. -/
theorem card_bound_of_budget (b : HonestCall.Budget)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^29) :
    Nr b + b.calls * 120 < 2^512 := by
  unfold Nr NrJournal S_reads I_reads
  omega

end ManySpend.RrFinal
end
