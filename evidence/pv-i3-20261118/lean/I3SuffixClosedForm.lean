import I3SuffixBaseModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem suffix_update_closed (platform : I1.PlatformWord64) (old : Nat → Polynomial QM31Exact)
    (round remaining : U32) (assignment : Usize) (hr : round.val+remaining.val < 10)
    (n : Nat) (hn : n ≤ remaining.val) (i : Nat) :
    suffixUpdatePolynomial old round remaining assignment n i=
      if round.val+1 ≤ i ∧ i < round.val+1+n then
        C (absQM31 (suffixBitNative remaining (digestShiftWord (i-round.val-1)) assignment)) else old i := by
  induction n with
  | zero => simp only [suffixUpdatePolynomial]; rw [if_neg (by omega)]
  | succ n ih =>
    have hw := digest_shift_word n (by omega)
    have hx := suffix_index_word platform round (digestShiftWord n) (by omega) (by omega)
    rw [suffixUpdatePolynomial,updatePolynomial,hx,hw]
    by_cases he : i=round.val+1+n
    · rw [if_pos he,if_pos (by omega)]
      have hi : i-round.val-1=n := by omega
      rw [hi]
    · rw [if_neg he,ih (by omega)]
      by_cases ha : round.val+1 ≤ i ∧ i < round.val+1+n
      · rw [if_pos ha,if_pos (by omega)]
      · rw [if_neg ha,if_neg (by omega)]

theorem suffix_update_eval_prefix (platform : I1.PlatformWord64) (old target : Nat → Polynomial QM31Exact)
    (round remaining : U32) (assignment : Usize) (hr : round.val+remaining.val=9)
    (x : QM31Exact) (ep : ∀ i, i ≤ round.val → (old i).eval x=(target i).eval x) (i : Nat) (hi : i < 10) :
    (suffixUpdatePolynomial old round remaining assignment remaining.val i).eval x=
      (suffixUpdatePolynomial target round remaining assignment remaining.val i).eval x := by
  rw [suffix_update_closed platform old round remaining assignment (by omega) _ le_rfl,
    suffix_update_closed platform target round remaining assignment (by omega) _ le_rfl]
  split_ifs with ha
  · rfl
  · exact ep i (by omega)

#print axioms suffix_update_closed
#print axioms suffix_update_eval_prefix
end I3
