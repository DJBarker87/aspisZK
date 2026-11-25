import I3SuffixClosedForm
import I3SuffixBitField
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem suffix_base_closed (platform : I1.PlatformWord64) (base : Nat → QM31Exact)
    (round remaining : U32) (assignment : Usize) (hr : round.val+remaining.val < 10)
    (n : Nat) (hn : n ≤ remaining.val) (i : Nat) :
    suffixBase base round remaining assignment n i=
      if round.val+1 ≤ i ∧ i < round.val+1+n then
        absQM31 (suffixBitNative remaining (digestShiftWord (i-round.val-1)) assignment) else base i := by
  induction n with
  | zero => simp only [suffixBase]; rw [if_neg (by omega)]
  | succ n ih =>
    have hw := digest_shift_word n (by omega)
    have hx := suffix_index_word platform round (digestShiftWord n) (by omega) (by omega)
    rw [suffixBase,hx,hw]
    dsimp only
    by_cases he : i=round.val+1+n
    · rw [if_pos he,if_pos (by omega)]
      have hi : i-round.val-1=n := by omega
      rw [hi]
    · rw [if_neg he,ih (by omega)]
      by_cases ha : round.val+1 ≤ i ∧ i < round.val+1+n
      · rw [if_pos ha,if_pos (by omega)]
      · rw [if_neg ha,if_neg (by omega)]

theorem suffix_base_boolean (platform : I1.PlatformWord64) (base : Nat → QM31Exact)
    (round remaining : U32) (assignment : Usize) (hr : round.val+remaining.val=9) (i : Nat) :
    suffixBase base round remaining assignment remaining.val i=
      if round.val < i ∧ i < 10 then
        (if (assignment.val/2^(9-i))%2=0 then 0 else 1) else base i := by
  rw [suffix_base_closed platform base round remaining assignment (by omega) _ le_rfl]
  by_cases h : round.val < i ∧ i < 10
  · rw [if_pos (by omega),if_pos h]
    have hw := digest_shift_word (i-round.val-1) (by omega)
    have he : remaining.val-1-(digestShiftWord (i-round.val-1)).val=9-i := by rw [hw]; omega
    rw [suffix_bit_field platform remaining (digestShiftWord (i-round.val-1)) assignment
      (by omega) (by rw [hw]; omega),he]
  · rw [if_neg (by omega),if_neg h]

#print axioms suffix_base_closed
#print axioms suffix_base_boolean
end I3
