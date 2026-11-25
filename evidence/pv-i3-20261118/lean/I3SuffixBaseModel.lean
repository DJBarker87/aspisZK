import I3SuffixModel
import I3SelectorCoordinateLine
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def suffixBase (base : Nat → QM31Exact) (round remaining : U32) (assignment : Usize) : Nat → Nat → QM31Exact
  | 0 => base
  | n+1 => fun i => if i=(suffixIndexWord round (digestShiftWord n)).val then
      absQM31 (suffixBitNative remaining (digestShiftWord n) assignment) else suffixBase base round remaining assignment n i

theorem update_selector_line (base : Nat → QM31Exact) (varying index : Nat) (value : QM31Exact) (hne : index≠varying) :
    updatePolynomial (selectorLine base varying) index (C value)=
      selectorLine (fun i => if i=index then value else base i) varying := by
  funext i
  unfold updatePolynomial selectorLine
  by_cases hi : i=index
  · subst i
    simp [hne]
  · simp [hi]

theorem suffix_update_line (platform : I1.PlatformWord64) (base : Nat → QM31Exact)
    (round remaining : U32) (assignment : Usize) (hr : round.val+remaining.val < 10)
    (n : Nat) (hn : n ≤ remaining.val) :
    suffixUpdatePolynomial (selectorLine base round.val) round remaining assignment n=
      selectorLine (suffixBase base round remaining assignment n) round.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [suffixUpdatePolynomial,ih (by omega)]
    have hn1 := digest_shift_word n (by omega)
    have hidx := suffix_index_word platform round (digestShiftWord n) (by omega) (by omega)
    have hne : (suffixIndexWord round (digestShiftWord n)).val≠round.val := by rw [hidx,hn1]; omega
    exact update_selector_line _ _ _ _ hne

#print axioms update_selector_line
#print axioms suffix_update_line
end I3
