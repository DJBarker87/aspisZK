import I3SuffixWords
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def suffixBitNative (remaining offset : U32) (assignment : Usize) : aspis_core.field.QM31 :=
  if Usize.wrapping_shr assignment (U32.wrapping_sub (U32.wrapping_sub remaining 1#u32) offset) &&& 1#usize=0#usize
    then aspis_core.field.QM31.ZERO else aspis_core.field.QM31.ONE

def suffixUpdatePolynomial (old : Nat → Polynomial QM31Exact) (round remaining : U32) (assignment : Usize) :
    Nat → Nat → Polynomial QM31Exact
  | 0 => old
  | n+1 => updatePolynomial (suffixUpdatePolynomial old round remaining assignment n)
      (suffixIndexWord round (digestShiftWord n)).val
      (C (absQM31 (suffixBitNative remaining (digestShiftWord n) assignment)))

theorem suffix_bit_canonical (remaining offset : U32) (assignment : Usize) :
    CanonQM31 (suffixBitNative remaining offset assignment) := by
  unfold suffixBitNative
  split_ifs
  · exact qm31_zero_canon
  · exact qm31_one_canon

theorem suffixUpdatePolynomial_degree (old : Nat → Polynomial QM31Exact) (round remaining : U32) (assignment : Usize)
    (d : Nat) (ho : ∀ i, (old i).natDegree ≤ d) (n j : Nat) :
    (suffixUpdatePolynomial old round remaining assignment n j).natDegree ≤ d := by
  induction n with
  | zero => exact ho j
  | succ n ih =>
    exact updatePolynomial_degree _ _ _ j d ih (by simp)

#print axioms suffix_bit_canonical
#print axioms suffixUpdatePolynomial_degree
end I3
