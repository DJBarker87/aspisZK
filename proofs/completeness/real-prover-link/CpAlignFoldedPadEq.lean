import PlatformWord
import CpAlignOpeningFold
import AspisHonestFoldedPadded

/-!
# CpAlign: the source's `foldedZeroPad` equals the tree's `foldedPadded` (`CpAlignFoldedPadEq`)

`CpAlign.foldedZeroPad` (defined in `CpAlignOpeningFold`) was written before the tree had
`AspisRefine.HonestFoldedPadded.foldedPadded`.  Both are
`if leaf < 65536 then <word-packed leaf> else fun _ => 0`.  This module proves they are the same
function, for every leaf, so that a later step can switch a theorem stated with one to the other.
No hypothesis is added; the proof uses `foldedZeroPad_eq_folded_of_lt`, `foldedPadded_of_lt` and
the definitions on the other branch.
-/

set_option autoImplicit false

namespace CpAlign

open AspisR1

/-- Pointwise: `foldedZeroPad w leaf = foldedPadded w leaf` for every word `w` and leaf. -/
theorem foldedZeroPad_eq_foldedPadded (w : LiteralTranscript.VWord) (leaf : Nat) :
    foldedZeroPad w leaf = AspisRefine.HonestFoldedPadded.foldedPadded w leaf := by
  by_cases h : leaf < 65536
  · rw [foldedZeroPad_eq_folded_of_lt w leaf h,
      AspisRefine.HonestFoldedPadded.foldedPadded_of_lt w leaf h]
  · have h' : 65536 ≤ leaf := Nat.le_of_not_lt h
    rw [AspisRefine.HonestFoldedPadded.foldedPadded_of_ge w leaf h']
    unfold foldedZeroPad
    rw [dite_eq_right h]

/-- Function level: `foldedZeroPad w = foldedPadded w`. -/
theorem foldedZeroPad_fun_eq_foldedPadded (w : LiteralTranscript.VWord) :
    foldedZeroPad w = AspisRefine.HonestFoldedPadded.foldedPadded w :=
  funext (foldedZeroPad_eq_foldedPadded w)

end CpAlign
