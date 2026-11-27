import CompilerRowTermLane31
import CompilerRowTermRow31
import I3MaskLineRow
import I3SumcheckClaim
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

/-- The terminal polynomial on the first round's coordinate line, at the Boolean first coordinate `x`, sees the Boolean
row `(if upper then 512 + a else a)` in every coordinate. -/
theorem terminal_line_coords31 (platform : I1.PlatformWord64) (base : Nat → QM31Exact) (a : Nat) (ha : a < 2^9)
    (upper : Bool) (x : QM31Exact) (hx : x = if upper then 1 else 0) :
    ∀ i, i < 10 → (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a)
      (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val i).eval x =
      if ((if upper then 2^9+a else a) / 2^(9-i)) % 2 = 0 then 0 else 1 := by
  intro i hi
  have hshape := round_remaining_shape 0#u32 (by decide)
  rw [suffix_line_boolean_query platform base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) hshape x i,
    I2.usizen9_val a (by omega)]
  exact line_query_rowbit base a ha upper i hi x hx

/-- The helper terms of the terminal polynomial, summed over a Boolean row: a pure bookkeeping identity. -/
theorem helper_terms_sum31 (mu : QM31Exact) (H : Nat → QM31Exact) (Ab : Nat → Prop) [DecidablePred Ab] :
    ∑ r ∈ Finset.range 1024, (mu * H r + mu * mu * ((1 - (if Ab r then (1 : QM31Exact) else 0)) * H r)) =
      mu * ∑ r ∈ Finset.range 1024, H r + mu * mu * ∑ r ∈ Finset.range 1024, (if Ab r then 0 else H r) := by
  have hr : ∀ r, (mu * H r + mu * mu * ((1 - (if Ab r then (1 : QM31Exact) else 0)) * H r)) =
      mu * H r + mu * mu * (if Ab r then 0 else H r) := by
    intro r
    by_cases h : Ab r
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [Finset.sum_congr rfl (fun r _ => hr r), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- ITEM (b), from the pointwise rows: if at every Boolean row the terminal polynomial equals its helper terms
(which is what vanishing of the composition gives), the eta-free terminal cube sum of `hterm` is the helper terms'
sum, which vanishes by the lane sums. -/
theorem terminal_cube_sum_zero_of_rows31 (platform : I1.PlatformWord64) (sp : DigestPublic)
    (c : aspis_core.state_only_prefix.r0.Challenges) (columns : QColumns) (base : Nat → QM31Exact)
    (hlane : LaneSums31 columns)
    (hrow : ∀ r, r < 1024 → ∀ coord : Nat → Polynomial QM31Exact, ∀ x : QM31Exact,
      (∀ i, i < 10 → (coord i).eval x = if (r / 2 ^ (9 - i)) % 2 = 0 then 0 else 1) →
      (actualTerminalPolynomial sp columns c coord).eval x =
        absQM31 c.mu * colCell23 columns 26 r +
        absQM31 c.mu * absQM31 c.mu *
          ((1 - (if (activeRowMasks[r / 16]!).val.testBit (r % 16) = true then 1 else 0)) * colCell23 columns 26 r)) :
    (∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp columns c (selectorLine (suffixBase base 0#u32
      (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 0) +
    ∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp columns c (selectorLine (suffixBase base 0#u32
      (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 1 = 0 := by
  have e0 : ∀ a ∈ Finset.range 512, (actualTerminalPolynomial sp columns c (selectorLine (suffixBase base 0#u32
      (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 0 =
      absQM31 c.mu * colCell23 columns 26 a +
        absQM31 c.mu * absQM31 c.mu *
          ((1 - (if (activeRowMasks[a / 16]!).val.testBit (a % 16) = true then 1 else 0)) * colCell23 columns 26 a) := by
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have := hrow a (by omega) (fun i => (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32)
      (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val i)) 0 (fun i hi => by
        have h := terminal_line_coords31 platform base a (by omega) false 0 (by simp) i hi
        simpa using h)
    exact this
  have e1 : ∀ a ∈ Finset.range 512, (actualTerminalPolynomial sp columns c (selectorLine (suffixBase base 0#u32
      (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 1 =
      absQM31 c.mu * colCell23 columns 26 (512 + a) +
        absQM31 c.mu * absQM31 c.mu *
          ((1 - (if (activeRowMasks[(512 + a) / 16]!).val.testBit ((512 + a) % 16) = true then 1 else 0)) *
            colCell23 columns 26 (512 + a)) := by
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have := hrow (512 + a) (by omega) (fun i => (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32)
      (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val i)) 1 (fun i hi => by
        have h := terminal_line_coords31 platform base a (by omega) true 1 (by simp) i hi
        simpa using h)
    exact this
  rw [Finset.sum_congr rfl e0, Finset.sum_congr rfl e1]
  have hs := helper_terms_sum31 (absQM31 c.mu) (fun r => colCell23 columns 26 r)
    (fun r => (activeRowMasks[r / 16]!).val.testBit (r % 16) = true)
  have hsplit : ∀ F : Nat → QM31Exact, ∑ r ∈ Finset.range 1024, F r =
      ∑ a ∈ Finset.range 512, F a + ∑ a ∈ Finset.range 512, F (512 + a) := by
    intro F
    rw [show (1024 : Nat) = 512 + 512 by norm_num, Finset.sum_range_add]
  rw [← hsplit (fun r => absQM31 c.mu * colCell23 columns 26 r +
    absQM31 c.mu * absQM31 c.mu *
      ((1 - (if (activeRowMasks[r / 16]!).val.testBit (r % 16) = true then 1 else 0)) * colCell23 columns 26 r)), hs,
    hlane.1, hlane.2]
  simp

#print axioms terminal_line_coords31
#print axioms helper_terms_sum31
#print axioms terminal_cube_sum_zero_of_rows31
end I3
