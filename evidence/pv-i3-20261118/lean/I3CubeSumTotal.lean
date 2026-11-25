import I3CubeSum
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- Item (a), polynomial side: the first round polynomial's two endpoints sum to the native row-mask
sum, 512 times each side fold, and the eta-scaled terminal cube sum (to be shown zero by item (b)). -/
theorem round0_cube_sum (platform : I1.PlatformWord64) (columns : QColumns) (hcols : ColumnShape columns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (sp : DigestPublic)
    (base : Nat → QM31Exact) (total : aspis_core.field.QM31)
    (htotal : host_semantic.rows_mask_sum columns=ok total) :
    (roundOracleTerm(sp,columns,c,eta,coefficients,base,0#u32)).eval 0+
      (roundOracleTerm(sp,columns,c,eta,coefficients,base,0#u32)).eval 1=
    absQM31 total+
      512*((extraSidePolynomial coefficients 0).eval 0+(extraSidePolynomial coefficients 0).eval 1)+
      512*((extraSidePolynomial coefficients 1).eval 0+(extraSidePolynomial coefficients 1).eval 1)+
      absQM31 eta*((∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp columns c (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 0)+
        ∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp columns c (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 1) := by
  obtain ⟨ct,etot,hex⟩ := rows_mask_sum_total platform columns hcols total htotal
  have hcnt : (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 0#u32)).val=512 := by
    rw [round_assignment_count platform 0#u32 (by decide)]
    rfl
  have hP : ∀ x : QM31Exact, (roundOracleTerm(sp,columns,c,eta,coefficients,base,0#u32)).eval x=
      ∑ a ∈ Finset.range 512, ((actualMaskPolynomial columns (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval x+
        absQM31 eta*(actualTerminalPolynomial sp columns c (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval x+
        (actualExtraPolynomial coefficients (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval x) := by
    intro x
    rw [sampleSumPolynomial_eval,hcnt]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  have m0 : ∀ a, a < 512 → absQM31 (rowVal columns (I2.usizen9 a))=
      (actualMaskPolynomial columns (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 0 := by
    intro a ha
    obtain ⟨q,hq⟩ := hex a (by omega)
    rw [rowVal_eq columns _ q hq]
    exact mask_line_row platform columns hcols base a (by omega) false 0 rfl q hq
  have m1 : ∀ a, a < 512 → absQM31 (rowVal columns (I2.usizen9 (512+a)))=
      (actualMaskPolynomial columns (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 1 := by
    intro a ha
    obtain ⟨q,hq⟩ := hex (512+a) (by omega)
    rw [rowVal_eq columns _ q hq]
    have h := mask_line_row platform columns hcols base a (by omega) true 1 rfl q (by
      simpa only [show (2:Nat)^9=512 by norm_num,ite_true] using hq)
    exact h
  have hmask : (∑ a ∈ Finset.range 512, (actualMaskPolynomial columns (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 0)+
      ∑ a ∈ Finset.range 512, (actualMaskPolynomial columns (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 1=absQM31 total := by
    have e0 : (∑ a ∈ Finset.range 512, absQM31 (rowVal columns (I2.usizen9 a)))=
        ∑ a ∈ Finset.range 512, (actualMaskPolynomial columns (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 0 :=
      Finset.sum_congr rfl (fun a ha => m0 a (Finset.mem_range.mp ha))
    have e1 : (∑ a ∈ Finset.range 512, absQM31 (rowVal columns (I2.usizen9 (512+a))))=
        ∑ a ∈ Finset.range 512, (actualMaskPolynomial columns (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 1 :=
      Finset.sum_congr rfl (fun a ha => m1 a (Finset.mem_range.mp ha))
    rw [etot,show (1024:Nat)=512+512 by norm_num,Finset.sum_range_add,e0,e1]
  have hextra : ∀ x : QM31Exact, (∑ a ∈ Finset.range 512, (actualExtraPolynomial coefficients (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval x)=
      (128:Nat) • (2 • ((extraSidePolynomial coefficients 0).eval 0+(extraSidePolynomial coefficients 0).eval 1)+
        2 • ((extraSidePolynomial coefficients 1).eval 0+(extraSidePolynomial coefficients 1).eval 1)) := by
    intro x
    rw [←extra_counting (fun y => (extraSidePolynomial coefficients 0).eval y)
      (fun y => (extraSidePolynomial coefficients 1).eval y)]
    exact Finset.sum_congr rfl (fun a ha => extra_line0_eval platform coefficients base a
      (by have := Finset.mem_range.mp ha; omega) x)
  rw [hP 0,hP 1]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [hextra 0,hextra 1,←hmask]
  simp only [nsmul_eq_mul]
  push_cast
  ring

#print axioms round0_cube_sum
end I3
