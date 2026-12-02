import SatFields
import ShiftEncoding42b
import TraceReadsP

noncomputable section
namespace PTOP.Satisfier.Native
open Polynomial PTOP.EarlyRows PTOP.TraceModelP
open R0P.SemSource
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Symbolic source carry formula; only ten coordinate positions are split. -/
theorem successor_eval (p : Fin 10 → F) (i : Fin 10) :
    (I3.successorPolynomial (fun k => C (p k)) i).eval 0 = successorPoint p i := by
  fin_cases i <;>
    simp [I3.successorPolynomial, I3.carryPolynomial, successorPoint, succCarry,
      Fin.prod_univ_succ, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_prod] <;> ring

/-- Native statement shifts, without Boolean decoding away from the cube. -/
def shift (j : Fin 2) (point : List F) : List F :=
  if j = 0 then List.ofFn (successorPoint (fun i : Fin 10 => point.getD i.val 0))
  else List.ofFn (xor12Point (fun i : Fin 10 => point.getD i.val 0))

theorem shift_coordinates : I3.PublicShiftCoordinates42 shift := by
  intro point w i
  fin_cases w
  · change point.getD i.val 0 = _
    simp only [I3.shiftedPoint42, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
    simp [I3.statementPolynomial]
  · change (shift 0 point).getD i.val 0 = (I3.shiftedPoint42 point 1).getD i.val 0
    have h0 : shift 0 point = List.ofFn (successorPoint (fun i : Fin 10 => point.getD i.val 0)) := rfl
    rw [h0]
    simp only [I3.shiftedPoint42, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
    change successorPoint (fun j : Fin 10 => point.getD j.val 0) i =
      (I3.successorPolynomial (fun j : Fin 10 => C (point.getD j.val 0)) i).eval 0
    exact (successor_eval _ i).symm
  · change (shift 1 point).getD i.val 0 = (I3.shiftedPoint42 point 2).getD i.val 0
    have h1 : shift 1 point = List.ofFn (xor12Point (fun i : Fin 10 => point.getD i.val 0)) := rfl
    rw [h1]
    simp only [I3.shiftedPoint42, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
    change xor12Point (fun j : Fin 10 => point.getD j.val 0) i =
      (I3.xorPolynomial (fun j : Fin 10 => C (point.getD j.val 0)) i).eval 0
    unfold I3.xorPolynomial xor12Point
    by_cases hi : i.val = 6 ∨ i.val = 7 <;> simp [hi, or_comm]

theorem shift_boolean (b : Fin 1024) (w : Fin 3) :
    claimPoints shift (PTOP.MaskValidity2.point (physicalRow b)) w =
      (PTOP.MaskValidity2.point (physicalRow (PTOP.TraceReadsP.shifted b w)) : List F) := by
  have hc := PTOP.TraceReadGeometryP.point_coordinates (F := F) (physicalRow b)
  fin_cases w
  · rfl
  · change shift 0 _ = _
    unfold shift
    rw [ite_eq_left (Eq.refl _), hc, successorPoint_ofBool,
      PTOP.TraceReadGeometryP.row_physical]
    rfl
  · change shift 1 _ = _
    unfold shift
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hc, xor12Point_ofBool,
      PTOP.TraceReadGeometryP.row_physical]
    have he : PTOP.TraceReadsP.shifted b 2 = R0P.xor12Row b := by
      apply Fin.ext
      change 16*(b.val/16)+(b.val%16 ^^^ 12) = b.val ^^^ 12
      have hlow : b.val % 16 ^^^ 12 < 16 :=
        Nat.xor_lt_two_pow (n := 4) (Nat.mod_lt _ (by decide)) (by decide)
      apply Nat.eq_of_testBit_eq
      intro k
      have h1 := Nat.testBit_two_pow_mul_add (b.val/16) (b := b.val%16 ^^^ 12) (i := 4) hlow k
      have h2 := Nat.testBit_two_pow_mul_add (b.val/16) (b := b.val%16) (i := 4)
        (Nat.mod_lt _ (by decide)) k
      have hdiv : 2^4*(b.val/16)+b.val%16 = b.val := by omega
      rw [hdiv] at h2
      rw [show (2 : Nat)^4 = 16 from rfl] at h1
      rw [h1]
      conv_rhs => rw [Nat.testBit_xor]
      by_cases hk : k < 4
      · simpa only [ite_eq_left hk, Nat.testBit_xor] using congrArg (fun t => t ^^ (12 : Nat).testBit k) h2.symm
      · rw [ite_eq_right hk]
        have h12 : (12 : Nat).testBit k = false :=
          Nat.testBit_eq_false_of_lt (by have hp : 16 ≤ 2^k := (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 4 ≤ k)); omega)
        rw [h12, Bool.xor_false]
        rw [ite_eq_right hk] at h2
        exact h2.symm
    change List.ofFn (R0P.Sumcheck.ofBool (R0P.rowBits (R0P.xor12Row b))) =
      PTOP.MaskValidity2.point (physicalRow (PTOP.TraceReadsP.shifted b 2))
    rw [he]
    rfl

#print axioms successor_eval
#print axioms shift_coordinates
#print axioms shift_boolean
end PTOP.Satisfier.Native
end
