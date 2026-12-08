import R2LAttemptCEarlyRecord
import R0P.SemView
import R0P.Copy

/-! Static-field equalities between the emitted-code early record (`earlyInactive`,
`earlyShift`) and the model's compiled-payment template (`Compile.publicTemplate`),
without importing `ShiftEncoding42b`/`Link37d` (which clashes with `R2LBridgeRow0Masks`):
1. `earlyInactive_eq_template`: `earlyInactive = (R0P.copyInactiveRows.image physicalRow).erase (physicalRow 0)`.
2. `earlyShift_eq_native`: `earlyShift = nativeShiftPin3` (definitionally identical to `PTOP.Satisfier.Native.shift`). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PTOP.QuickPin3

open Aeneas Aeneas.Std ProverAspis PTOP.R2L.C
open scoped BigOperators

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Definitionally identical to `PTOP.Satisfier.Native.shift`. -/
def nativeShiftPin3 (j : Fin 2) (point : List FieldInstance54.QM31) : List FieldInstance54.QM31 :=
  if j = 0 then List.ofFn (R0P.SemSource.successorPoint (fun i : Fin 10 => point.getD i.val 0))
  else List.ofFn (R0P.SemSource.xor12Point (fun i : Fin 10 => point.getD i.val 0))

private theorem copy_mask_val_eq (w : Fin 64) :
    (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS[w.val]!).val =
      R0P.copyActiveRowMasks w := by
  fin_cases w <;>
    simp [aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS, R0P.copyActiveRowMasks]

private theorem u16_and_shl1_eq_zero_iff (u : U16) (k : Nat) (hk : k < 16) :
    (u &&& U16.wrapping_shl 1#u16 (UScalar.ofNatCore k (by change k < 2 ^ 32; omega))) = 0#u16 ↔
      u.val.testBit k = false := by
  constructor
  · intro h
    have hbv : u.bv &&& (1#16 : BitVec 16) <<< k = 0#16 := by
      have h0 : u.bv &&& (1#16 : BitVec 16) <<< (k % 16) = 0#16 := congrArg UScalar.bv h
      rwa [Nat.mod_eq_of_lt hk] at h0
    have hbit := congrArg (fun v : BitVec 16 => v.getLsbD k) hbv
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
      hk, decide_true, Nat.sub_self, Bool.true_and] at hbit
    have h1 : (1#16 : BitVec 16).getLsbD 0 = true := by decide
    rw [h1, Bool.and_true] at hbit
    simp only [Nat.lt_irrefl, decide_false, Bool.not_false, Bool.and_true] at hbit
    exact hbit
  · intro h
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    change u.bv &&& (1#16 : BitVec 16) <<< (k % 16) = 0#16
    rw [Nat.mod_eq_of_lt hk]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and]
    by_cases hik : i = k
    · subst hik
      have hu : u.bv.getLsbD i = false := h
      simp [hu]
    · by_cases hle : k ≤ i
      · have hpos : i - k ≠ 0 := by omega
        have h0 : (1#16 : BitVec 16).getLsbD (i - k) = false := by
          rw [BitVec.getLsbD_ofNat]
          cases hm : i - k with
          | zero => omega
          | succ m => simp [Nat.testBit_succ]
        simp [h0]
      · simp [hle]

theorem guardNativeInactive_iff_not_copyActiveRow (b : Fin 1024) :
    guardNativeInactive (earlyNativeRow b) ↔ ¬ R0P.CopyActiveRow b := by
  have hval : (earlyNativeRow b).val = b.val := Usize.ofNatCore_val_eq _
  have hdiv : (earlyNativeRow b).val / 16 = b.val / 16 := by rw [hval]
  have hmod : (earlyNativeRow b).val % 16 = b.val % 16 := by rw [hval]
  have hlt16 : b.val % 16 < 16 := Nat.mod_lt _ (by decide)
  have hlt64 : b.val / 16 < 64 := by omega
  have hbit : guardRowBit (earlyNativeRow b) =
      UScalar.ofNatCore (b.val % 16) (by change b.val % 16 < 2 ^ 32; omega) := by
    apply UScalar.eq_of_val_eq
    simp only [guardRowBit, UScalar.ofNatCore_val_eq, hmod]
  unfold guardNativeInactive R0P.CopyActiveRow
  rw [hdiv, hbit]
  have hiff := u16_and_shl1_eq_zero_iff
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS[b.val / 16]! (b.val % 16) hlt16
  rw [hiff, copy_mask_val_eq ⟨b.val / 16, hlt64⟩]
  simp

theorem earlyInactive_eq_template :
    earlyInactive =
      (R0P.copyInactiveRows.image PTOP.GuardModel.physicalRow).erase
        (PTOP.GuardModel.physicalRow 0) := by
  unfold earlyInactive R0P.copyInactiveRows
  congr 2
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact guardNativeInactive_iff_not_copyActiveRow b

private theorem successorCarry_eq_succCarry (x : List FieldInstance54.QM31) (c : Fin 10) :
    successorCarry (fun j => x.getD j 0) (c.val + 1) =
      R0P.SemSource.succCarry (fun i : Fin 10 => x.getD i.val 0) (9 - c.val) := by
  fin_cases c <;>
    simp [successorCarry, R0P.SemSource.succCarry, Finset.prod_Ico_succ_top] <;>
    ring

theorem earlyShift_eq_native : earlyShift = nativeShiftPin3 := by
  funext kind x
  fin_cases kind
  · unfold earlyShift nativeShiftPin3
    simp only [Fin.zero_eta, ↓reduceIte, Nat.zero_add, statementPointValue,
      show (1 : Nat) ≠ 0 by decide]
    congr 1
    funext i
    unfold successorCoordinate R0P.SemSource.successorPoint
    rw [successorCarry_eq_succCarry]
  · unfold earlyShift nativeShiftPin3
    simp only [↓reduceIte, statementPointValue,
      show (1 + 1 : Nat) ≠ 0 by decide, show (1 + 1 : Nat) ≠ 1 by decide]
    congr 1
    funext i
    unfold R0P.SemSource.xor12Point
    by_cases h6 : i.val = 6 <;> by_cases h7 : i.val = 7 <;> simp [h6, h7] <;> rfl

#print axioms earlyInactive_eq_template
#print axioms earlyShift_eq_native

end PTOP.QuickPin3
end
