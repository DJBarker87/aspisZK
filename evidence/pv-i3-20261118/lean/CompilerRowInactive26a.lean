import CompilerRowPadActive26j
import I3ActivePolynomial
import I3CompleteCompositionModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- ADOPTED client std row (owner, 16 November 2026, same record and decision as the sort_unstable / dedup rows;
client-new-rows.md, section core::num::{u16}::count_ones): number of 1 bits of x, in 0..=16, as u32; total. -/
def StdU16CountOnesAdopted16Nov : Prop :=
  ∀ m : U16, ∃ n : U32, core.num.U16.count_ones m = ok n ∧
    n.val = (List.range 16).countP (fun i => m.val.testBit i)

/-- ADOPTED client std row (same record, section core::num::{u16}::trailing_zeros): number of trailing 0 bits of
x, in 0..=16 (16 iff x = 0), as u32; total. -/
def StdU16TrailingZerosAdopted16Nov : Prop :=
  ∀ m : U16, ∃ n : U32, core.num.U16.trailing_zeros m = ok n ∧
    (m.val = 0 → n.val = 16) ∧
    (m.val ≠ 0 → n.val < 16 ∧ m.val.testBit n.val = true ∧ ∀ j, j < n.val → m.val.testBit j = false)

theorem tail_bit26 : ∀ (k m : Nat), m.testBit k = true → (∀ j, j < k → m.testBit j = false) →
    ∀ i, (m &&& (m-1)).testBit i = (m.testBit i && decide (i ≠ k)) := by
  intro k
  induction k with
  | zero =>
    intro m hk _ i
    have hm : m % 2 = 1 := by simpa [Nat.testBit_zero] using hk
    obtain ⟨q,rfl⟩ : ∃ q, m = 2*q+1 := ⟨m/2,by omega⟩
    have e : 2*q+1-1 = 2*q := by omega
    rw [e]
    cases i with
    | zero => simp [Nat.testBit_and, Nat.testBit_zero]
    | succ j =>
      have e1 : (2*q+1)/2 = q := by omega
      have e2 : (2*q)/2 = q := by omega
      rw [Nat.testBit_and]
      simp only [Nat.testBit_succ, e1, e2]
      simp
  | succ k ih =>
    intro m hk hlow i
    have h0 : m.testBit 0 = false := hlow 0 (by omega)
    have hm : m % 2 = 0 := by simpa [Nat.testBit_zero] using h0
    obtain ⟨q,rfl⟩ : ∃ q, m = 2*q := ⟨m/2,by omega⟩
    have hq : q.testBit k = true := by
      have := hk; rw [Nat.testBit_succ] at this
      have e : 2*q/2 = q := by omega
      rwa [e] at this
    have hq0 : 0 < q := by
      by_contra hz
      have : q = 0 := by omega
      subst this; simp at hq
    have hlow' : ∀ j, j < k → q.testBit j = false := by
      intro j hj
      have := hlow (j+1) (by omega)
      rw [Nat.testBit_succ] at this
      have e : 2*q/2 = q := by omega
      rwa [e] at this
    have e : 2*q-1 = 2*(q-1)+1 := by omega
    rw [e]
    cases i with
    | zero => simp [Nat.testBit_and, Nat.testBit_zero]
    | succ j =>
      have e1 : (2*q)/2 = q := by omega
      have e2 : (2*(q-1)+1)/2 = q-1 := by omega
      have := ih q hq hlow' j
      rw [Nat.testBit_and] at this
      rw [Nat.testBit_and]
      simp only [Nat.testBit_succ, e1, e2]
      rw [this]
      simp

theorem maskTail_val26 (mask : U16) : (maskTail mask).val = mask.val &&& (mask.val - 1) := by
  have hsub : (U16.wrapping_sub mask 1#u16).val = mask.val - 1 ∨ mask.val = 0 := by
    by_cases h0 : mask.val = 0
    · exact Or.inr h0
    · left
      rw [U16.wrapping_sub_val_eq]
      simp only [show (1#u16).val=1 from rfl,UScalar.size_def,UScalarTy.numBits]
      have bound := mask.bv.isLt
      change mask.val<2^16 at bound
      omega
  rw [maskTail, UScalar.val_and]
  rcases hsub with h | h
  · rw [h]
  · rw [h]; simp

#print axioms tail_bit26
#print axioms maskTail_val26
end I3
