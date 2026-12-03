import ManyPaymentWorkContract

/-! The UNROUNDED many-payment bound as a named expression, its rounding to
W/2^100 as a separate theorem, and the ProgrammingBad term evaluated at
n = 2^32 calls. Pure arithmetic. -/
set_option autoImplicit false
namespace ManySpend.Arithmetic

/-- KeyClash term per call (coordinate pairs over 190-bit keys). -/
def keyTerm (n K initLen : Nat) : ℚ :=
  ((2 * (n-1) * K * K + 2 * K * initLen : Nat) : ℚ) / (2 : ℚ)^190

/-- ProgrammingBad term of the whole telescope: 3 hybrid masses per cut, each at
most n * (T * epsP + epsC). -/
def progTerm (calls n : Nat) (T epsP epsC : ℚ) : ℚ := 3 * calls * n * (T * epsP + epsC)

/-- The exact sum shown to bound the distance: one-payment terms times calls,
8·calls·epsChk, the key term and the ProgrammingBad term. -/
def manyPaymentBound (calls n K initLen Q1 Q2 : Nat) (epsChk epsP epsC T : ℚ) : ℚ :=
  localTotal calls ((calls : ℚ) * Q1) ((calls : ℚ) * Q2) + 8 * calls * epsChk +
    3 * calls * keyTerm n K initLen + progTerm calls n T epsP epsC

/-- Rounding: the named bound is at most W/2^100 under the contract range. -/
theorem manyPaymentBound_le (calls n K initLen Q1 Q2 W : Nat) (epsChk epsP epsC T : ℚ)
    (callsCeiling : calls ≤ 2^32) (countedCalls : calls ≤ W)
    (prefixQuerySum : (calls : ℚ) * Q1 ≤ repeatedBudget calls W)
    (continuationQuerySum : (calls : ℚ) * Q2 ≤ repeatedBudget calls W)
    (arith : 8 * calls * epsChk + 3 * calls * keyTerm n K initLen + progTerm calls n T epsP epsC ≤
      (W : ℚ)/2^101) :
    manyPaymentBound calls n K initLen Q1 Q2 epsChk epsP epsC T ≤ (W : ℚ)/2^100 := by
  have h := counted_work_contract calls W callsCeiling countedCalls
    (shared := 8 * calls * epsChk) (cross := 3 * calls * keyTerm n K initLen)
    (prog := progTerm calls n T epsP epsC) (keys := 0)
    prefixQuerySum continuationQuerySum (by linarith)
  unfold total at h
  unfold manyPaymentBound
  linarith

/-- The ProgrammingBad term at n = calls = 2^32, a footprint T = 2^66 and the
per-point values epsP = 2^-186, epsC = 2^-200 (values to be justified by the
one-call premises; they are inputs here, not proved), as a multiple of 2^-100. -/
theorem progTerm_at_2_32 :
    progTerm (2^32) (2^32) (2^66) (1/2^186) (1/2^200) =
      (3 * 2^44 + 3 / 2^36) * (1/2^100 : ℚ) := by
  unfold progTerm
  norm_num

end ManySpend.Arithmetic
#print axioms ManySpend.Arithmetic.manyPaymentBound_le
#print axioms ManySpend.Arithmetic.progTerm_at_2_32
