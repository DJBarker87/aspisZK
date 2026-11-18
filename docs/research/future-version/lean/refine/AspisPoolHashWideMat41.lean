import AspisPoolHashWide1
import AspisPoolHashConstants1

/-! Scalar wrapping sites of the emitted mat4_lazy_values. Canonical
reads and reduced words are independent symbolic leaves. No round is run. -/
set_option autoImplicit false
namespace AspisRefine.PoolHash1.Wide
open Aeneas Aeneas.Std AspisX2

def mat4_lazy_values_i : Expr := .mul (.lit 2#u64) (.word 0)

def mat4_lazy_values_i1 : Expr := .mul (.lit 3#u64) (.word 1)

def mat4_lazy_values_i2 : Expr := .add mat4_lazy_values_i mat4_lazy_values_i1

def mat4_lazy_values_i3 : Expr := .add mat4_lazy_values_i2 (.word 2)

def mat4_lazy_values_i4 : Expr := .add mat4_lazy_values_i3 (.word 3)

def mat4_lazy_values_i5 : Expr := .mul (.lit 2#u64) (.word 1)

def mat4_lazy_values_i6 : Expr := .add (.word 0) mat4_lazy_values_i5

def mat4_lazy_values_i7 : Expr := .mul (.lit 3#u64) (.word 2)

def mat4_lazy_values_i8 : Expr := .add mat4_lazy_values_i6 mat4_lazy_values_i7

def mat4_lazy_values_i9 : Expr := .add mat4_lazy_values_i8 (.word 3)

def mat4_lazy_values_i10 : Expr := .add (.word 0) (.word 1)

def mat4_lazy_values_i11 : Expr := .mul (.lit 2#u64) (.word 2)

def mat4_lazy_values_i12 : Expr := .add mat4_lazy_values_i10 mat4_lazy_values_i11

def mat4_lazy_values_i13 : Expr := .mul (.lit 3#u64) (.word 3)

def mat4_lazy_values_i14 : Expr := .add mat4_lazy_values_i12 mat4_lazy_values_i13

def mat4_lazy_values_i15 : Expr := .mul (.lit 3#u64) (.word 0)

def mat4_lazy_values_i16 : Expr := .add mat4_lazy_values_i15 (.word 1)

def mat4_lazy_values_i17 : Expr := .add mat4_lazy_values_i16 (.word 2)

def mat4_lazy_values_i18 : Expr := .mul (.lit 2#u64) (.word 3)

def mat4_lazy_values_i19 : Expr := .add mat4_lazy_values_i17 mat4_lazy_values_i18

def mat4Sites : List Expr := [
  mat4_lazy_values_i,
  mat4_lazy_values_i1,
  mat4_lazy_values_i2,
  mat4_lazy_values_i3,
  mat4_lazy_values_i4,
  mat4_lazy_values_i5,
  mat4_lazy_values_i6,
  mat4_lazy_values_i7,
  mat4_lazy_values_i8,
  mat4_lazy_values_i9,
  mat4_lazy_values_i10,
  mat4_lazy_values_i11,
  mat4_lazy_values_i12,
  mat4_lazy_values_i13,
  mat4_lazy_values_i14,
  mat4_lazy_values_i15,
  mat4_lazy_values_i16,
  mat4_lazy_values_i17,
  mat4_lazy_values_i18,
  mat4_lazy_values_i19
]

theorem mat4_certificates :
    ∀ e ∈ mat4Sites, Safe e ∧ hi e < 2^62 := by
  decide

theorem mat4_no_wrap (e : Expr) (he : e ∈ mat4Sites)
    (xs : Nat → U32) (hc : ∀ i, Canon (xs i)) :
    (evalU xs e).val = evalN xs e ∧ (evalU xs e).val < 2^62 :=
  bounded e (mat4_certificates e he).1 (mat4_certificates e he).2 xs hc

#print axioms mat4_certificates
#print axioms mat4_no_wrap
end AspisRefine.PoolHash1.Wide
