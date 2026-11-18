import AspisPoolHashWide1
import AspisPoolHashConstants1

/-! Scalar wrapping sites of the emitted external_linear_lazy. Canonical
reads and reduced words are independent symbolic leaves. No round is run. -/
set_option autoImplicit false
namespace AspisRefine.PoolHash1.Wide
open Aeneas Aeneas.Std AspisX2

def external_linear_lazy_i2 : Expr := .add (.word 16) (.word 17)

def external_linear_lazy_i4 : Expr := .add external_linear_lazy_i2 (.word 18)

def external_linear_lazy_s0 : Expr := .add external_linear_lazy_i4 (.word 19)

def external_linear_lazy_i8 : Expr := .add (.word 20) (.word 21)

def external_linear_lazy_i10 : Expr := .add external_linear_lazy_i8 (.word 22)

def external_linear_lazy_s1 : Expr := .add external_linear_lazy_i10 (.word 23)

def external_linear_lazy_i14 : Expr := .add (.word 24) (.word 25)

def external_linear_lazy_i16 : Expr := .add external_linear_lazy_i14 (.word 26)

def external_linear_lazy_s2 : Expr := .add external_linear_lazy_i16 (.word 27)

def external_linear_lazy_i20 : Expr := .add (.word 28) (.word 29)

def external_linear_lazy_i22 : Expr := .add external_linear_lazy_i20 (.word 30)

def external_linear_lazy_s3 : Expr := .add external_linear_lazy_i22 (.word 31)

def external_linear_lazy_i25 : Expr := .add (.word 16) external_linear_lazy_s0

def external_linear_lazy_i27 : Expr := .add (.word 20) external_linear_lazy_s1

def external_linear_lazy_i29 : Expr := .add (.word 24) external_linear_lazy_s2

def external_linear_lazy_i31 : Expr := .add (.word 28) external_linear_lazy_s3

def external_linear_lazy_i33 : Expr := .add (.word 17) external_linear_lazy_s0

def external_linear_lazy_i35 : Expr := .add (.word 21) external_linear_lazy_s1

def external_linear_lazy_i37 : Expr := .add (.word 25) external_linear_lazy_s2

def external_linear_lazy_i39 : Expr := .add (.word 29) external_linear_lazy_s3

def external_linear_lazy_i41 : Expr := .add (.word 18) external_linear_lazy_s0

def external_linear_lazy_i43 : Expr := .add (.word 22) external_linear_lazy_s1

def external_linear_lazy_i45 : Expr := .add (.word 26) external_linear_lazy_s2

def external_linear_lazy_i47 : Expr := .add (.word 30) external_linear_lazy_s3

def external_linear_lazy_i49 : Expr := .add (.word 19) external_linear_lazy_s0

def external_linear_lazy_i51 : Expr := .add (.word 23) external_linear_lazy_s1

def external_linear_lazy_i53 : Expr := .add (.word 27) external_linear_lazy_s2

def external_linear_lazy_i55 : Expr := .add (.word 31) external_linear_lazy_s3

def externalSites : List Expr := [
  external_linear_lazy_i2,
  external_linear_lazy_i4,
  external_linear_lazy_s0,
  external_linear_lazy_i8,
  external_linear_lazy_i10,
  external_linear_lazy_s1,
  external_linear_lazy_i14,
  external_linear_lazy_i16,
  external_linear_lazy_s2,
  external_linear_lazy_i20,
  external_linear_lazy_i22,
  external_linear_lazy_s3,
  external_linear_lazy_i25,
  external_linear_lazy_i27,
  external_linear_lazy_i29,
  external_linear_lazy_i31,
  external_linear_lazy_i33,
  external_linear_lazy_i35,
  external_linear_lazy_i37,
  external_linear_lazy_i39,
  external_linear_lazy_i41,
  external_linear_lazy_i43,
  external_linear_lazy_i45,
  external_linear_lazy_i47,
  external_linear_lazy_i49,
  external_linear_lazy_i51,
  external_linear_lazy_i53,
  external_linear_lazy_i55
]

theorem external_certificates :
    ∀ e ∈ externalSites, Safe e ∧ hi e < 2^62 := by
  decide

theorem external_no_wrap (e : Expr) (he : e ∈ externalSites)
    (xs : Nat → U32) (hc : ∀ i, Canon (xs i)) :
    (evalU xs e).val = evalN xs e ∧ (evalU xs e).val < 2^62 :=
  bounded e (external_certificates e he).1 (external_certificates e he).2 xs hc

#print axioms external_certificates
#print axioms external_no_wrap
end AspisRefine.PoolHash1.Wide
