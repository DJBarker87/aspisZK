import AspisPoolHashWide1
import AspisPoolHashConstants1

/-! Scalar wrapping sites of the emitted internal_linear_lazy. Canonical
reads and reduced words are independent symbolic leaves. No round is run. -/
set_option autoImplicit false
namespace AspisRefine.PoolHash1.Wide
open Aeneas Aeneas.Std AspisX2

def internal_linear_lazy_i2 : Expr := .add (.word 0) (.word 1)

def internal_linear_lazy_i4 : Expr := .add internal_linear_lazy_i2 (.word 2)

def internal_linear_lazy_i6 : Expr := .add internal_linear_lazy_i4 (.word 3)

def internal_linear_lazy_i8 : Expr := .add internal_linear_lazy_i6 (.word 4)

def internal_linear_lazy_i10 : Expr := .add internal_linear_lazy_i8 (.word 5)

def internal_linear_lazy_i12 : Expr := .add internal_linear_lazy_i10 (.word 6)

def internal_linear_lazy_i14 : Expr := .add internal_linear_lazy_i12 (.word 7)

def internal_linear_lazy_i16 : Expr := .add internal_linear_lazy_i14 (.word 8)

def internal_linear_lazy_i18 : Expr := .add internal_linear_lazy_i16 (.word 9)

def internal_linear_lazy_i20 : Expr := .add internal_linear_lazy_i18 (.word 10)

def internal_linear_lazy_i22 : Expr := .add internal_linear_lazy_i20 (.word 11)

def internal_linear_lazy_i24 : Expr := .add internal_linear_lazy_i22 (.word 12)

def internal_linear_lazy_i26 : Expr := .add internal_linear_lazy_i24 (.word 13)

def internal_linear_lazy_part_sum : Expr := .add internal_linear_lazy_i26 (.word 14)

def internal_linear_lazy_full_sum : Expr := .add internal_linear_lazy_part_sum (.word 15)

def internal_linear_lazy_i30 : Expr := .add internal_linear_lazy_part_sum (.lit 2147483647#u64)

def internal_linear_lazy_i32 : Expr := .sub internal_linear_lazy_i30 (.word 15)

def internal_linear_lazy_i36 : Expr := .shl (.word 17) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[0]!))

def internal_linear_lazy_i37 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i36

def internal_linear_lazy_i41 : Expr := .shl (.word 19) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[1]!))

def internal_linear_lazy_i42 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i41

def internal_linear_lazy_i46 : Expr := .shl (.word 21) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[2]!))

def internal_linear_lazy_i47 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i46

def internal_linear_lazy_i51 : Expr := .shl (.word 23) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[3]!))

def internal_linear_lazy_i52 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i51

def internal_linear_lazy_i56 : Expr := .shl (.word 25) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[4]!))

def internal_linear_lazy_i57 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i56

def internal_linear_lazy_i61 : Expr := .shl (.word 27) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[5]!))

def internal_linear_lazy_i62 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i61

def internal_linear_lazy_i66 : Expr := .shl (.word 29) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[6]!))

def internal_linear_lazy_i67 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i66

def internal_linear_lazy_i71 : Expr := .shl (.word 31) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[7]!))

def internal_linear_lazy_i72 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i71

def internal_linear_lazy_i76 : Expr := .shl (.word 33) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[8]!))

def internal_linear_lazy_i77 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i76

def internal_linear_lazy_i81 : Expr := .shl (.word 35) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[9]!))

def internal_linear_lazy_i82 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i81

def internal_linear_lazy_i86 : Expr := .shl (.word 37) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[10]!))

def internal_linear_lazy_i87 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i86

def internal_linear_lazy_i91 : Expr := .shl (.word 39) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[11]!))

def internal_linear_lazy_i92 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i91

def internal_linear_lazy_i96 : Expr := .shl (.word 41) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[12]!))

def internal_linear_lazy_i97 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i96

def internal_linear_lazy_i101 : Expr := .shl (.word 43) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[13]!))

def internal_linear_lazy_i102 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i101

def internal_linear_lazy_i106 : Expr := .shl (.word 45) (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[14]!))

def internal_linear_lazy_i107 : Expr := .add internal_linear_lazy_full_sum internal_linear_lazy_i106

def internalSites : List Expr := [
  internal_linear_lazy_i2,
  internal_linear_lazy_i4,
  internal_linear_lazy_i6,
  internal_linear_lazy_i8,
  internal_linear_lazy_i10,
  internal_linear_lazy_i12,
  internal_linear_lazy_i14,
  internal_linear_lazy_i16,
  internal_linear_lazy_i18,
  internal_linear_lazy_i20,
  internal_linear_lazy_i22,
  internal_linear_lazy_i24,
  internal_linear_lazy_i26,
  internal_linear_lazy_part_sum,
  internal_linear_lazy_full_sum,
  internal_linear_lazy_i30,
  internal_linear_lazy_i32,
  internal_linear_lazy_i36,
  internal_linear_lazy_i37,
  internal_linear_lazy_i41,
  internal_linear_lazy_i42,
  internal_linear_lazy_i46,
  internal_linear_lazy_i47,
  internal_linear_lazy_i51,
  internal_linear_lazy_i52,
  internal_linear_lazy_i56,
  internal_linear_lazy_i57,
  internal_linear_lazy_i61,
  internal_linear_lazy_i62,
  internal_linear_lazy_i66,
  internal_linear_lazy_i67,
  internal_linear_lazy_i71,
  internal_linear_lazy_i72,
  internal_linear_lazy_i76,
  internal_linear_lazy_i77,
  internal_linear_lazy_i81,
  internal_linear_lazy_i82,
  internal_linear_lazy_i86,
  internal_linear_lazy_i87,
  internal_linear_lazy_i91,
  internal_linear_lazy_i92,
  internal_linear_lazy_i96,
  internal_linear_lazy_i97,
  internal_linear_lazy_i101,
  internal_linear_lazy_i102,
  internal_linear_lazy_i106,
  internal_linear_lazy_i107
]

theorem internal_certificates :
    ∀ e ∈ internalSites, Safe e ∧ hi e < 2^62 := by
  simp only [internalSites,
    internal_linear_lazy_i2,
    internal_linear_lazy_i4,
    internal_linear_lazy_i6,
    internal_linear_lazy_i8,
    internal_linear_lazy_i10,
    internal_linear_lazy_i12,
    internal_linear_lazy_i14,
    internal_linear_lazy_i16,
    internal_linear_lazy_i18,
    internal_linear_lazy_i20,
    internal_linear_lazy_i22,
    internal_linear_lazy_i24,
    internal_linear_lazy_i26,
    internal_linear_lazy_part_sum,
    internal_linear_lazy_full_sum,
    internal_linear_lazy_i30,
    internal_linear_lazy_i32,
    internal_linear_lazy_i36,
    internal_linear_lazy_i37,
    internal_linear_lazy_i41,
    internal_linear_lazy_i42,
    internal_linear_lazy_i46,
    internal_linear_lazy_i47,
    internal_linear_lazy_i51,
    internal_linear_lazy_i52,
    internal_linear_lazy_i56,
    internal_linear_lazy_i57,
    internal_linear_lazy_i61,
    internal_linear_lazy_i62,
    internal_linear_lazy_i66,
    internal_linear_lazy_i67,
    internal_linear_lazy_i71,
    internal_linear_lazy_i72,
    internal_linear_lazy_i76,
    internal_linear_lazy_i77,
    internal_linear_lazy_i81,
    internal_linear_lazy_i82,
    internal_linear_lazy_i86,
    internal_linear_lazy_i87,
    internal_linear_lazy_i91,
    internal_linear_lazy_i92,
    internal_linear_lazy_i96,
    internal_linear_lazy_i97,
    internal_linear_lazy_i101,
    internal_linear_lazy_i102,
    internal_linear_lazy_i106,
    internal_linear_lazy_i107,
    aspis_statement.poseidon2.INTERNAL_SHIFTS]
  decide

theorem internal_no_wrap (e : Expr) (he : e ∈ internalSites)
    (xs : Nat → U32) (hc : ∀ i, Canon (xs i)) :
    (evalU xs e).val = evalN xs e ∧ (evalU xs e).val < 2^62 :=
  bounded e (internal_certificates e he).1 (internal_certificates e he).2 xs hc

#print axioms internal_certificates
#print axioms internal_no_wrap
end AspisRefine.PoolHash1.Wide
