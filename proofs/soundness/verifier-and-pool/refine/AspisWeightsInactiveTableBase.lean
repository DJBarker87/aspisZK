import R1SelectedOpeningFunctionals

/-! Pinned twelve-group inactive classification data. Each generated table
proof checks one high position and one of sixteen bits, with no field reduction. -/
set_option autoImplicit false
namespace AspisWeightsInactive

def group : Fin 64 → Fin 12 := ![0,1,2,3,4,5,5,6,4,5,5,5,7,7,7,7,7,7,7,4,4,5,5,6,4,5,5,5,7,7,7,4,7,7,7,7,4,5,5,5,4,5,5,5,8,9,10,8,11,2,2,10,4,5,5,6,4,5,5,6,7,7,7,7]
def masks : Fin 12 → Nat := ![32769,49217,49280,16448,32767,16383,49151,65535,49152,57344,49216,33024]

def coefficientIndex (j : Fin 64) (s : Fin 16) : Fin 1024 :=
  ⟨16 * j.val + s.val, by have := j.isLt; have := s.isLt; omega⟩

def inactiveAt (j : Fin 64) (s : Fin 16) : Bool :=
  let r := AspisR1.row (coefficientIndex j s)
  !(R0P.copyActiveRowMasks ⟨r.val / 16, by have := r.isLt; omega⟩).testBit (r.val % 16)
end AspisWeightsInactive
