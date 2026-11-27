import GuardSufficiencyCoefficientSource

/-! Explicit inverse to the inner four-channel coefficient layout.
This constructs interpolation directions, without an evaluation-entry premise. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open PTOP.GuardSufficiencyFoldSource PTOP.GuardSufficiencyCoefficientSource
variable {E : Type*} [Field E]

def innerUnpack {n : Nat} (q : Vec E (4*n)) : Four (Fin n → E) :=
  (fun j => q (wire j 0),fun ch j => q (wire j ⟨ch.val+1,by omega⟩))

theorem inner_unpack {n : Nat} (q : Vec E (4*n)) :
    innerCoefficients (innerUnpack q) = q := by
  funext i
  simp only [innerCoefficients,innerUnpack,channel]
  split_ifs <;> dsimp only <;> apply congrArg q <;> apply Fin.ext <;> dsimp [wire] <;> omega

theorem smallest_inner_unpack (q : Vec (ZMod 3) 4) :
    innerCoefficients (innerUnpack (n:=1) q) = q :=
  inner_unpack (n:=1) q

#print axioms inner_unpack
#print axioms smallest_inner_unpack
end PTOP.GuardModel
