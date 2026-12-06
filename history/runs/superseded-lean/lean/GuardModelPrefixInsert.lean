import GuardModelFamilyCore

/-! Linear insertion of a query vector into one free prefix channel. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.GuardSufficiencyPrefix
variable {E : Type*} [Field E]

def prefixInsert0 (ch : Fin 3) : (Fin 22 → E) →ₗ[E] Output E where
  toFun y := (0,(Pi.single ch y,0))
  map_add' x y := by
    classical
    ext i j <;> simp [Pi.single_apply] <;> split_ifs <;> simp
  map_smul' a x := by
    classical
    ext i j <;> simp [Pi.single_apply] <;> split_ifs <;> simp

def prefixInsert1 (ch : Fin 3) : (Fin 22 → E) →ₗ[E] Output E where
  toFun y := (0,(0,Pi.single ch y))
  map_add' x y := by
    classical
    ext i j <;> simp [Pi.single_apply] <;> split_ifs <;> simp
  map_smul' a x := by
    classical
    ext i j <;> simp [Pi.single_apply] <;> split_ifs <;> simp

#print axioms prefixInsert0
#print axioms prefixInsert1
end PTOP.GuardModel
