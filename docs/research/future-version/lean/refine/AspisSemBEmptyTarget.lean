import AspisSemBEmptyRoot
import AspisSemanticModelInputs
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- The model's tweak-before-lift target agrees with field addition in the
actual characteristic. The model definition is retained unchanged. -/
theorem semB_empty_target (level : Fin 20) (lane : Fin 8) :
    (R0P.emptyRootRightTarget level lane : QM31Exact)=
      if lane.val=7 then (R0P.emptyRootsNat level.castSucc lane : QM31Exact)+
        (aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val : QM31Exact)
      else (R0P.emptyRootsNat level.castSucc lane : QM31Exact) := by
  have hp : (2147483647 : QM31Exact)=0 := by
    change (⟨⟨(P : M31Exact),0⟩,0⟩ : QM31Exact)=0
    rw [ZMod.natCast_self]
    rfl
  have ht : aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val=1095962629 := by
    unfold aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
    decide
  unfold R0P.emptyRootRightTarget
  by_cases h : lane.val=7
  · rw [if_pos (by omega),if_pos h,ht]
    dsimp only
    split_ifs with hs
    · rw [Nat.cast_sub hs,Nat.cast_add]
      norm_num only at hp ⊢
      rw [hp,sub_zero]
    · rw [Nat.cast_add]
  · rw [if_neg (by omega),if_neg h]

#check semB_empty_target
#print axioms semB_empty_target
end AspisRefine.Semantic
