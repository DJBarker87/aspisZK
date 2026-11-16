import AspisSemBArrayCells
import AspisSemanticSelectorModel
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- Group indices for the actual sixty-four frozen active-row masks. -/
def semBMaskGroup : Fin 64 → Fin 7 :=
  ![0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,2,3,1,4,3,1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,5,5,5,5,5,5,6]

def semBMaskNat : Fin 7 → Nat := ![6144,6145,4097,2048,2049,26214,1749]

/-- Literal source mask dispatch. -/
def semBMaskDispatch (mask : U16) : Result Usize :=
  match mask with
  | 6144#uscalar => .ok 0#usize
  | 6145#uscalar => .ok 1#usize
  | 4097#uscalar => .ok 2#usize
  | 2048#uscalar => .ok 3#usize
  | 2049#uscalar => .ok 4#usize
  | 26214#uscalar => .ok 5#usize
  | 1749#uscalar => .ok 6#usize
  | _ => .fail .panic

/-- Every source mask reaches a valid dispatch branch and agrees with the
unchanged model's mask. This evaluates only literal registry cells. -/
theorem semB_mask_registry (block : Fin 64) :
    semBMaskDispatch (arrayAt constants.ACTIVE_ROW_MASKS ⟨block.val,by have := block.isLt; scalar_tac⟩)=
      .ok (Usize.ofNat (semBMaskGroup block).val (by have := (semBMaskGroup block).isLt; scalar_tac)) ∧
    R0P.copyActiveRowMasks block=semBMaskNat (semBMaskGroup block) := by
  fin_cases block <;> constructor
  all_goals first
    | rfl
    | (simp [semBMaskDispatch,semBMaskGroup,constants.ACTIVE_ROW_MASKS,arrayAt,
        Array.make,Array.from_val])
  all_goals (apply congrArg Result.ok; apply UScalar.val_eq_imp; scalar_tac)

#check semB_mask_registry
#print axioms semB_mask_registry
end AspisRefine.Semantic
