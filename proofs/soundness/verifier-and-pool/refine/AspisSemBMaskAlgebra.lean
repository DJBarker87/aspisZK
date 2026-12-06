import AspisSemBMaskHigh
import AspisSemBMaskLow
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open scoped BigOperators
attribute [local irreducible] semBMaskGroup semBMaskLowValue

theorem semB_fold_add {α : Type} (xs : List α) (f : α → QM31Exact) (acc : QM31Exact) :
    xs.foldl (fun a x => a+f x) acc=acc+(xs.map f).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,add_assoc]

theorem semB_mask_nonzero (g : Fin 7) : semBMaskNat g≠0 := by
  fin_cases g <;> decide

/-- Grouping is a symbolic finite-sum permutation; field values are arbitrary. -/
theorem semB_mask_basis_model (s : Selectors) :
    (∑ g : Fin 7, semBMaskHighSum s 0 g*semBMaskLowValue (absSelectors s).low g)=
      R0P.copyActiveLiteral (absSelectors s) := by
  have active : R0P.copyActiveLiteral (absSelectors s)=
      ∑ b : Fin 64, absQM31 (arrayAt s.high b)*semBMaskLowValue (absSelectors s).low (semBMaskGroup b) := by
    unfold R0P.copyActiveLiteral
    have hf : (fun (sum : QM31Exact) (block : Fin 64) =>
        if R0P.copyActiveRowMasks block≠0 then
          sum+(absSelectors s).high block*R0P.copySelectorMaskSum16 (absSelectors s).low (R0P.copyActiveRowMasks block)
        else sum)=
      (fun sum block => sum+absQM31 (arrayAt s.high block)*semBMaskLowValue (absSelectors s).low (semBMaskGroup block)) := by
      funext sum block
      rw [(semB_mask_registry block).2,if_pos (semB_mask_nonzero _),semB_mask_low_model]
      rfl
    rw [hf]
    have eq := semB_fold_add (List.ofFn (fun b : Fin 64 => b))
      (fun b => absQM31 (arrayAt s.high b)*semBMaskLowValue (absSelectors s).low (semBMaskGroup b)) (0 : QM31Exact)
    convert (by simpa only [zero_add,List.map_ofFn,List.sum_ofFn,Function.comp_def] using eq) using 1 <;> rfl
  rw [active]
  simp only [semBMaskHighSum,List.drop_zero,List.finRange,List.map_ofFn,List.sum_ofFn]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro block hb
  simp

#check semB_fold_add
#check semB_mask_nonzero
#check semB_mask_basis_model
#print axioms semB_fold_add
#print axioms semB_mask_nonzero
#print axioms semB_mask_basis_model
end AspisRefine.Semantic
