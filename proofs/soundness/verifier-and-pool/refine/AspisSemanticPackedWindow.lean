import AspisSemanticPreweighted
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- Packing the zero-extended abstract window; the packing formula is unchanged. -/
def packedWindow (xs : List QM31Exact) (start g : Nat) : QM31Exact :=
  R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
    (fun k : Fin 4 => if start≤4*g+k.val then (xs[4*g+k.val-start]?).getD 0 else 0)

/-- The source window packing depends only on the ordered abstract input list. -/
theorem preweighted_group_window {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g : Nat) :
    preweightedGroup a start g =
      packedWindow (List.ofFn (fun j => absQM31 (arrayAt a j))) start g := by
  unfold preweightedGroup packedWindow
  congr 1
  funext k
  by_cases hl : start≤4*g+k.val
  · by_cases hh : 4*g+k.val<start+N.val
    · have hk : 4*g+k.val-start<N.val := by omega
      simp only [preweightedLane,dif_pos (show start≤4*g+k.val ∧ 4*g+k.val<start+N.val from ⟨hl,hh⟩),
        if_pos hl,List.getElem?_eq_getElem (show 4*g+k.val-start < (List.ofFn (fun j => absQM31 (arrayAt a j))).length from by simpa only [List.length_ofFn] using hk),
        List.getElem_ofFn,Option.getD_some]
    · have hk : (List.ofFn (fun j => absQM31 (arrayAt a j))).length≤4*g+k.val-start := by
        simp only [List.length_ofFn]; omega
      simp only [preweightedLane,dif_neg (by omega : ¬(start≤4*g+k.val ∧ 4*g+k.val<start+N.val)),
        if_pos hl,List.getElem?_eq_none hk,Option.getD_none,absQM31_zero]
  · simp only [preweightedLane,dif_neg (by omega : ¬(start≤4*g+k.val ∧ 4*g+k.val<start+N.val)),
      if_neg hl,absQM31_zero]

#print axioms preweighted_group_window
end AspisRefine.Semantic
