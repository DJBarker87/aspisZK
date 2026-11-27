import AspisSemanticWindowAlgebra
set_option autoImplicit false
namespace AspisRefine.Semantic
open AspisV8R15.ExactTowerBase

private theorem windowAt_bounded (xs : List QM31Exact) (start i : Nat) :
    windowAt xs start i =
      if start ≤ i ∧ i < start+xs.length then (xs[i-start]?).getD 0 else 0 := by
  by_cases h : start ≤ i ∧ i < start+xs.length
  · simp only [windowAt,if_pos h.1,if_pos h]
  · rw [if_neg h,windowAt_outside xs start i (by omega)]

/-- Disjoint source-family windows, with the occupancy overlay at scalar zero.
All family values remain symbolic; only their fixed lengths are used. -/
theorem scalarLaneAt_windows (pub : R0P.Public QM31Exact) (o : R0P.Openings QM31Exact)
    (sel : R0P.Sel QM31Exact) (i : Nat) :
    R0P.SemSource.scalarLaneAt pub o sel i =
      (((((windowAt (R0P.scheduleFamily.residuals pub o sel) 0 i +
        windowAt (R0P.pathFamily.residuals pub o sel) 32 i) +
        windowAt (R0P.valueFamily.residuals pub o sel) 49 i) +
        windowAt (R0P.occupancyFamily.residuals pub o sel) 0 i) +
        windowAt (R0P.digestFamily.residuals pub o sel) 84 i) +
        windowAt (R0P.assetFamily.residuals pub o sel) 92 i) := by
  have ls : (R0P.scheduleFamily.residuals pub o sel).length=32 := by
    simp only [R0P.scheduleFamily,List.length_append,List.length_ofFn]
  have lp : (R0P.pathFamily.residuals pub o sel).length=17 := by
    simp only [R0P.pathFamily,R0P.pathLanes,List.length_append,List.length_cons,
      List.length_nil,List.length_ofFn]
  have lv : (R0P.valueFamily.residuals pub o sel).length=35 := by
    simp only [R0P.valueFamily,R0P.valueRange,List.length_append,List.length_map,
      List.length_cons,List.length_nil,List.length_ofFn]
  have lo : (R0P.occupancyFamily.residuals pub o sel).length=12 := by
    simp only [R0P.occupancyFamily,R0P.occupancyLanesLiteral,List.length_append,
      List.length_cons,List.length_nil,List.length_ofFn]
  have ld : (R0P.digestFamily.residuals pub o sel).length=8 := by
    simp only [R0P.digestFamily,List.length_ofFn]
  have la : (R0P.assetFamily.residuals pub o sel).length=2 := by
    simp only [R0P.assetFamily,R0P.assetScalarLanes,List.length_cons,List.length_nil]
  simp only [windowAt_bounded,ls,lp,lv,lo,ld,la,Nat.zero_add,Nat.sub_zero,
    Nat.zero_le,true_and,R0P.SemSource.scalarLaneAt,List.getD_eq_getElem?_getD]
  split_ifs <;> first | omega | ring

/-- Four-coordinate packing of the six model family windows. -/
theorem scalarLaneAt_packed_windows (pub : R0P.Public QM31Exact)
    (o : R0P.Openings QM31Exact) (sel : R0P.Sel QM31Exact) (g : Nat) :
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k => R0P.SemSource.scalarLaneAt pub o sel (4*g+k.val)) =
      (((((packedWindow (R0P.scheduleFamily.residuals pub o sel) 0 g +
        packedWindow (R0P.pathFamily.residuals pub o sel) 32 g) +
        packedWindow (R0P.valueFamily.residuals pub o sel) 49 g) +
        packedWindow (R0P.occupancyFamily.residuals pub o sel) 0 g) +
        packedWindow (R0P.digestFamily.residuals pub o sel) 84 g) +
        packedWindow (R0P.assetFamily.residuals pub o sel) 92 g) := by
  simp only [R0P.poseidonPackingFormula,scalarLaneAt_windows,packedWindow,windowAt]
  ring

#print axioms scalarLaneAt_windows
#print axioms scalarLaneAt_packed_windows
end AspisRefine.Semantic
