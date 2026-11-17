import AspisPinnedProductChunk27
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry12
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase AspisR1 AspisFuture.StageD
open AspisRefine.Pinned
open AspisWeightsModel AspisWeightsFactors AspisWeightsComponents AspisWeightsInactive AspisWeightsLibra
open scoped BigOperators
attribute [local irreducible] word TerminalChallenges Opening0Point Opening1Point PinnedKappa
attribute [local irreducible] AspisV5FriReleasedLineGeometry.storedLine17X AspisRefine.modelGeometry
theorem ProductQuery12Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨12,by omega⟩) ⟨4,by omega⟩ = (1704229874:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry12X2
theorem ProductQuery12Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨12,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode2085 := by
  rw [ProductQuery12Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (1704229874:M31Exact) = (word 1704229874 0 0 0 0 0 0 0) from embedded_scalar_word 1704229874]
  simp only [ProductNode2027,ProductNode2028,ProductNode2029,ProductNode2030,ProductNode2031,ProductNode2032,ProductNode2033,ProductNode2034,ProductNode2035,ProductNode2036,ProductNode2037,ProductNode2038,ProductNode2039,ProductNode2040,ProductNode2041,ProductNode2042,ProductNode2043,ProductNode2044,ProductNode2045,ProductNode2046,ProductNode2047,ProductNode2048,ProductNode2049,ProductNode2050,ProductNode2051,ProductNode2052,ProductNode2053,ProductNode2054,ProductNode2055,ProductNode2056,ProductNode2057,ProductNode2058,ProductNode2059,ProductNode2060,ProductNode2061,ProductNode2062,ProductNode2063,ProductNode2064,ProductNode2065,ProductNode2066,ProductNode2067,ProductNode2068,ProductNode2069,ProductNode2070,ProductNode2071,ProductNode2072,ProductNode2073,ProductNode2074,ProductNode2080,ProductNode2081,ProductNode2082,ProductNode2083,ProductNode2084,ProductNode2085,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery12Geometry
#print axioms ProductQuery12Shape
end AspisRefine.PinnedArithmetic
