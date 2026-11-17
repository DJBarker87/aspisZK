import AspisPinnedProductChunk28
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry13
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
theorem ProductQuery13Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨13,by omega⟩) ⟨4,by omega⟩ = (1811256795:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry13X2
theorem ProductQuery13Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨13,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode2144 := by
  rw [ProductQuery13Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (1811256795:M31Exact) = (word 1811256795 0 0 0 0 0 0 0) from embedded_scalar_word 1811256795]
  simp only [ProductNode2086,ProductNode2087,ProductNode2088,ProductNode2089,ProductNode2090,ProductNode2091,ProductNode2092,ProductNode2093,ProductNode2094,ProductNode2095,ProductNode2096,ProductNode2097,ProductNode2098,ProductNode2099,ProductNode2100,ProductNode2101,ProductNode2102,ProductNode2103,ProductNode2104,ProductNode2105,ProductNode2106,ProductNode2107,ProductNode2108,ProductNode2109,ProductNode2110,ProductNode2111,ProductNode2112,ProductNode2113,ProductNode2114,ProductNode2115,ProductNode2116,ProductNode2117,ProductNode2118,ProductNode2119,ProductNode2120,ProductNode2121,ProductNode2122,ProductNode2123,ProductNode2124,ProductNode2125,ProductNode2126,ProductNode2127,ProductNode2128,ProductNode2129,ProductNode2130,ProductNode2131,ProductNode2132,ProductNode2133,ProductNode2139,ProductNode2140,ProductNode2141,ProductNode2142,ProductNode2143,ProductNode2144,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery13Geometry
#print axioms ProductQuery13Shape
end AspisRefine.PinnedArithmetic
