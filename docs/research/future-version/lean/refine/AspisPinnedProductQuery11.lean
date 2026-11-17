import AspisPinnedProductChunk27
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry11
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
theorem ProductQuery11Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨11,by omega⟩) ⟨4,by omega⟩ = (411529672:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry11X2
theorem ProductQuery11Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨11,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode2026 := by
  rw [ProductQuery11Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (411529672:M31Exact) = (word 411529672 0 0 0 0 0 0 0) from embedded_scalar_word 411529672]
  simp only [ProductNode1968,ProductNode1969,ProductNode1970,ProductNode1971,ProductNode1972,ProductNode1973,ProductNode1974,ProductNode1975,ProductNode1976,ProductNode1977,ProductNode1978,ProductNode1979,ProductNode1980,ProductNode1981,ProductNode1982,ProductNode1983,ProductNode1984,ProductNode1985,ProductNode1986,ProductNode1987,ProductNode1988,ProductNode1989,ProductNode1990,ProductNode1991,ProductNode1992,ProductNode1993,ProductNode1994,ProductNode1995,ProductNode1996,ProductNode1997,ProductNode1998,ProductNode1999,ProductNode2000,ProductNode2001,ProductNode2002,ProductNode2003,ProductNode2004,ProductNode2005,ProductNode2006,ProductNode2007,ProductNode2008,ProductNode2009,ProductNode2010,ProductNode2011,ProductNode2012,ProductNode2013,ProductNode2014,ProductNode2015,ProductNode2021,ProductNode2022,ProductNode2023,ProductNode2024,ProductNode2025,ProductNode2026,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery11Geometry
#print axioms ProductQuery11Shape
end AspisRefine.PinnedArithmetic
