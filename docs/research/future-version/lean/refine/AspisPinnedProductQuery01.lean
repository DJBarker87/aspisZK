import AspisPinnedProductChunk19
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry01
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
theorem ProductQuery01Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨1,by omega⟩) ⟨4,by omega⟩ = (1715299288:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry01X2
theorem ProductQuery01Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨1,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode1436 := by
  rw [ProductQuery01Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (1715299288:M31Exact) = (word 1715299288 0 0 0 0 0 0 0) from embedded_scalar_word 1715299288]
  simp only [ProductNode1378,ProductNode1379,ProductNode1380,ProductNode1381,ProductNode1382,ProductNode1383,ProductNode1384,ProductNode1385,ProductNode1386,ProductNode1387,ProductNode1388,ProductNode1389,ProductNode1390,ProductNode1391,ProductNode1392,ProductNode1393,ProductNode1394,ProductNode1395,ProductNode1396,ProductNode1397,ProductNode1398,ProductNode1399,ProductNode1400,ProductNode1401,ProductNode1402,ProductNode1403,ProductNode1404,ProductNode1405,ProductNode1406,ProductNode1407,ProductNode1408,ProductNode1409,ProductNode1410,ProductNode1411,ProductNode1412,ProductNode1413,ProductNode1414,ProductNode1415,ProductNode1416,ProductNode1417,ProductNode1418,ProductNode1419,ProductNode1420,ProductNode1421,ProductNode1422,ProductNode1423,ProductNode1424,ProductNode1425,ProductNode1431,ProductNode1432,ProductNode1433,ProductNode1434,ProductNode1435,ProductNode1436,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery01Geometry
#print axioms ProductQuery01Shape
end AspisRefine.PinnedArithmetic
