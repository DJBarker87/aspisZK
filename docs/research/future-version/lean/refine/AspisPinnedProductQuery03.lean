import AspisPinnedProductChunk20
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry03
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
theorem ProductQuery03Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨3,by omega⟩) ⟨4,by omega⟩ = (922062500:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry03X2
theorem ProductQuery03Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨3,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode1554 := by
  rw [ProductQuery03Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (922062500:M31Exact) = (word 922062500 0 0 0 0 0 0 0) from embedded_scalar_word 922062500]
  simp only [ProductNode1496,ProductNode1497,ProductNode1498,ProductNode1499,ProductNode1500,ProductNode1501,ProductNode1502,ProductNode1503,ProductNode1504,ProductNode1505,ProductNode1506,ProductNode1507,ProductNode1508,ProductNode1509,ProductNode1510,ProductNode1511,ProductNode1512,ProductNode1513,ProductNode1514,ProductNode1515,ProductNode1516,ProductNode1517,ProductNode1518,ProductNode1519,ProductNode1520,ProductNode1521,ProductNode1522,ProductNode1523,ProductNode1524,ProductNode1525,ProductNode1526,ProductNode1527,ProductNode1528,ProductNode1529,ProductNode1530,ProductNode1531,ProductNode1532,ProductNode1533,ProductNode1534,ProductNode1535,ProductNode1536,ProductNode1537,ProductNode1538,ProductNode1539,ProductNode1540,ProductNode1541,ProductNode1542,ProductNode1543,ProductNode1549,ProductNode1550,ProductNode1551,ProductNode1552,ProductNode1553,ProductNode1554,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery03Geometry
#print axioms ProductQuery03Shape
end AspisRefine.PinnedArithmetic
