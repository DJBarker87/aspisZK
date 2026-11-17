import AspisPinnedProductChunk18
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry00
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
theorem ProductQuery00Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨0,by omega⟩) ⟨4,by omega⟩ = (1330212365:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry00X2
theorem ProductQuery00Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨0,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode1377 := by
  rw [ProductQuery00Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (1330212365:M31Exact) = (word 1330212365 0 0 0 0 0 0 0) from embedded_scalar_word 1330212365]
  simp only [ProductNode1319,ProductNode1320,ProductNode1321,ProductNode1322,ProductNode1323,ProductNode1324,ProductNode1325,ProductNode1326,ProductNode1327,ProductNode1328,ProductNode1329,ProductNode1330,ProductNode1331,ProductNode1332,ProductNode1333,ProductNode1334,ProductNode1335,ProductNode1336,ProductNode1337,ProductNode1338,ProductNode1339,ProductNode1340,ProductNode1341,ProductNode1342,ProductNode1343,ProductNode1344,ProductNode1345,ProductNode1346,ProductNode1347,ProductNode1348,ProductNode1349,ProductNode1350,ProductNode1351,ProductNode1352,ProductNode1353,ProductNode1354,ProductNode1355,ProductNode1356,ProductNode1357,ProductNode1358,ProductNode1359,ProductNode1360,ProductNode1361,ProductNode1362,ProductNode1363,ProductNode1364,ProductNode1365,ProductNode1366,ProductNode1372,ProductNode1373,ProductNode1374,ProductNode1375,ProductNode1376,ProductNode1377,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery00Geometry
#print axioms ProductQuery00Shape
end AspisRefine.PinnedArithmetic
