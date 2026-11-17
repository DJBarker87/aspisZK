import AspisPinnedProductFiniteValues
import AspisPinnedProductParameters
import AspisPinnedProductReader
import AspisPinnedProductShape
import AspisPinnedProductChunk17
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local irreducible] AspisR1.RoundPairing.quarter Inv.inv
attribute [local irreducible] HAdd.hAdd HSub.hSub HMul.hMul HPow.hPow HDiv.hDiv Neg.neg
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase AspisR1 AspisFuture.StageD
open AspisRefine.Pinned
open AspisWeightsModel AspisWeightsFactors AspisWeightsComponents AspisWeightsInactive AspisWeightsLibra
open scoped BigOperators
attribute [local irreducible] word TerminalChallenges Opening0Point Opening1Point PinnedKappa
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
theorem ProductCircle0Coordinates :
    (R0P.SemSource.circleSampleParameter0 ProductParameter0.re).val = (ProductNode1109,ProductNode1111) := by
  rw [R0P.SemSource.circleSampleParameter0,product_circle_coordinates _ _ ProductParameter0Outside]
  rw [product_map_circle,ProductParameter0Embedded]
  simp only [ProductNode1103,ProductNode1104,ProductNode1105,ProductNode1106,ProductNode1107,ProductNode1108,ProductNode1109,ProductNode1110,ProductNode1111,div_eq_mul_inv,product_word_zero,product_word_one,pow_zero,pow_one,zero_add,add_zero,one_mul,mul_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,Fin.val_ofNat,product_fin2_val00,product_fin2_val01,product_fin4_val00,product_fin4_val01,product_fin4_val02,product_fin4_val03,product_fin5_val00,product_fin5_val01,product_fin5_val02,product_fin5_val03,product_fin5_val04,product_fin7_val00,product_fin7_val01,product_fin7_val02,product_fin7_val03,product_fin7_val04,product_fin7_val05,product_fin7_val06,product_fin10_val00,product_fin10_val01,product_fin10_val02,product_fin10_val03,product_fin10_val04,product_fin10_val05,product_fin10_val06,product_fin10_val07,product_fin10_val08,product_fin10_val09,product_fin22_val00,product_fin22_val01,product_fin22_val02,product_fin22_val03,product_fin22_val04,product_fin22_val05,product_fin22_val06,product_fin22_val07,product_fin22_val08,product_fin22_val09,product_fin22_val10,product_fin22_val11,product_fin22_val12,product_fin22_val13,product_fin22_val14,product_fin22_val15,product_fin22_val16,product_fin22_val17,product_fin22_val18,product_fin22_val19,product_fin22_val20,product_fin22_val21,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductCircle0Coordinates
theorem ProductCircle1Coordinates :
    (R0P.SemSource.circleSampleParameter1 ProductParameter1.re).val = (ProductNode1209,ProductNode1211) := by
  rw [R0P.SemSource.circleSampleParameter1,product_circle_coordinates _ _ ProductParameter1Outside]
  rw [product_map_circle,ProductParameter1Embedded]
  simp only [ProductNode1203,ProductNode1204,ProductNode1205,ProductNode1206,ProductNode1207,ProductNode1208,ProductNode1209,ProductNode1210,ProductNode1211,div_eq_mul_inv,product_word_zero,product_word_one,pow_zero,pow_one,zero_add,add_zero,one_mul,mul_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,Fin.val_ofNat,product_fin2_val00,product_fin2_val01,product_fin4_val00,product_fin4_val01,product_fin4_val02,product_fin4_val03,product_fin5_val00,product_fin5_val01,product_fin5_val02,product_fin5_val03,product_fin5_val04,product_fin7_val00,product_fin7_val01,product_fin7_val02,product_fin7_val03,product_fin7_val04,product_fin7_val05,product_fin7_val06,product_fin10_val00,product_fin10_val01,product_fin10_val02,product_fin10_val03,product_fin10_val04,product_fin10_val05,product_fin10_val06,product_fin10_val07,product_fin10_val08,product_fin10_val09,product_fin22_val00,product_fin22_val01,product_fin22_val02,product_fin22_val03,product_fin22_val04,product_fin22_val05,product_fin22_val06,product_fin22_val07,product_fin22_val08,product_fin22_val09,product_fin22_val10,product_fin22_val11,product_fin22_val12,product_fin22_val13,product_fin22_val14,product_fin22_val15,product_fin22_val16,product_fin22_val17,product_fin22_val18,product_fin22_val19,product_fin22_val20,product_fin22_val21,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductCircle1Coordinates
theorem pinned_product_circles_of_recorded
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (hrecord : RecordedAgreement H)
    (view : LiteralOpeningView.View)
    (hv : LiteralOpeningView.read (pinnedReadRows D E H) = some view) :
    (view.circlePoints 0).val = (ProductNode1109,ProductNode1111) ∧
    (view.circlePoints 1).val = (ProductNode1209,ProductNode1211) := by
  obtain ⟨h25,h26,hz⟩ := product_read_circles _ view hv
  have a25 := ordinary25_of_recorded D E H hrecord
  have a26 := ordinary26_of_recorded D E H hrecord
  rw [pinned_read_rows_ordinary D E H 25 (by omega),a25] at h25
  rw [pinned_read_rows_ordinary D E H 26 (by omega),a26] at h26
  have hp0 : SelectedChallengeMap.rhoOf view.challenge25 = ProductParameter0.re := by
    rw [← Option.some.inj h25,(SelectedChallengeMap.circle_parameter_rows _).1,ProductParameter0Sample]
  have hp1 : SelectedChallengeMap.rhoOf view.challenge26 = ProductParameter1.re := by
    rw [← Option.some.inj h26,(SelectedChallengeMap.circle_parameter_rows _).2,ProductParameter1Sample]
  constructor
  · rw [hz]
    change (R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf view.challenge25)).val = _
    rw [hp0]
    exact ProductCircle0Coordinates
  · rw [hz]
    change (R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf view.challenge26)).val = _
    rw [hp1]
    exact ProductCircle1Coordinates
#print axioms pinned_product_circles_of_recorded
end AspisRefine.PinnedArithmetic
