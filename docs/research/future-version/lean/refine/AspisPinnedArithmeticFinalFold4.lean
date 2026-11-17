import AspisPinnedArithmeticFinalFold3
import AspisPinnedArithmeticFinal04
import AspisPinnedFiniteIndexCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem FinalFold4Delta00 : (word 616318583 1850552076 1826326373 1485636641 1236377259 1834914958 1528642095 1193833577) - (word 1396627609 1925526297 1330415630 457830393 1294613849 1185872603 384672707 1450558343) = (word 1367174621 2072509426 495910743 1027806248 2089247057 649042355 1143969388 1890758881) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-780309026) 1367174621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-74974221) 2072509426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-58236590) 2089247057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-256724766) 1890758881 2147483647).mpr (by norm_num)
theorem FinalFold4Cell00 : (word 1396627609 1925526297 1330415630 457830393 1294613849 1185872603 384672707 1450558343) + (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) * (word 1367174621 2072509426 495910743 1027806248 2089247057 649042355 1143969388 1890758881) = (word 531433293 1985754564 1743739635 1865470189 1761665691 113939317 114790011 1415867058) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1920147576590925978) 531433293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6713648653388799489) 1985754564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-601476806622504220) 1743739635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5863772520975447256) 1865470189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2556237709832877077) 1761665691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8111666338279569494) 113939317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2584893198771472676) 114790011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6698191265243785154) 1415867058 2147483647).mpr (by norm_num)
theorem FinalFold4Delta01 : (word 1339064553 221846801 238479896 2135887905 288212156 1908903542 195618057 913254120) - (word 739713916 867229283 863756847 317729439 1780274403 439019097 1231206097 136516671) = (word 599350637 1502101165 1522206696 1818158466 655421400 1469884445 1111895607 776737449) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-645382482) 1502101165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-625276951) 1522206696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1492062247) 655421400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1035588040) 1111895607 2147483647).mpr (by norm_num)
theorem FinalFold4Cell01 : (word 739713916 867229283 863756847 317729439 1780274403 439019097 1231206097 136516671) + (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) * (word 599350637 1502101165 1522206696 1818158466 655421400 1469884445 1111895607 776737449) = (word 694554730 423791157 1102064263 1394865473 247032067 904638045 1216788301 519188800) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4546149255675091522) 694554730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10054607337205809663) 423791157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (437600124752549002) 1102064263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5938413021940481764) 1394865473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1172127513082470262) 247032067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7400791463128327452) 904638045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (361156261154163684) 1216788301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4182826868851436415) 519188800 2147483647).mpr (by norm_num)
def FinalFold4Values : Fin 2 → WideExact := ![(word 531433293 1985754564 1743739635 1865470189 1761665691 113939317 114790011 1415867058),(word 694554730 423791157 1102064263 1394865473 247032067 904638045 1216788301 519188800)]
theorem FinalFold4Input00 : FinalFold3Values ⟨0,by omega⟩ = (word 1396627609 1925526297 1330415630 457830393 1294613849 1185872603 384672707 1450558343) := by rfl
theorem FinalFold4Input01 : FinalFold3Values ⟨1,by omega⟩ = (word 616318583 1850552076 1826326373 1485636641 1236377259 1834914958 1528642095 1193833577) := by rfl
theorem FinalFold4Input02 : FinalFold3Values ⟨2,by omega⟩ = (word 739713916 867229283 863756847 317729439 1780274403 439019097 1231206097 136516671) := by rfl
theorem FinalFold4Input03 : FinalFold3Values ⟨3,by omega⟩ = (word 1339064553 221846801 238479896 2135887905 288212156 1908903542 195618057 913254120) := by rfl
theorem FinalFold4Output00 : FinalFold4Values ⟨0,by omega⟩ = (word 531433293 1985754564 1743739635 1865470189 1761665691 113939317 114790011 1415867058) := by rfl
theorem FinalFold4Output01 : FinalFold4Values ⟨1,by omega⟩ = (word 694554730 423791157 1102064263 1394865473 247032067 904638045 1216788301 519188800) := by rfl
theorem FinalFold4PointValue : AspisR1.LiteralOpeningView.eK Final04Point = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) := by rfl
theorem FinalFold4Index00 : FinalFold3Values ⟨0,by omega⟩ + AspisR1.LiteralOpeningView.eK Final04Point * (FinalFold3Values ⟨1,by omega⟩ - FinalFold3Values ⟨0,by omega⟩) = FinalFold4Values ⟨0,by omega⟩ := by
  rw [FinalFold4Input00,FinalFold4Input01,FinalFold4Output00,FinalFold4PointValue]
  exact fold_cell _ _ _ _ _ FinalFold4Delta00 FinalFold4Cell00
theorem FinalFold4Index01 : FinalFold3Values ⟨2,by omega⟩ + AspisR1.LiteralOpeningView.eK Final04Point * (FinalFold3Values ⟨3,by omega⟩ - FinalFold3Values ⟨2,by omega⟩) = FinalFold4Values ⟨1,by omega⟩ := by
  rw [FinalFold4Input02,FinalFold4Input03,FinalFold4Output01,FinalFold4PointValue]
  exact fold_cell _ _ _ _ _ FinalFold4Delta01 FinalFold4Cell01
attribute [local irreducible] FinalFold3Values FinalFold4Values
def FinalFold4Predicate (j : Fin 2) : Prop := FinalFold3Values ⟨2*j.val,by omega⟩ + AspisR1.LiteralOpeningView.eK Final04Point * (FinalFold3Values ⟨2*j.val+1,by omega⟩ - FinalFold3Values ⟨2*j.val,by omega⟩) = FinalFold4Values j
theorem FinalFold4All : ∀ j, FinalFold4Predicate j := by
  intro j
  fin_cases j
  · exact FinalFold4Index00
  · exact FinalFold4Index01
theorem FinalFold4Stage : AspisFuture.StageD.fold (AspisR1.LiteralOpeningView.eK Final04Point)
    (finiteValues FinalFold3Values) = finiteValues FinalFold4Values := by
  exact finite_fold (K := WideExact) (n := 2) (AspisR1.LiteralOpeningView.eK Final04Point) FinalFold3Values FinalFold4Values FinalFold4All
#print axioms FinalFold4Stage
end AspisRefine.PinnedArithmetic
