import AspisPinnedArithmeticFinalFold4
import AspisPinnedArithmeticFinal05
import AspisPinnedFiniteIndexCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem FinalFold5Delta00 : (word 694554730 423791157 1102064263 1394865473 247032067 904638045 1216788301 519188800) - (word 531433293 1985754564 1743739635 1865470189 1761665691 113939317 114790011 1415867058) = (word 163121437 585520240 1505808275 1676878931 632850023 790698728 1101998290 1250805389) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1561963407) 585520240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-641675372) 1505808275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-470604716) 1676878931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1514633624) 632850023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-896678258) 1250805389 2147483647).mpr (by norm_num)
theorem FinalFold5Cell00 : (word 531433293 1985754564 1743739635 1865470189 1761665691 113939317 114790011 1415867058) + (word 639854340 1505613629 721457992 715650501 0 0 0 0) * (word 163121437 585520240 1505808275 1676878931 632850023 790698728 1101998290 1250805389) = (word 217985503 1009569086 1296893875 1538820435 2020860974 2019934230 14328514 1393782061) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3291987111592514676) 217985503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5081424000368975060) 1009569086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1862576399697613200) 1296893875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3879289919760008721) 1538820435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2676792178033842997) 2020860974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4740763948139190451) 2019934230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1287400486263706982) 14328514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3482872255219245427) 1393782061 2147483647).mpr (by norm_num)
def FinalFold5Values : Fin 1 → WideExact := ![(word 217985503 1009569086 1296893875 1538820435 2020860974 2019934230 14328514 1393782061)]
theorem FinalFold5Input00 : FinalFold4Values ⟨0,by omega⟩ = (word 531433293 1985754564 1743739635 1865470189 1761665691 113939317 114790011 1415867058) := by rfl
theorem FinalFold5Input01 : FinalFold4Values ⟨1,by omega⟩ = (word 694554730 423791157 1102064263 1394865473 247032067 904638045 1216788301 519188800) := by rfl
theorem FinalFold5Output00 : FinalFold5Values ⟨0,by omega⟩ = (word 217985503 1009569086 1296893875 1538820435 2020860974 2019934230 14328514 1393782061) := by rfl
theorem FinalFold5PointValue : AspisR1.LiteralOpeningView.eK Final05Point = (word 639854340 1505613629 721457992 715650501 0 0 0 0) := by rfl
theorem FinalFold5Index00 : FinalFold4Values ⟨0,by omega⟩ + AspisR1.LiteralOpeningView.eK Final05Point * (FinalFold4Values ⟨1,by omega⟩ - FinalFold4Values ⟨0,by omega⟩) = FinalFold5Values ⟨0,by omega⟩ := by
  rw [FinalFold5Input00,FinalFold5Input01,FinalFold5Output00,FinalFold5PointValue]
  exact fold_cell _ _ _ _ _ FinalFold5Delta00 FinalFold5Cell00
attribute [local irreducible] FinalFold4Values FinalFold5Values
def FinalFold5Predicate (j : Fin 1) : Prop := FinalFold4Values ⟨2*j.val,by omega⟩ + AspisR1.LiteralOpeningView.eK Final05Point * (FinalFold4Values ⟨2*j.val+1,by omega⟩ - FinalFold4Values ⟨2*j.val,by omega⟩) = FinalFold5Values j
theorem FinalFold5All : ∀ j, FinalFold5Predicate j := by
  intro j
  fin_cases j
  · exact FinalFold5Index00
theorem FinalFold5Stage : AspisFuture.StageD.fold (AspisR1.LiteralOpeningView.eK Final05Point)
    (finiteValues FinalFold4Values) = finiteValues FinalFold5Values := by
  exact finite_fold (K := WideExact) (n := 1) (AspisR1.LiteralOpeningView.eK Final05Point) FinalFold4Values FinalFold5Values FinalFold5All
#print axioms FinalFold5Stage
end AspisRefine.PinnedArithmetic
