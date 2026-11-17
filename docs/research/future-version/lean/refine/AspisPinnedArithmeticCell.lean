import AspisPinnedArithmeticCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem boundaryCellProbe : word 1672760903 1453637501 797336624 228475280 319836039 1505806864 1084255547 378085413 + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 984789774 311596910 655651083 1961483256 844261772 128083469 1601503095 780112270) = word 692460866 1025350724 1668070995 1941520061 171388606 228725439 1490574524 998698746 := by
  ext <;> norm_num [word,wideU,qm31R,AspisCircleGroupOrder.P,AspisV8R15.ExactTowerBase.P]
  · exact (ZMod.intCast_eq_intCast_iff' (-10045866188588037782) 692460866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18475660146052703801) 1025350724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3323077405573603093) 1668070995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11105758581297386894) 1941520061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6027771895837551628) 171388606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9827597557945912043) 228725439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-589267956468065048) 1490574524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7564459687405565685) 998698746 2147483647).mpr (by norm_num)
#print axioms boundaryCellProbe
end AspisRefine.PinnedArithmetic
