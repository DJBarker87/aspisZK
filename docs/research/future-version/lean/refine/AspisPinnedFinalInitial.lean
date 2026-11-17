import AspisPinnedFinalRecurrence
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
def FinalClaimS : WideExact := (word 149951500 1321914638 1109319662 422316811 1795720419 1869042891 116431366 1991879817)
def FinalRhs2 : WideExact := (word 1151200365 961482142 1434184190 963563793 7981083 1119608418 321284348 25805835)
def FinalLambda : QM31Exact := (word 356716354 962810520 1308806584 1791687946 0 0 0 0).re
def FinalInitial : WideExact := (word 1573597286 1167236022 601268623 990269110 755831332 1545163578 767428056 739944015)
theorem FinalInitialCell : (word 149951500 1321914638 1109319662 422316811 1795720419 1869042891 116431366 1991879817) + (word 356716354 962810520 1308806584 1791687946 0 0 0 0) * (word 1151200365 961482142 1434184190 963563793 7981083 1119608418 321284348 25805835) = (word 1573597286 1167236022 601268623 990269110 755831332 1545163578 767428056 739944015) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4044474131141564418) 1573597286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9263486628821046192) 1167236022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-632109747161396610) 601268623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5045552564506689551) 990269110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-936013785825027763) 755831332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2000162252419060041) 1545163578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1905781960876004598) 767428056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1798191794718095997) 739944015 2147483647).mpr (by norm_num)
theorem FinalInitialValue : FinalClaimS + AspisR1.LiteralOpeningView.eK FinalLambda * FinalRhs2 = FinalInitial := by
  exact FinalInitialCell
#print axioms FinalInitialValue
end AspisRefine.PinnedArithmetic
