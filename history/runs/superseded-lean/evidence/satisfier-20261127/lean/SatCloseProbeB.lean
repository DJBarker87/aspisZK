import SatCloseBank

/-! Diagnostic B: the first two cell-read checks of SatCloseProbe without the
SelectorBoundary5 and PathLayout imports. -/
namespace PTOP.Satisfier.Close
set_option autoImplicit false
set_option maxRecDepth 8192

theorem probeB_cons : (PTOP.Satisfier.Payment.columns.getD 0 []).getD 1014 0 =
    (PTOP.Satisfier.Payment.columns.getD 1 []).getD 1014 0 + (PTOP.Satisfier.Payment.columns.getD 2 []).getD 1014 0 := by
  decide +kernel
#print axioms probeB_cons
end PTOP.Satisfier.Close
