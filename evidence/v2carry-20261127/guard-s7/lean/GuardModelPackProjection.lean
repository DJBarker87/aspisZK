import GuardBridgeEarlyFlatten3

/-! Pure projection before inserting the actual source producer. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.EarlyRows PTOP.GuardBridgeEarlyFlatten3

 theorem pack_initial {F : Type*} [Field F] (x : Chart F 10) : pack x 0=x.1 := rfl

#print axioms pack_initial
end PTOP.GuardModel
