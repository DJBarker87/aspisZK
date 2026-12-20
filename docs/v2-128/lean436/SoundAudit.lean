import Sound.Model
import Sound.FreshCampaign
import P4.Exact
import P4.Schedule
import P5.Extract
import P6.CopyReader
import P6.Win
import P7.Spend
import P8.Interactive
import P8.ReaderGap
import P9.Binding
import P9.Wire
import P10.Sequential

/-! Combined soundness audit on Lean 4.36.0-rc2 + Mathlib `9d581dff`. -/

#print axioms V2.Sound.Record.bound
#print axioms V2.Sound.IOP.guarantee
#print axioms V2.Sound.IOP.registered_bound
#print axioms V2.Sound.IOP.exact_fields
#print axioms V2.Sound.Concrete.exact_registered
#print axioms V2.Sound.fresh_campaign
#print axioms V2.Sound.RO.scheduled
#print axioms V2.Dense.extract_solution
#print axioms V2.Sound.RO.Metered.transform
#print axioms V2.Sound.IOP.Payment.spend
#print axioms V2.Sound.IOP.Payment.interactive
#print axioms V2.Sound.RO.Exchange.Strict.incompatible
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.boundBody
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.byteOracle
#print axioms V2.Sound.RO.Exchange.Strict.Run.Online.checked
#print axioms V2.Sound.RO.Exchange.Strict.Run.Online.byteOracle
