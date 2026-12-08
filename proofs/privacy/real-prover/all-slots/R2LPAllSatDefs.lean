import R2LRepairHelperModel
import QuickRealSatisfier
import MfFixNonzeroFee
import SatWallet

/-! Concrete two-payment universe `[allSlotsSatWithdrawal, allSlotsSatTransfer]`
with FIXED `earlyGuard := realModelEarlyGuard`, `traceGuard := realModelTraceGuard`,
and `guard4 := realModelGuard4`. -/

set_option autoImplicit false

noncomputable section
open Classical

namespace ManySpend.Quick.AllSlots

open Aeneas.Std
open PTOP.R2L PTOP.R2L.Inhab3 PTOP.R2L.Repair PTOP.Satisfier
open ManySpend.Multi ManySpend.MfFix ManySpend.Quick
open PTOP.AspisPrivacyCertificate50P PVSim.Causal

/-- Concrete effects overriding allocators (`fun _ _ => true`, `fun _ => true`),
wallet coin law (`PTOP.Satisfier.walletMu`, `PTOP.Satisfier.walletNu`), availability
pattern (`fun _ _ => true`), and the fixed real model guards:
`earlyGuard := realModelEarlyGuard`, `traceGuard := realModelTraceGuard`,
`guard4 := realModelGuard4`. -/
def allSlotsSatEffects (base : Compile.SourceEffects) : Compile.SourceEffects :=
  { base with
    allocateWeights := fun _ _ => true
    allocateEvaluation := fun _ => true
    data := fun t => { base.data t with available := fun _ => true }
    earlyGuard := realModelEarlyGuard
    traceGuard := realModelTraceGuard
    guard4 := realModelGuard4
    mu := PTOP.Satisfier.walletMu
    nu := PTOP.Satisfier.walletNu }

/-- Exhibited compiled withdrawal with non-zero relayer fee (`fee_amount = 1#u32`)
and fixed real model guards (`realModelEarlyGuard`, `realModelTraceGuard`, `realModelGuard4`). -/
def allSlotsSatWithdrawal (std : StdRows3)
    (e1 : Compile.SourceEffects) : CompiledPayment :=
  let h := withdrawal_compile_return32_nonzero_fee std
  let p := Classical.choose h
  let c := Classical.choose (Classical.choose_spec h)
  ⟨allSlotsSatEffects e1, .Withdrawal p, c⟩

/-- Exhibited compiled private transfer with non-zero relayer fee (`fee_amount = 1#u32`)
and fixed real model guards (`realModelEarlyGuard`, `realModelTraceGuard`, `realModelGuard4`). -/
def allSlotsSatTransfer (std : StdRows3)
    (e2 : Compile.SourceEffects) : CompiledPayment :=
  let h := transfer_compile_return32_nonzero_fee std
  let q := Classical.choose h
  let d := Classical.choose (Classical.choose_spec h)
  ⟨allSlotsSatEffects e2, .PrivateTransfer q, d⟩

/-- Concrete two-element payment universe `[withdrawal, transfer]`, both with
non-zero relayer fee (`fee_amount = 1#u32`) and fixed real model guards. -/
def allSlotsSatRows (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) : List CompiledPayment :=
  [allSlotsSatWithdrawal std e1, allSlotsSatTransfer std e2]

end ManySpend.Quick.AllSlots
end
