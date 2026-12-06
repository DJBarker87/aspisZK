import QuickRealSatisfier
import MfFixNonzeroFee
import SatWallet

/-! Definitions for the concrete two-payment universe
`[quickSatWithdrawal, quickSatTransfer]` with `traceGuard := realModelTraceGuard`
and `guard4 := realModelGuard4`. -/

set_option autoImplicit false

noncomputable section
open Classical

namespace ManySpend.QuickSat

open Aeneas.Std
open PTOP.R2L PTOP.R2L.Inhab3 PTOP.Satisfier
open ManySpend.Multi ManySpend.MfFix ManySpend.Quick
open PTOP.AspisPrivacyCertificate50P PVSim.Causal

/-- Concrete public early guard (passes all queries). -/
def quickSatEarlyGuard : List Q4 → Bool := fun _ => true

/-- Concrete effects overriding allocators (`fun _ _ => true`, `fun _ => true`),
wallet coin law (`PTOP.Satisfier.walletMu`, `PTOP.Satisfier.walletNu`), availability
pattern (`fun _ _ => true`), `earlyGuard := quickSatEarlyGuard`, and the real model
guards `traceGuard := realModelTraceGuard`, `guard4 := realModelGuard4`. -/
def quickSatEffects (base : Compile.SourceEffects) : Compile.SourceEffects :=
  { base with
    allocateWeights := fun _ _ => true
    allocateEvaluation := fun _ => true
    data := fun t => { base.data t with available := fun _ => true }
    earlyGuard := quickSatEarlyGuard
    traceGuard := realModelTraceGuard
    guard4 := realModelGuard4
    mu := PTOP.Satisfier.walletMu
    nu := PTOP.Satisfier.walletNu }

/-- Exhibited compiled withdrawal with non-zero relayer fee (`fee_amount = 1#u32`)
and real model guards (`realModelTraceGuard`, `realModelGuard4`). -/
def quickSatWithdrawal (std : StdRows3) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 : Compile.SourceEffects) : CompiledPayment :=
  let h := withdrawal_compile_return32_nonzero_fee std andW
  let p := Classical.choose h
  let c := Classical.choose (Classical.choose_spec h)
  ⟨quickSatEffects e1, .Withdrawal p, c⟩

/-- Exhibited compiled private transfer with non-zero relayer fee (`fee_amount = 1#u32`)
and real model guards (`realModelTraceGuard`, `realModelGuard4`). -/
def quickSatTransfer (std : StdRows3) (andT : I1.StdFeeAndThenTransfer22)
    (e2 : Compile.SourceEffects) : CompiledPayment :=
  let h := transfer_compile_return32_nonzero_fee std andT
  let q := Classical.choose h
  let d := Classical.choose (Classical.choose_spec h)
  ⟨quickSatEffects e2, .PrivateTransfer q, d⟩

/-- Concrete two-element payment universe `[withdrawal, transfer]`, both with
non-zero relayer fee (`fee_amount = 1#u32`) and real model guards. -/
def quickSatRows (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) : List CompiledPayment :=
  [quickSatWithdrawal std andW e1, quickSatTransfer std andT e2]

end ManySpend.QuickSat
end
