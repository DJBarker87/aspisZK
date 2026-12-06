import MultiCompiled
import R2LInhab3Final
import SatAllocation
import SatWallet

/-! Concrete two-payment universe `[withdrawal, transfer]` with concrete effects
(`SatAllocation`, `SatWallet`, availability `fun _ _ => true`) and the direct
derivation of `I2.StdArrayMapIdentityM31` from `StdRows3`. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.MsFinal2

open Aeneas Aeneas.Std Result
open PTOP.R2L PTOP.R2L.Inhab2 PTOP.R2L.Inhab3 PTOP.Satisfier
open ManySpend.Multi

/-- Direct derivation of `I2.StdArrayMapIdentityM31` from `StdRows3`
(identical to `Audit15JointModel.stdRows3_implies_mapRow`, without importing the
full joint model). -/
theorem stdRows3_mapRow (std : StdRows3) : I2.StdArrayMapIdentityM31 := by
  intro input output hout
  have hself := digest_eq_ok_self std.amap input
  have heq : output = input := Result.ok_injective (hout.symm.trans hself)
  rw [heq]

/-- Concrete effects overriding allocators (`SatAllocation`), wallet coin law
(`SatWallet`), and availability pattern (`fun _ _ => true`). -/
def concreteEffects (base : Compile.SourceEffects) : Compile.SourceEffects :=
  { base with
    allocateWeights := PTOP.Satisfier.allocateWeights
    allocateEvaluation := PTOP.Satisfier.allocateEvaluation
    data := fun t => { base.data t with available := fun _ => true }
    mu := PTOP.Satisfier.walletMu
    nu := PTOP.Satisfier.walletNu }

/-- Exhibited compiled withdrawal from `StdRows3` + `StdFeeAndThenWithdrawal22` with concrete effects. -/
def exhibitedWithdrawal (std : StdRows3) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 : Compile.SourceEffects) : CompiledPayment :=
  let h := withdrawal_compile_return32_inhabited3 std andW
  let p := Classical.choose h
  let c := Classical.choose (Classical.choose_spec h)
  ⟨concreteEffects e1, .Withdrawal p, c⟩

/-- Exhibited compiled private transfer from `StdRows3` + `StdFeeAndThenTransfer22` with concrete effects. -/
def exhibitedTransfer (std : StdRows3) (andT : I1.StdFeeAndThenTransfer22)
    (e2 : Compile.SourceEffects) : CompiledPayment :=
  let h := transfer_compile_return32_inhabited3 std andT
  let q := Classical.choose h
  let d := Classical.choose (Classical.choose_spec h)
  ⟨concreteEffects e2, .PrivateTransfer q, d⟩

/-- The two-element concrete payment universe `[withdrawal, transfer]`. -/
def twoExhibitedPayments (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    List CompiledPayment :=
  [exhibitedWithdrawal std andW e1, exhibitedTransfer std andT e2]

theorem exhibitedWithdrawal_mem (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    exhibitedWithdrawal std andW e1 ∈ twoExhibitedPayments std andT andW e1 e2 :=
  List.mem_cons_self

theorem exhibitedWithdrawal_returned (std : StdRows3) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 : Compile.SourceEffects) :
    I3.CompileReturn32 (exhibitedWithdrawal std andW e1).payment (exhibitedWithdrawal std andW e1).compiled :=
  Classical.choose_spec (Classical.choose_spec (withdrawal_compile_return32_inhabited3 std andW))

theorem exhibitedTransfer_returned (std : StdRows3) (andT : I1.StdFeeAndThenTransfer22)
    (e2 : Compile.SourceEffects) :
    I3.CompileReturn32 (exhibitedTransfer std andT e2).payment (exhibitedTransfer std andT e2).compiled :=
  Classical.choose_spec (Classical.choose_spec (transfer_compile_return32_inhabited3 std andT))

theorem twoExhibitedPayments_returned (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPayments std andT andW e1 e2, I3.CompileReturn32 c.payment c.compiled := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact exhibitedWithdrawal_returned std andW e1
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · exact exhibitedTransfer_returned std andT e2
    · cases hnil

theorem twoExhibitedPayments_weights_total (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPayments std andT andW e1 e2, ∀ material key, c.effects.allocateWeights material key = true := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact PTOP.Satisfier.weights_total
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · exact PTOP.Satisfier.weights_total
    · cases hnil

theorem twoExhibitedPayments_evaluation_total (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPayments std andT andW e1 e2, ∀ query, c.effects.allocateEvaluation query = true := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact PTOP.Satisfier.evaluation_total
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · exact PTOP.Satisfier.evaluation_total
    · cases hnil

theorem twoExhibitedPayments_avail_true (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPayments std andT andW e1 e2, ∀ t, (c.effects.data t).available = (fun _ _ => true) t := by
  intro c hc t
  rcases List.mem_cons.mp hc with rfl | hc'
  · rfl
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · rfl
    · cases hnil

theorem twoExhibitedPayments_mu (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPayments std andT andW e1 e2, c.effects.mu = PTOP.Satisfier.walletMu := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · rfl
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · rfl
    · cases hnil

theorem twoExhibitedPayments_nu (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPayments std andT andW e1 e2, c.effects.nu = PTOP.Satisfier.walletNu := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · rfl
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · rfl
    · cases hnil

end ManySpend.MsFinal2
end
