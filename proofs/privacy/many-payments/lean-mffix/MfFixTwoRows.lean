import MsFinal2TwoRows
import MfFixAvail
import MfFixNonzeroFee

/-! Concrete two-payment universe `[withdrawal, transfer]` with:
- non-zero relayer fee (`fee_amount = 1#u32`, `fee_payout_token_account = oneBytes32`)
  on BOTH payments (`MfFixNonzeroFee`),
- concrete public guards (`concreteEarlyGuard`, `concreteTraceGuard`, `concreteGuard4`
  all `fun _ => true`) shared across both payments, matching `available := fun _ => true`,
- proved pairwise distinct public inputs (`twoExhibitedPaymentsG_pairwise`), hence
  `anyTable U = U` and `(anyTable U).length = 2` (no payment dropped). -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.MfFix

open Aeneas Aeneas.Std Result
open PTOP.R2L PTOP.R2L.Inhab2 PTOP.R2L.Inhab3 PTOP.Satisfier
open ManySpend.Multi ManySpend.MsFinal ManySpend.MsFinal2 ManySpend.Own2 ManySpend.Own3
open V1Close PVSim.Causal PVSim.Prelude PTOP.AspisPrivacyCertificate50P

/-- Concrete public early guard (passes all queries). -/
def concreteEarlyGuard : List Q4 → Bool := fun _ => true

/-- Concrete public trace guard (passes all challenges). -/
def concreteTraceGuard : PublicChallenges7 → Bool := fun _ => true

/-- Concrete public guard4 (passes all challenges). -/
def concreteGuard4 : PublicChallenges7 → Bool := fun _ => true

/-- Concrete effects overriding allocators (`SatAllocation`), wallet coin law
(`SatWallet`), availability pattern (`fun _ _ => true`), and the three public guards
(`concreteEarlyGuard`, `concreteTraceGuard`, `concreteGuard4`). -/
def concreteEffectsG (base : Compile.SourceEffects) : Compile.SourceEffects :=
  { concreteEffects base with
    earlyGuard := concreteEarlyGuard
    traceGuard := concreteTraceGuard
    guard4 := concreteGuard4 }

/-- Exhibited compiled withdrawal with non-zero relayer fee (`fee_amount = 1#u32`)
and concrete effects including concrete public guards. -/
def exhibitedWithdrawalG (std : StdRows3) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 : Compile.SourceEffects) : CompiledPayment :=
  let h := withdrawal_compile_return32_nonzero_fee std andW
  let p := Classical.choose h
  let c := Classical.choose (Classical.choose_spec h)
  ⟨concreteEffectsG e1, .Withdrawal p, c⟩

/-- Exhibited compiled private transfer with non-zero relayer fee (`fee_amount = 1#u32`)
and concrete effects including concrete public guards. -/
def exhibitedTransferG (std : StdRows3) (andT : I1.StdFeeAndThenTransfer22)
    (e2 : Compile.SourceEffects) : CompiledPayment :=
  let h := transfer_compile_return32_nonzero_fee std andT
  let q := Classical.choose h
  let d := Classical.choose (Classical.choose_spec h)
  ⟨concreteEffectsG e2, .PrivateTransfer q, d⟩

/-- Concrete two-element payment universe `[withdrawal, transfer]`, both with
non-zero relayer fee (`fee_amount = 1#u32`) and shared concrete public guards. -/
def twoExhibitedPaymentsG (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) : List CompiledPayment :=
  [exhibitedWithdrawalG std andW e1, exhibitedTransferG std andT e2]

theorem exhibitedWithdrawalG_mem (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    exhibitedWithdrawalG std andW e1 ∈ twoExhibitedPaymentsG std andT andW e1 e2 :=
  List.mem_cons_self

theorem exhibitedWithdrawalG_returned (std : StdRows3) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 : Compile.SourceEffects) :
    I3.CompileReturn32 (exhibitedWithdrawalG std andW e1).payment
      (exhibitedWithdrawalG std andW e1).compiled :=
  (Classical.choose_spec (Classical.choose_spec (withdrawal_compile_return32_nonzero_fee std andW))).2

theorem exhibitedTransferG_returned (std : StdRows3) (andT : I1.StdFeeAndThenTransfer22)
    (e2 : Compile.SourceEffects) :
    I3.CompileReturn32 (exhibitedTransferG std andT e2).payment
      (exhibitedTransferG std andT e2).compiled :=
  (Classical.choose_spec (Classical.choose_spec (transfer_compile_return32_nonzero_fee std andT))).2

theorem exhibitedWithdrawalG_fee_one (std : StdRows3) (andW : I1.StdFeeAndThenWithdrawal22) :
    (Classical.choose (withdrawal_compile_return32_nonzero_fee std andW)).fee_amount = 1#u32 :=
  (Classical.choose_spec (Classical.choose_spec (withdrawal_compile_return32_nonzero_fee std andW))).1

theorem exhibitedTransferG_fee_one (std : StdRows3) (andT : I1.StdFeeAndThenTransfer22) :
    (Classical.choose (transfer_compile_return32_nonzero_fee std andT)).fee_amount = 1#u32 :=
  (Classical.choose_spec (Classical.choose_spec (transfer_compile_return32_nonzero_fee std andT))).1

/-- The exhibited withdrawal and private transfer have distinct public inputs
(their semantic variants `.withdrawal` vs `.privateTransfer` are uniquely recovered
from `Compile.sourcePublic`). -/
theorem exhibitedWithdrawalG_pub_ne_transferG (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    anyPub (exhibitedWithdrawalG std andW e1) ≠ anyPub (exhibitedTransferG std andT e2) := by
  intro h
  have hv := congrArg PublicProtocol.variant
    (Own3.protocolOfPublic_eq_of_sourcePublic_eq e1 _ _ h)
  cases hv

/-- `twoExhibitedPaymentsG` has pairwise distinct public inputs. -/
theorem twoExhibitedPaymentsG_pairwise (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    (twoExhibitedPaymentsG std andT andW e1 e2).Pairwise (fun a b => anyPub a ≠ anyPub b) := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hnil
  · exact exhibitedWithdrawalG_pub_ne_transferG std andT andW e1 e2
  · cases hnil

/-- No payment is dropped from `twoExhibitedPaymentsG`: `anyTable U = U`. -/
theorem twoExhibitedPaymentsG_table_eq (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    anyTable (twoExhibitedPaymentsG std andT andW e1 e2) =
      twoExhibitedPaymentsG std andT andW e1 e2 :=
  anyTable_eq_self _ (twoExhibitedPaymentsG_pairwise std andT andW e1 e2)

/-- The deduplicated table of `twoExhibitedPaymentsG` has exact length 2. -/
theorem twoExhibitedPaymentsG_table_length (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    (anyTable (twoExhibitedPaymentsG std andT andW e1 e2)).length = 2 :=
  anyTable_length_eq _ (twoExhibitedPaymentsG_pairwise std andT andW e1 e2)

theorem twoExhibitedPaymentsG_returned (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPaymentsG std andT andW e1 e2, I3.CompileReturn32 c.payment c.compiled := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact exhibitedWithdrawalG_returned std andW e1
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · exact exhibitedTransferG_returned std andT e2
    · cases hnil

theorem twoExhibitedPaymentsG_weights_total (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPaymentsG std andT andW e1 e2, ∀ material key,
      c.effects.allocateWeights material key = true := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact PTOP.Satisfier.weights_total
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · exact PTOP.Satisfier.weights_total
    · cases hnil

theorem twoExhibitedPaymentsG_evaluation_total (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPaymentsG std andT andW e1 e2, ∀ query,
      c.effects.allocateEvaluation query = true := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact PTOP.Satisfier.evaluation_total
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · exact PTOP.Satisfier.evaluation_total
    · cases hnil

theorem twoExhibitedPaymentsG_avail_true (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPaymentsG std andT andW e1 e2, ∀ t,
      (c.effects.data t).available = (fun _ _ => true) t := by
  intro c hc t
  rcases List.mem_cons.mp hc with rfl | hc'
  · rfl
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · rfl
    · cases hnil

theorem twoExhibitedPaymentsG_earlyGuard (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPaymentsG std andT andW e1 e2,
      c.effects.earlyGuard = concreteEarlyGuard := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · rfl
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · rfl
    · cases hnil

theorem twoExhibitedPaymentsG_traceGuard (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPaymentsG std andT andW e1 e2,
      c.effects.traceGuard = concreteTraceGuard := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · rfl
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · rfl
    · cases hnil

theorem twoExhibitedPaymentsG_guard4 (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPaymentsG std andT andW e1 e2,
      c.effects.guard4 = concreteGuard4 := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · rfl
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · rfl
    · cases hnil

theorem twoExhibitedPaymentsG_mu (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPaymentsG std andT andW e1 e2,
      c.effects.mu = PTOP.Satisfier.walletMu := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · rfl
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · rfl
    · cases hnil

theorem twoExhibitedPaymentsG_nu (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ twoExhibitedPaymentsG std andT andW e1 e2,
      c.effects.nu = PTOP.Satisfier.walletNu := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · rfl
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · rfl
    · cases hnil

end ManySpend.MfFix
end
