import QuickSatDefs

/-! Concrete two-payment universe `[quickSatWithdrawal, quickSatTransfer]`
satisfying all `U` and `walletKeys` hypotheses of
`ManySpend.Quick.privacy_many_payments_quick_real` (`QuickManySpendReal.lean:36`),
by overriding `traceGuard := realModelTraceGuard` and `guard4 := realModelGuard4`
on the two nonzero-fee rows from `MfFixTwoRows`.

Remaining uninstantiated stdlib/platform rows (5):
`std : StdRows3` (carrying `platformW`, `range`, `optEq`, `stdRows3_mapRow`),
`andT : I1.StdFeeAndThenTransfer22`,
`andW : I1.StdFeeAndThenWithdrawal22`,
`reserve : I2.StdVecReserveContents`,
`trailing : I3.StdU16TrailingZerosAdopted16Nov`. -/

set_option autoImplicit false

noncomputable section
open Classical

namespace ManySpend.QuickSat

open PTOP.R2L PTOP.R2L.Inhab3 PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.MsFinal ManySpend.Own2 ManySpend.Own3 ManySpend.MfFix ManySpend.Quick
open AnyPayList V1Close PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62

private theorem quickSatRows_cases {std : StdRows3}
    {andT : I1.StdFeeAndThenTransfer22} {andW : I1.StdFeeAndThenWithdrawal22}
    {e1 e2 : Compile.SourceEffects} {c : CompiledPayment}
    (hc : c ∈ quickSatRows std andT andW e1 e2) :
    c = quickSatWithdrawal std andW e1 ∨ c = quickSatTransfer std andT e2 := by
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact Or.inl rfl
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · exact Or.inr rfl
    · cases hnil

/-- Hypothesis `h0 : c0 ∈ U` of `privacy_many_payments_quick_real`. -/
theorem quickSatRows_h0 (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    quickSatWithdrawal std andW e1 ∈ quickSatRows std andT andW e1 e2 :=
  List.mem_cons_self

/-- The exhibited withdrawal and private transfer have distinct public inputs. -/
theorem quickSatWithdrawal_pub_ne_transfer (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    anyPub (quickSatWithdrawal std andW e1) ≠ anyPub (quickSatTransfer std andT e2) := by
  intro h
  have hv := congrArg PublicProtocol.variant
    (Own3.protocolOfPublic_eq_of_sourcePublic_eq e1 _ _ h)
  cases hv

/-- Hypothesis `hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b)` of
`privacy_many_payments_quick_real`. -/
theorem quickSatRows_hdistinct (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    (quickSatRows std andT andW e1 e2).Pairwise (fun a b => anyPub a ≠ anyPub b) := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hnil
  · exact quickSatWithdrawal_pub_ne_transfer std andT andW e1 e2
  · cases hnil

/-- Hypothesis `returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled` of
`privacy_many_payments_quick_real`. -/
theorem quickSatRows_returned (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ quickSatRows std andT andW e1 e2, I3.CompileReturn32 c.payment c.compiled := by
  intro c hc
  rcases quickSatRows_cases hc with rfl | rfl
  · exact (Classical.choose_spec (Classical.choose_spec
      (withdrawal_compile_return32_nonzero_fee std andW))).2
  · exact (Classical.choose_spec (Classical.choose_spec
      (transfer_compile_return32_nonzero_fee std andT))).2

/-- Hypothesis `weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true`
of `privacy_many_payments_quick_real`. -/
theorem quickSatRows_weights_total (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ quickSatRows std andT andW e1 e2,
      ∀ material key, c.effects.allocateWeights material key = true := by
  intro c hc material key
  rcases quickSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true`
of `privacy_many_payments_quick_real`. -/
theorem quickSatRows_evaluation_total (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ quickSatRows std andT andW e1 e2,
      ∀ query, c.effects.allocateEvaluation query = true := by
  intro c hc query
  rcases quickSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t` of
`privacy_many_payments_quick_real` (at `A := fun _ _ => true`). -/
theorem quickSatRows_hA (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ quickSatRows std andT andW e1 e2,
      ∀ t, (c.effects.data t).available = (fun _ _ => true) t := by
  intro c hc t
  rcases quickSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `heg : ∀ c ∈ U, c.effects.earlyGuard = eg` of
`privacy_many_payments_quick_real` (at `eg := quickSatEarlyGuard`). -/
theorem quickSatRows_heg (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ quickSatRows std andT andW e1 e2, c.effects.earlyGuard = quickSatEarlyGuard := by
  intro c hc
  rcases quickSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard` of
`privacy_many_payments_quick_real`. -/
theorem quickSatRows_htg (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ quickSatRows std andT andW e1 e2, c.effects.traceGuard = realModelTraceGuard := by
  intro c hc
  rcases quickSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4` of
`privacy_many_payments_quick_real`. -/
theorem quickSatRows_hg4 (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ quickSatRows std andT andW e1 e2, c.effects.guard4 = realModelGuard4 := by
  intro c hc
  rcases quickSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `hmu : ∀ c ∈ U, c.effects.mu = mu` of
`privacy_many_payments_quick_real` (at `mu := PTOP.Satisfier.walletMu`). -/
theorem quickSatRows_hmu (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ quickSatRows std andT andW e1 e2, c.effects.mu = PTOP.Satisfier.walletMu := by
  intro c hc
  rcases quickSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `hnu : ∀ c ∈ U, c.effects.nu = nu` of
`privacy_many_payments_quick_real` (at `nu := PTOP.Satisfier.walletNu`). -/
theorem quickSatRows_hnu (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ quickSatRows std andT andW e1 e2, c.effects.nu = PTOP.Satisfier.walletNu := by
  intro c hc
  rcases quickSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu` of
`privacy_many_payments_quick_real` (at `mu := PTOP.Satisfier.walletMu`, `nu := PTOP.Satisfier.walletNu`). -/
theorem quickSatRows_walletKeys :
    KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63
      PTOP.Satisfier.walletMu 190 PTOP.Satisfier.walletNu :=
  PTOP.Satisfier.wallet_product

end ManySpend.QuickSat
end
