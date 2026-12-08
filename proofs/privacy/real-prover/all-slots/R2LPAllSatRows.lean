import R2LPAllSatDefs

/-! Concrete two-payment universe `[allSlotsSatWithdrawal, allSlotsSatTransfer]`
satisfying all `U` and `walletKeys` hypotheses of
`ManySpend.Quick.AllSlots.privacy_many_payments_quick_real_allSlots`,
with `earlyGuard := realModelEarlyGuard`, `traceGuard := realModelTraceGuard`,
and `guard4 := realModelGuard4` on the two nonzero-fee rows from `MfFixNonzeroFee`. -/

set_option autoImplicit false

noncomputable section
open Classical

namespace ManySpend.Quick.AllSlots

open PTOP.R2L PTOP.R2L.Inhab3 PTOP.R2L.Repair PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.MsFinal ManySpend.Own2 ManySpend.Own3
open ManySpend.MfFix ManySpend.Quick
open AnyPayList V1Close PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62

private theorem allSlotsSatRows_cases {std : StdRows3}
    {e1 e2 : Compile.SourceEffects} {c : CompiledPayment}
    (hc : c ∈ allSlotsSatRows std e1 e2) :
    c = allSlotsSatWithdrawal std e1 ∨ c = allSlotsSatTransfer std e2 := by
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact Or.inl rfl
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · exact Or.inr rfl
    · cases hnil

/-- Hypothesis `h0 : c0 ∈ U` of `privacy_many_payments_quick_real_allSlots`. -/
theorem allSlotsSatRows_h0 (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    allSlotsSatWithdrawal std e1 ∈ allSlotsSatRows std e1 e2 :=
  List.mem_cons_self

/-- The exhibited withdrawal and private transfer have distinct public inputs. -/
theorem allSlotsSatWithdrawal_pub_ne_transfer (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    anyPub (allSlotsSatWithdrawal std e1) ≠ anyPub (allSlotsSatTransfer std e2) := by
  intro h
  have hv := congrArg PublicProtocol.variant
    (Own3.protocolOfPublic_eq_of_sourcePublic_eq e1 _ _ h)
  cases hv

/-- Hypothesis `hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b)` of
`privacy_many_payments_quick_real_allSlots`. -/
theorem allSlotsSatRows_hdistinct (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    (allSlotsSatRows std e1 e2).Pairwise (fun a b => anyPub a ≠ anyPub b) := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hnil
  · exact allSlotsSatWithdrawal_pub_ne_transfer std e1 e2
  · cases hnil

/-- Hypothesis `returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled`. -/
theorem allSlotsSatRows_returned (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ allSlotsSatRows std e1 e2, I3.CompileReturn32 c.payment c.compiled := by
  intro c hc
  rcases allSlotsSatRows_cases hc with rfl | rfl
  · exact (Classical.choose_spec (Classical.choose_spec
      (withdrawal_compile_return32_nonzero_fee std))).2
  · exact (Classical.choose_spec (Classical.choose_spec
      (transfer_compile_return32_nonzero_fee std))).2

/-- Hypothesis `weights_total`. -/
theorem allSlotsSatRows_weights_total (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ allSlotsSatRows std e1 e2,
      ∀ material key, c.effects.allocateWeights material key = true := by
  intro c hc material key
  rcases allSlotsSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `evaluation_total`. -/
theorem allSlotsSatRows_evaluation_total (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ allSlotsSatRows std e1 e2,
      ∀ query, c.effects.allocateEvaluation query = true := by
  intro c hc query
  rcases allSlotsSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `hA` (at `A := fun _ _ => true`). -/
theorem allSlotsSatRows_hA (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ allSlotsSatRows std e1 e2,
      ∀ t, (c.effects.data t).available = (fun _ _ => true) t := by
  intro c hc t
  rcases allSlotsSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard`. -/
theorem allSlotsSatRows_heg (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ allSlotsSatRows std e1 e2, c.effects.earlyGuard = realModelEarlyGuard := by
  intro c hc
  rcases allSlotsSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard`. -/
theorem allSlotsSatRows_htg (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ allSlotsSatRows std e1 e2, c.effects.traceGuard = realModelTraceGuard := by
  intro c hc
  rcases allSlotsSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4`. -/
theorem allSlotsSatRows_hg4 (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ allSlotsSatRows std e1 e2, c.effects.guard4 = realModelGuard4 := by
  intro c hc
  rcases allSlotsSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `hmu` (at `mu := PTOP.Satisfier.walletMu`). -/
theorem allSlotsSatRows_hmu (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ allSlotsSatRows std e1 e2, c.effects.mu = PTOP.Satisfier.walletMu := by
  intro c hc
  rcases allSlotsSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `hnu` (at `nu := PTOP.Satisfier.walletNu`). -/
theorem allSlotsSatRows_hnu (std : StdRows3)
    (e1 e2 : Compile.SourceEffects) :
    ∀ c ∈ allSlotsSatRows std e1 e2, c.effects.nu = PTOP.Satisfier.walletNu := by
  intro c hc
  rcases allSlotsSatRows_cases hc with rfl | rfl <;> rfl

/-- Hypothesis `walletKeys` (at `mu := PTOP.Satisfier.walletMu`, `nu := PTOP.Satisfier.walletNu`). -/
theorem allSlotsSatRows_walletKeys :
    KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63
      PTOP.Satisfier.walletMu 190 PTOP.Satisfier.walletNu :=
  PTOP.Satisfier.wallet_product

end ManySpend.Quick.AllSlots
end
