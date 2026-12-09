import AspisHonestMaskReads
import AspisHonestCopyHelperT

/-! W3, conclusion: the W1 theorems hold on the masked trace, for every mask value.

The prover commits `withHelper x lam chi pad M`, where `M` is the compiled trace after
`apply_pool_v1_pair_forest_mask_material_v1` (masks added to the relation-free cells, one
dependent cell per column overwritten), with the mask-only columns, g and d alongside; `pad` is
the H1 padding (zero on copy-active rows). Every such `M` agrees with the unmasked model trace off
`MaskCell` (`HonestMaskReads.Agree`), whatever values the masks take. The pole premise is stated
on the masked trace itself, which is what the native `no_pole` test reads; it is equivalent to the
unmasked one (`offPole_ignores_masks`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestMaskReads
open R0P AspisR1 AspisRefine.HonestCopyHelper
attribute [local instance] Classical.propDecidable

/-- The additive form of the c1 masks: `m` added on every mask cell, nothing elsewhere. -/
def maskedBy {K : Type} [Field K] (A : Trace K) (m : Fin 29 → Fin 1024 → K) : Trace K :=
  fun c b => if MaskCell c b then A c b + m c b else A c b

theorem agree_maskedBy {K : Type} [Field K] (A : Trace K) (m : Fin 29 → Fin 1024 → K) :
    Agree (maskedBy A m) A := by
  intro c b hc
  simp only [maskedBy, if_neg hc]

/-- Withdrawals: every trace that agrees with the model trace off the mask cells. -/
theorem production_balance_masked (x : Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : SpendRelation.Rspend x w) (hv : x.variant = .withdrawal)
    (lam chi : HonestSpend.M31) (pad : Fin 1024 → HonestSpend.M31) (M : Trace HonestSpend.M31)
    (hM : Agree M (traceOf x w h hv)) (hpole : OffPole lam chi M) :
    ProductionHolds x lam chi (withHelper x lam chi pad M) ∧
      CopyLinkBalance x (withHelper x lam chi pad M) :=
  masked_of_unmasked x lam chi pad pad (traceOf x w h hv) M hM
    (production_balance_general x w h hv lam chi pad
      ((offPole_ignores_masks lam chi M _ hM).mp hpole))

/-- Wallet-honest withdrawals (round 9's `production_balance_wallet`, masked). -/
theorem production_balance_wallet_masked (x : Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (lam chi : HonestSpend.M31) (pad : Fin 1024 → HonestSpend.M31) (M : Trace HonestSpend.M31)
    (hM : Agree M (traceOf x w h.1 hv)) (hpole : OffPole lam chi M) :
    ProductionHolds x lam chi (withHelper x lam chi pad M) ∧
      CopyLinkBalance x (withHelper x lam chi pad M) :=
  production_balance_masked x w h.1 hv lam chi pad M hM hpole

/-- Wallet-honest private transfers (round 10's `production_balance_general_transfer`, masked). -/
theorem production_balance_transfer_masked (x : Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (lam chi : HonestSpend.M31) (pad : Fin 1024 → HonestSpend.M31) (M : Trace HonestSpend.M31)
    (hM : Agree M (traceOfT x w h hv)) (hpole : OffPole lam chi M) :
    ProductionHolds x lam chi (withHelper x lam chi pad M) ∧
      CopyLinkBalance x (withHelper x lam chi pad M) :=
  masked_of_unmasked x lam chi pad pad (traceOfT x w h hv) M hM
    (production_balance_general_transfer x w h hv lam chi pad
      ((offPole_ignores_masks lam chi M _ hM).mp hpole))

/-- The additive form, for every mask value `m`: withdrawals. -/
theorem production_balance_maskedBy (x : Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : SpendRelation.Rspend x w) (hv : x.variant = .withdrawal)
    (lam chi : HonestSpend.M31) (pad : Fin 1024 → HonestSpend.M31)
    (m : Fin 29 → Fin 1024 → HonestSpend.M31)
    (hpole : OffPole lam chi (traceOf x w h hv)) :
    ProductionHolds x lam chi (withHelper x lam chi pad (maskedBy (traceOf x w h hv) m)) ∧
      CopyLinkBalance x (withHelper x lam chi pad (maskedBy (traceOf x w h hv) m)) :=
  production_balance_masked x w h hv lam chi pad _ (agree_maskedBy _ m)
    ((offPole_ignores_masks lam chi _ _ (agree_maskedBy _ m)).mpr hpole)

/-- The additive form, for every mask value `m`: wallet-honest private transfers. -/
theorem production_balance_transfer_maskedBy (x : Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (lam chi : HonestSpend.M31) (pad : Fin 1024 → HonestSpend.M31)
    (m : Fin 29 → Fin 1024 → HonestSpend.M31)
    (hpole : OffPole lam chi (traceOfT x w h hv)) :
    ProductionHolds x lam chi (withHelper x lam chi pad (maskedBy (traceOfT x w h hv) m)) ∧
      CopyLinkBalance x (withHelper x lam chi pad (maskedBy (traceOfT x w h hv) m)) :=
  production_balance_transfer_masked x w h hv lam chi pad _ (agree_maskedBy _ m)
    ((offPole_ignores_masks lam chi _ _ (agree_maskedBy _ m)).mpr hpole)

#print axioms agree_maskedBy
#print axioms production_balance_masked
#print axioms production_balance_wallet_masked
#print axioms production_balance_transfer_masked
#print axioms production_balance_maskedBy
#print axioms production_balance_transfer_maskedBy
end AspisRefine.HonestMaskReads
