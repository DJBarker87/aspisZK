import AspisVaultPhysicalSatisfier7
import AspisVaultPhysicalProof7

noncomputable section
namespace AspisRefine.BorrowFix7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7Proof
attribute [local instance] Classical.propDecidable

/-- Apply the Layer 2 theorem to B once. -/
theorem joint_conclusion7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) :
    SolvencyConclusion4 (ks 0) (ks 1) (ks 2) (observations7 ks infos) (states7 ks 0) (states7 ks 4) := by
  have all := joint_premises7 ks h infos
  exact layer2_proved7 (ks 0) (ks 1) (ks 2) (states7 ks 0 (ks 2))
    (transactions7 ks infos) (observations7 ks infos) (states7 ks 0) (states7 ks 4)
    all.1 rfl all.2.1 all.2.2.1

/-- The unchanged D/W observers compute one deposit and two outward units.
The theorem's inequality is exactly 1 + 1 ≤ 0 + 2. -/
theorem joint_totals7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) :
    sequenceSum17 (deposits16 (ks 0) (ks 1) (ks 2)) (observations7 ks infos) = 1 ∧
    sequenceSum17 (debits16 (ks 0) (ks 1) (ks 2)) (observations7 ks infos) = 2 := by
  have ne := named_distinct7 ks h
  have prog (src dst : solana_pubkey.Pubkey) :
      (transferOne2 (ks 1) src (ks 5) dst (ks 5)).program_id = ks 1 := rfl
  have contribution (src dst : solana_pubkey.Pubkey) :
      contribution4 (ks 0) (ks 1) (ks 2) (transferOne2 (ks 1) src (ks 5) dst (ks 5),[ks 0]) =
      (if src = dst then (0,0,0) else (if dst = ks 2 then 1 else 0,if src = ks 2 then 1 else 0,0)) := by
    unfold contribution4 decodedFlow4
    have decode : instructionOp3 (transferOne2 (ks 1) src (ks 5) dst (ks 5),[ks 0]) =
        some (.transfer src dst 1) := transfer_one_decodes2 (ks 1) src (ks 5) dst (ks 5)
    rw [decode]
    simp [prog]
  simp [sequenceSum17,observations7,roots7,wrap7,call7,transfer7,plainIx6,scopedReceipts16,
    deposits16,debits16,contribution,prog,
    ne 0 1 (by decide),ne 3 2 (by decide),ne 2 3 (by decide),ne 2 4 (by decide),ne 4 2 (by decide)]

#print axioms joint_conclusion7
#print axioms joint_totals7
end AspisRefine.BorrowFix7
end
