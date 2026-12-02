import AspisFeeL1Defs30


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
@[simp] theorem v19_0 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 0 = a 0 := rfl
@[simp] theorem v19_1 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 1 = a 1 := rfl
@[simp] theorem v19_2 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 2 = a 2 := rfl
@[simp] theorem v19_3 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 3 = a 3 := rfl
@[simp] theorem v19_4 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 4 = a 4 := rfl
@[simp] theorem v19_7 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 7 = a 7 := rfl
@[simp] theorem v19_8 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 8 = a 8 := rfl
@[simp] theorem v19_9 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 9 = a 9 := rfl
@[simp] theorem v19_10 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 10 = a 10 := rfl
@[simp] theorem v19_11 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 11 = a 11 := rfl
@[simp] theorem v19_12 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 12 = a 12 := rfl
@[simp] theorem v19_13 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 13 = a 13 := rfl
@[simp] theorem v19_14 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 14 = a 14 := rfl
@[simp] theorem v19_15 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 15 = a 15 := rfl
@[simp] theorem v19_16 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 16 = a 17 := rfl
@[simp] theorem v19_17 (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 17 = a 18 := rfl

end AspisRefine.FeeL1
end
