import AspisVaultCallSafety
import AspisPoolSuccess

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2

theorem init_bytes_safe (program : solana_pubkey.Pubkey)
    (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (capacity : Usize) (tag : U8) (first out : alloc.vec.Vec U8) (bytes : Slice U8)
    (hp : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 capacity) tag = .ok first)
    (he : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 first bytes = .ok out)
    (ht : tag = 12#u8 ∨ tag = 18#u8) :
    SafeIx {program_id := program, accounts := metas, data := out} := by
  obtain ⟨rest,hr⟩ := extend_head first out tag [] bytes (initial_push _ _ _ hp) he
  exact .inr ⟨tag,rest,hr,ht⟩

theorem transfer_bytes_safe (program : solana_pubkey.Pubkey)
    (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (capacity : Usize) (tag decimals : U8) (first middle out : alloc.vec.Vec U8) (bytes : Slice U8)
    (hp : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 capacity) tag = .ok first)
    (he : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 first bytes = .ok middle)
    (hl : alloc.vec.Vec.push middle decimals = .ok out)
    (ht : tag = 12#u8 ∨ tag = 18#u8) :
    SafeIx {program_id := program, accounts := metas, data := out} := by
  obtain ⟨rest,hr⟩ := extend_head first middle tag [] bytes (initial_push _ _ _ hp) he
  obtain ⟨tail,htail⟩ := push_head middle out tag decimals rest hr hl
  exact .inr ⟨tag,tail,htail,ht⟩

theorem checked_transfer_safe
    (mint vaultKey destination authority : solana_pubkey.Pubkey)
    (amount : U32) (before destBefore : U64) (decimals bump : U8)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.withdrawal_plan_from_checked_values_v1 mint vaultKey destination authority
      amount before destBefore decimals bump = .ok (.Ok p)) : SafeIx p.instruction := by
  unfold vault.withdrawal_plan_from_checked_values_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    apply transfer_bytes_safe
    · assumption
    · assumption
    · assumption
    · exact .inl (by unfold vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT; rfl)

#check @init_bytes_safe
#print axioms init_bytes_safe
#check @transfer_bytes_safe
#print axioms transfer_bytes_safe
#check @checked_transfer_safe
#print axioms checked_transfer_safe
end AspisRefine.Pool.VaultConfig
