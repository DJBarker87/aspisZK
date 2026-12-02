import AspisWithdrawLoadFields20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Corrected metadata: the System executable has its native-loader owner;
the payer is System-owned. All keys, data and lamport handles are retained. -/
def Accounts20 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) (i : Fin 18) : solana_account_info.AccountInfo :=
  if i = 6 then { Accounts19 pool token loader system raw i with owner := nativeLoader }
  else if i = 5 then { Accounts19 pool token loader system raw i with owner := system }
  else Accounts19 pool token loader system raw i

@[simp] theorem corrected_key20 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) (i : Fin 18) :
    (Accounts20 pool token loader system nativeLoader raw i).key = (raw i).key := by
  unfold Accounts20
  split <;> first | rfl | (split <;> rfl)

@[simp] theorem corrected_data20 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) (i : Fin 18) :
    (Accounts20 pool token loader system nativeLoader raw i).data = (raw i).data := by
  unfold Accounts20
  split <;> first | rfl | (split <;> rfl)

/-- The actual load observes only accounts zero, one and two. -/
theorem load_local20 (pool : solana_pubkey.Pubkey)
    (a b : Fin 18 → solana_account_info.AccountInfo) (wire : Slice U8)
    (zero : a 0 = b 0) (one : a 1 = b 1) (two : a 2 = b 2) :
    pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire =
      pair_forest.load_terminal_inputs_v1 pool (Entry18 b) wire := by
  have index (x : Fin 18 → solana_account_info.AccountInfo) :
      Slice.index_usize (Entry18 x) 0#usize = .ok (x 0) ∧
      Slice.index_usize (Entry18 x) 1#usize = .ok (x 1) ∧
      Slice.index_usize (Entry18 x) 2#usize = .ok (x 2) := by simp [Entry18,Slice.index_usize]
  have width (x : Fin 18 → solana_account_info.AccountInfo) : Slice.len (Entry18 x) = 18#usize := by
    apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  have nonempty (x : Fin 18 → solana_account_info.AccountInfo) : core.slice.Slice.is_empty (Entry18 x) = .ok false := by
    simp [core.slice.Slice.is_empty,Entry18,Slice.len]
  simp only [pair_forest.load_terminal_inputs_v1,(index a).1,(index a).2.1,(index a).2.2,
    (index b).1,(index b).2.1,(index b).2.2,width a,width b,nonempty a,nonempty b,zero,one,two]

theorem corrected_load20 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) (wire : Slice U8) :
    pair_forest.load_terminal_inputs_v1 pool (Entry18 (Accounts20 pool token loader system nativeLoader raw)) wire =
      pair_forest.load_terminal_inputs_v1 pool (Entry18 (Accounts19 pool token loader system raw)) wire := by
  apply load_local20 <;> simp [Accounts20]

/-- The payer/System precheck forces the System account's native-loader owner. -/
theorem payer_native_owner20 (row : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (payer system : solana_account_info.AccountInfo) (nativeLoader : solana_pubkey.Pubkey)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (success : processor.require_payer_and_system_program payer system = .ok (.Ok ())) :
    system.owner = nativeLoader := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at row
  unfold processor.require_payer_and_system_program at success
  simp only [nativeId,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,row,
    bind_ok,decide_eq_true_eq,decide_eq_false_iff_not] at success
  accepted_steps success
  all_goals first | assumption | simp_all [core.convert.IntoFrom.into]

/-- Native loader is not one of the three accepted BPF loaders. -/
theorem native_loader_unsupported20 (row : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (nativeLoader bpf upgradeable v4 : solana_pubkey.Pubkey)
    (bpfId : solana_sdk_ids.bpf_loader.id = .ok bpf)
    (upgradeId : solana_sdk_ids.bpf_loader_upgradeable.id = .ok upgradeable)
    (v4Id : solana_sdk_ids.loader_v4.id = .ok v4)
    (different : nativeLoader ≠ bpf ∧ nativeLoader ≠ upgradeable ∧ nativeLoader ≠ v4) :
    processor.supported_program_loader nativeLoader = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at row
  simp [processor.supported_program_loader,bpfId,upgradeId,v4Id,row,different.1,different.2.1,different.2.2]

/-- The old tuple's one shared loader cannot pass both real loader checks.
This rejects that metadata choice; it does not reject all withdrawal tuples. -/
theorem shared_loader_no_joint20 (fixed : Fixed10)
    (pool token loader system nativeLoader bpf upgradeable v4 : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (bpfId : solana_sdk_ids.bpf_loader.id = .ok bpf)
    (upgradeId : solana_sdk_ids.bpf_loader_upgradeable.id = .ok upgradeable)
    (v4Id : solana_sdk_ids.loader_v4.id = .ok v4)
    (different : nativeLoader ≠ bpf ∧ nativeLoader ≠ upgradeable ∧ nativeLoader ≠ v4) :
    ¬(processor.require_payer_and_system_program (Accounts19 pool token loader system raw 5)
          (Accounts19 pool token loader system raw 6) = .ok (.Ok ()) ∧
      processor.require_token_program_account (Accounts19 pool token loader system raw 15) = .ok (.Ok ())) := by
  rintro ⟨payerOk,tokenOk⟩
  have owner := payer_native_owner20 fixed.1 _ _ nativeLoader nativeId payerOk
  change loader = nativeLoader at owner
  have unsupported := native_loader_unsupported20 fixed.1 _ _ _ _ bpfId upgradeId v4Id different
  unfold processor.require_token_program_account at tokenOk
  accepted_steps tokenOk
  all_goals
    have accepted : processor.supported_program_loader loader = .ok true := by
      first | assumption | (simp_all [Accounts19])
    rw [owner,unsupported] at accepted
    have bad := Result.ok_injective accepted
    cases bad

#print axioms corrected_key20
#print axioms corrected_data20
#print axioms load_local20
#print axioms corrected_load20
#print axioms payer_native_owner20
#print axioms native_loader_unsupported20
#print axioms shared_loader_no_joint20
end AspisRefine.BorrowFix20
end
