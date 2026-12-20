import E2EPortHL5NightVaultFunds
import E2EPortHL5Sep

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.F16Audit

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {n : Nine} {x : Input n} {data : Slice U8}

/-- Derive separation from the account views used by the translated
uniqueness check. No distinctness property of the PDA hash is required. -/
theorem fresh_vault_separated (y : x.Images data) :
    x.va.key ≠ n.payer ∧ x.va.key ∉ n.jobs.map Fixture.key := by
  have h := AspisE2E.PortH.L5.unique13 x.paFlags.eqRow x.accounts y.unique
    pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX
  have hsep (i : Usize) (a : AI) (ha : Slice.index_usize x.accounts i = .ok a)
      (hi : i.val < 13) (hne : pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX ≠ i) :
      x.va.key ≠ a.key :=
    h i (by rw [pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX]; decide) hi x.va a x.vaAt ha hne
  have hp := hsep _ x.pa x.paAt
    (by rw [pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX]; decide)
    (by rw [pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX, pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX]; decide)
  refine ⟨x.paKey ▸ hp, ?_⟩
  intro he
  obtain ⟨f, hf, hkey⟩ := List.mem_map.mp he
  have hm := hsep _ x.ma x.masterInput.entry
    (by rw [pair_forest.FOREST_MASTER_ACCOUNT_INDEX]; decide)
    (by rw [pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX, pair_forest.FOREST_MASTER_ACCOUNT_INDEX]; decide)
  have hl (i : Fin 8) : x.va.key ≠ (n.atLane i).key := by
    rw [← (x.laneInput i).key]
    have hi := i.isLt
    have hval : (laneIndex i).val = 1 + i.val := by
      have hsize : 20 < UScalar.size .Usize := by simpa [Usize.size] using (20#usize).hSize
      unfold laneIndex laneId
      rw [pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX, Usize.wrapping_add_val_eq]
      change (1 + i.val) % UScalar.size .Usize = _
      exact Nat.mod_eq_of_lt (by omega)
    apply hsep _ _ (x.laneInput i).entry
    · rw [hval]; omega
    · intro he
      have he' := congrArg UScalar.val he
      rw [hval, pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX] at he'
      change 9 = 1 + i.val at he'
      omega
  rw [n.jobs_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hm (x.masterInput.key.trans hkey).symm
  all_goals exact hl _ hkey.symm

/-- Use one source instruction and one physical interpretation for the
fresh-vault creation prefix. The signed fold is evaluated only through
the creation log, before the master and lane image writes. -/
theorem fresh_vault_creation (y : x.Images data) {bump : U8} {minimum : U64}
    (addr : vault.pool_v1_native_vault_address n.pool x.plan.expected_master = .ok (x.va.key, bump))
    (flags : PdaFlags x.va)
    (owner : x.va.owner = n.sys)
    (emptyData : solana_account_info.AccountInfo.data_is_empty x.va = .ok true)
    (zero : solana_account_info.AccountInfo.impl.lamports x.va = .ok 0#u64)
    (clones : Clones x.va)
    (rent : solana_rent.Rent.minimum_balance x.rent 0#usize = .ok minimum)
    (emptyVault : x.root.pre x.va.key = empty n.sys)
    (emptyPayer : (x.root.pre n.payer).copied_data.deref.val = [])
    (bytes : alloc.vec.Vec U8)
    (budget : cost n.jobs + (core.cmp.impls.OrdU64.max minimum 1#u64).val ≤ n.budget.val)
    (build : solana_system_interface.instruction.create_account x.pa.key x.va.key
      (core.cmp.impls.OrdU64.max minimum 1#u64) 0#u64 n.pool = .ok (n.batch.vaultIx x.va.key bytes))
    (readback : account_write.invoke_signed_copy_owner_and_account_v1
       (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
       (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize =
         .ok (.Ok (n.sys, vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64)))) :
    let funding := core.cmp.impls.OrdU64.max minimum 1#u64
    let ix := n.batch.vaultIx x.va.key bytes
    let infos := accountArgs x.pa x.va x.sy
    let seeds := seedArgs (vaultSeeds x.masterRef bump)
    let call := CallRecord.invoke_signed_copy_owner_and_account_v1 () () ix infos seeds
      0#usize 1#usize (.Ok (n.sys, vaultCopy n.pool funding))
    let log := n.batch.entries n.jobs ++ [Entry.pool call]
    let after := fold idInvokePost (n.batch.withVault x.va.key bytes funding)
      idInvokePost concreteWritePost x.root.pre log
    pair_forest.create_native_initialize_accounts_v1 (logged solana) n.pool x.accounts
      x.freshVaultPlan x.rent ((), []) =
        .ok (.Ok n.created, ((), n.batch.calls n.jobs ++ [call])) ∧
    after x.va.key = vaultCopy n.pool funding ∧ minimum.val ≤ (after x.va.key).copied_lamports.val ∧
    0 < (after x.va.key).copied_lamports.val ∧
    (after n.payer).copied_lamports.val + funding.val + cost n.jobs = n.budget.val ∧
    (∀ f ∈ n.jobs, after f.key = f.fresh) := by
  dsimp only
  have hsep := fresh_vault_separated y
  obtain ⟨hagrees, hv, hr, hpos, hpay, hslots, _⟩ :=
    x.withVault_funded hsep.1 hsep.2 emptyVault emptyPayer bytes minimum budget
      (accountArgs x.pa x.va x.sy) (seedArgs (vaultSeeds x.masterRef bump))
  refine ⟨x.accounts_with_fresh_vault (fresh_vault_call x.paFlags addr flags.writable flags.signer
    flags.executable owner emptyData zero x.refRead x.rentRead rent (clones_of_success x.clone x.paClone)
    clones (clones_of_success x.clone x.syClone) build readback), ?_⟩
  have hfold := n.batch.agree_run (w := concreteWritePost) idInvokePost idInvokePost _ _ _ hagrees
  simp only [fold] at hfold
  simp only [fold, List.foldl_append, hfold]
  exact ⟨hv, hr, hpos, hpay, hslots⟩

#print axioms fresh_vault_separated
#print axioms fresh_vault_creation
end AspisE2E.PortH.L5.Sat.Nine.Input
