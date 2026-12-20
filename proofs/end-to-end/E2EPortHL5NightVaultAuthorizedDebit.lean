import E2EPortHL5NightVaultPrivileges
import E2EPortHL5NightVaultIndexedDelta

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisE2E.PortH.G3 AspisE2E.PortH.M1

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

/-- Link a selected message/root position to the privilege and payment
checks at the tenth child. The message projection, active caller,
VM translation, refresh and physical counter updates are observations. -/
theorem Outputs.freshVaultAuthorizedDebit (z : Outputs y)
    {atom invoke} {ix signers before after body}
    (hr : x.root = .call ix x.accounts signers before after true body)
    (hv : x.root.Valid atom invoke)
    {tx : Transaction21} {rootIndex : Nat}
    (committed : tx.committed = true)
    (rootAt : tx.instructions[rootIndex]? = some x.root)
    {count : Nat} (keys : Fin count ↪ PK)
    (instructions : List (Fin count × List (Fin count) × Slice U8))
    {programIndex : Fin count} {compiled : List (Fin count)}
    (compiledAt : instructions[rootIndex]? = some (programIndex, compiled, data))
    (program : keys programIndex = ix.program_id)
    (pool : ix.program_id = n.pool)
    (rootData : ix.data.slice = data)
    (required : Nat)
    (resolved : ∀ (slot : Usize) (a : AI), Slice.index_usize x.accounts slot = .ok a →
      ∃ j, compiled[slot.val]? = some j ∧ keys j = a.key ∧
        a.is_signer = decide (j.val < required))
    (flags : PdaFlags x.va)
    {Sig : Type} (verify : Sig → PK → List U8 → Bool) (messageBytes : List U8)
    (staticKeys lookupKeys : List PK) (signatures : List Sig)
    (loadedOrder : List.ofFn (fun i => keys i) = staticKeys ++ lookupKeys)
    (requiredWithinStatic : required ≤ staticKeys.length) (sanitized : signatures.length = required)
    (checked : (List.zipWith (fun sig key => verify sig key messageBytes) signatures staticKeys).all id = true)
    (frames : InvokeRecord RS → FrameData) {bump : U8} {bytes : alloc.vec.Vec U8} {minimum : U64}
    (hmatch : rootChildren x.root =
      (invokes (z.freshVaultLog bump bytes minimum)).map (frameInvoke frames))
    (horder : ∃ suffix, directSteps body = directCalls22 body ++ suffix)
    (unpassedSlots : ∀ (i : Nat) f, n.jobs[i]? = some f →
      AspisContracts.RuntimeCpi.unpassedAccountsAt18 (rootChildren x.root) i f.ix (n.infos f)
        (n.batch.framedCreate frames f))
    (entry : x.root.pre x.va.key = empty n.sys)
    (asRef : AspisContracts.SdkTypeModels.poolAsRef10)
    (find : AspisContracts.SdkAddressDerivation.poolFind10)
    {master : Array U8 32#usize} {group : Signer} {vmGroups : Seeds} {caller : PK}
    (activePool : caller = keys programIndex)
    (masterBytes : solana_pubkey.Pubkey.to_bytes x.plan.expected_master = .ok master)
    (addr : vault.pool_v1_native_vault_address n.pool x.plan.expected_master = .ok (x.va.key, bump))
    (groups : vmGroups.val = [group])
    (vm : group.val.map Slice.val = [vault.POOL_V1_NATIVE_VAULT_SEED.val, master.val, [bump]])
    (derive : List.Forall₂
      (fun g key => solana_pubkey.Pubkey.create_program_address g caller = .ok (.Ok key))
      vmGroups.val (frames (.inl (x.freshVaultRecord bump bytes minimum))).signers)
    (copyAt : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
      (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
      (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) vmGroups 0#usize 1#usize
      (freshVaultChild (x := x) frames bump bytes minimum))
    (readback : account_write.invoke_signed_copy_owner_and_account_v1
      (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize =
      .ok (.Ok (n.sys, vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64))))
    (unpassed : AspisContracts.RuntimeCpi.unpassedAccountsAt18
      (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) (freshVaultChild (x := x) frames bump bytes minimum))
    (conserve :
      let c := freshVaultChild (x := x) frames bump bytes minimum
      LamportWrites Finset.univ (indexedBalances keys c.pre) 0 (indexedBalances keys c.post) 0) :
    let c := freshVaultChild (x := x) frames bump bytes minimum
    let funding := core.cmp.impls.OrdU64.max minimum 1#u64
    tx.committed = true ∧
    tx.instructions[rootIndex]? = some x.root ∧
    instructions[rootIndex]? = some (programIndex, compiled, ix.data.slice) ∧
    ReachedCall (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) c ∧
    (∃ payerIndex vaultIndex : Fin count,
      compiled[(pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX).val]? = some payerIndex ∧
      compiled[(pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX).val]? = some vaultIndex ∧
      keys payerIndex = n.payer ∧ keys vaultIndex = x.va.key ∧ required ≤ vaultIndex.val ∧
      ∃ sig, signatures[payerIndex.val]? = some sig ∧ verify sig x.pa.key messageBytes = true) ∧
    (frames (.inl (x.freshVaultRecord bump bytes minimum))).signers = [x.va.key] ∧
    (∀ m ∈ (n.batch.vaultIx x.va.key bytes).accounts.val,
      ∃ a ∈ [x.pa, x.va], a.key = m.pubkey ∧
        privilegeAllowed a (frames (.inl (x.freshVaultRecord bump bytes minimum))).signers m) ∧
    c.post x.va.key = vaultCopy n.pool funding ∧
    (c.post n.payer).copied_lamports.val + funding.val = (c.pre n.payer).copied_lamports.val := by
  dsimp only
  obtain ⟨payerIndex, vaultIndex, payerSlot, vaultSlot, payerKey, vaultKey, vaultUnsigned,
    payerIn, vaultIn, signature⟩ :=
    fresh_vault_payer_signature_and_loaded_slots keys compiled required resolved flags.signer
      verify messageBytes staticKeys lookupKeys signatures loadedOrder requiredWithinStatic sanitized checked
  obtain ⟨reached, _⟩ := z.freshVaultReached hr hv frames hmatch horder
  have callerPool := activePool.trans (program.trans pool)
  rw [callerPool] at derive
  obtain ⟨signerList, privileges⟩ :=
    fresh_vault_recorded_privileges y flags asRef find masterBytes addr groups vm derive
  obtain ⟨_, copied⟩ :=
    fresh_vault_copy_of_vm_group asRef find callerPool groups masterBytes addr vm reached copyAt readback
  have pre := z.freshVaultPre_of_unpassed hr hv frames hmatch horder unpassedSlots entry
  have balance := fresh_vault_balance_of_loaded_sum (Finset.univ.map keys) payerIn vaultIn
    (fresh_vault_separated y).1.symm reached unpassed (indexed_balance_conservation keys _ conserve)
  dsimp only at balance
  rw [Batch.vaultInstructionBalance_eq, Batch.vaultInstructionBalance_eq, pre, copied] at balance
  have payer : n.batch.payer = n.payer := rfl
  simp only [payer, empty, vaultCopy] at balance
  exact ⟨committed, rootAt, rootData.symm ▸ compiledAt, reached,
    ⟨payerIndex, vaultIndex, payerSlot, vaultSlot, payerKey, vaultKey, vaultUnsigned, signature⟩,
    signerList, privileges, copied, by simpa using balance⟩

#print axioms Outputs.freshVaultAuthorizedDebit

end AspisE2E.PortH.L5.Sat.Nine.Input
