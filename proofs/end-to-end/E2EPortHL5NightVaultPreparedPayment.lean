import E2EPortHL5NightNativeCpiSlots
import E2EPortHL5NightVaultIndexedRefresh
import E2EPortHL5NightVaultAuthorizedDebit

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisE2E.PortH.G3 AspisE2E.PortH.M1

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

/-- Join the prepared child references, its VM signer group, and the refreshed
copy at parent slot nine. The successful funding value and payer debit refer
to that child's post-state on the same loaded account map. -/
theorem Outputs.freshVaultPreparedPayment (z : Outputs y)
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
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (child : List (Fin count))
    (prepared : prepareCpiKeyIndices keys compiled
      ((n.batch.vaultIx x.va.key bytes).accounts.val.map (fun m => m.pubkey)) = some child)
    {childIndex : Fin count} (childAt : child[1]? = some childIndex)
    {callerSlot : Usize} {callerAccount : AI}
    (callerAt : Slice.index_usize x.accounts callerSlot = .ok callerAccount)
    (preparedCaller : compiled[callerSlot.val]? = child[1]?)
    {Buffer : Type} (metadataBuffer wrapperBuffer : Usize → Buffer)
    (selectedBuffer : wrapperBuffer 1#usize = metadataBuffer callerSlot)
    (refreshed : Buffer → account_write.AccountCopyV1)
    (refreshOwner : (refreshed (metadataBuffer callerSlot)).copied_owner =
      ((freshVaultChild (x := x) frames bump bytes minimum).post (keys childIndex)).copied_owner)
    (refreshLamports : (refreshed (metadataBuffer callerSlot)).copied_lamports =
      ((freshVaultChild (x := x) frames bump bytes minimum).post (keys childIndex)).copied_lamports)
    (refreshData : (refreshed (metadataBuffer callerSlot)).copied_data =
      ((freshVaultChild (x := x) frames bump bytes minimum).post (keys childIndex)).copied_data)
    (readback : account_write.invoke_signed_copy_owner_and_account_v1
      (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize =
      .ok (.Ok (n.sys, vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64))))
    (readOwner : (vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64)).copied_owner =
      (refreshed (wrapperBuffer 1#usize)).copied_owner)
    (readLamports : (vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64)).copied_lamports =
      (refreshed (wrapperBuffer 1#usize)).copied_lamports)
    (readData : (vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64)).copied_data =
      (refreshed (wrapperBuffer 1#usize)).copied_data)
    (unpassed : AspisContracts.RuntimeCpi.unpassedAccountsAt18
      (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) (freshVaultChild (x := x) frames bump bytes minimum))
    (conserve :
      let c := freshVaultChild (x := x) frames bump bytes minimum
      LamportWrites Finset.univ (indexedBalances keys c.pre) 0 (indexedBalances keys c.post) 0) :
    let c := freshVaultChild (x := x) frames bump bytes minimum
    let funding := core.cmp.impls.OrdU64.max minimum 1#u64
    ReachedCall (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) c ∧
    callerSlot = 9#usize ∧
    (∃ payerIndex : Fin count,
      compiled[10]? = some payerIndex ∧ compiled[9]? = some childIndex ∧
      child = [payerIndex, childIndex] ∧ keys payerIndex = x.pa.key ∧
      required ≤ childIndex.val ∧
      ∃ sig, signatures[payerIndex.val]? = some sig ∧ verify sig x.pa.key messageBytes = true) ∧
    keys childIndex = x.va.key ∧
    (frames (.inl (x.freshVaultRecord bump bytes minimum))).signers = [keys childIndex] ∧
    refreshed (metadataBuffer 9#usize) = c.post (keys childIndex) ∧
    c.post (keys childIndex) = vaultCopy n.pool funding ∧
    (c.post n.payer).copied_lamports.val + funding.val = (c.pre n.payer).copied_lamports.val := by
  dsimp only
  obtain ⟨payerIndex, vaultIndex, payerAt, vaultAt, payerKey, vaultKey, _, unsigned, expected⟩ :=
    native_tenth_child_loaded_indices keys compiled required resolved flags.signer bytes
  have childEq := Option.some.inj (prepared.symm.trans expected)
  have childKeys := ((resolve_cpi_keys_iff keys _ _ _).mp
    ((prepare_cpi_key_indices_iff keys _ _ _).mp prepared)).1
  have callerResolved (slot : Usize) (a : AI)
      (atSlot : Slice.index_usize x.accounts slot = .ok a) :
      ∃ j, compiled[slot.val]? = some j ∧ keys j = a.key := by
    obtain ⟨j, position, key, _⟩ := resolved slot a atSlot
    exact ⟨j, position, key⟩
  obtain ⟨seedEq, _⟩ := fresh_vault_vm_group (x := x) asRef find masterBytes addr vm
  have vmArgs : vmGroups = seedArgs (vaultSeeds x.masterRef bump) := by
    have one : vmGroups = seedArgs group := by
      apply Slice.ext
      simpa [seedArgs, Array.to_slice, Array.make] using groups
    exact one.trans seedEq
  have vmRead : account_write.invoke_signed_copy_owner_and_account_v1
      (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy) vmGroups 0#usize 1#usize =
      .ok (.Ok (n.sys, vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64))) :=
    vmArgs.symm ▸ readback
  obtain ⟨reached, indexEq, callerEq, parentRefresh, _, copyAt⟩ :=
    z.freshVaultIndexedRefresh hr hv frames hmatch horder eqRow keys compiled child
      vaultAt vaultKey childKeys childAt callerAt callerResolved preparedCaller
      metadataBuffer wrapperBuffer selectedBuffer refreshed refreshOwner refreshLamports refreshData
      vmRead readOwner readLamports readData
  obtain ⟨_, _, _, _, signatureAt, signersEq, _, fundingEq, debit⟩ :=
    z.freshVaultAuthorizedDebit hr hv committed rootAt keys instructions compiledAt program pool
      rootData required resolved flags verify messageBytes staticKeys lookupKeys signatures
      loadedOrder requiredWithinStatic sanitized checked frames hmatch horder unpassedSlots entry
      asRef find activePool masterBytes addr groups vm derive copyAt readback unpassed conserve
  obtain ⟨signedIndex, _, signedAt, _, _, _, _, signature⟩ := signatureAt
  have signedAt10 : compiled[10]? = some signedIndex := by
    simpa [pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX] using signedAt
  have signedEq := Option.some.inj (signedAt10.symm.trans payerAt)
  subst childIndex
  exact ⟨reached, callerEq, ⟨payerIndex, payerAt, vaultAt, childEq, payerKey, unsigned,
    signedEq ▸ signature⟩, vaultKey, by rw [vaultKey]; exact signersEq, parentRefresh,
    by rw [vaultKey]; exact fundingEq, debit⟩

#print axioms Outputs.freshVaultPreparedPayment

end AspisE2E.PortH.L5.Sat.Nine.Input
