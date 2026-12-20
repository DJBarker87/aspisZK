import E2EPortHL5NightLegacyProjection

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.PortH.L5.Night.LegacyMessage

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

/-- Recover the ordered compiled root from the exact legacy bytes passed to
signature verification. The root's raw key and signer observations are then
transported to the same indices used by the tenth child's preparation and
post-state. VM and validator observations still refer to the reached frame. -/
theorem Outputs.freshVaultLegacyPayment (z : Outputs y)
    {atom invoke} {ix signers before after body}
    (hr : x.root = .call ix x.accounts signers before after true body)
    (hv : x.root.Valid atom invoke)
    {tx : Transaction21} {rootIndex : Nat}
    (committed : tx.committed = true)
    (rootAt : tx.instructions[rootIndex]? = some x.root)
    {count : Nat} (keys : Fin count ↪ PK)
    {Sig : Type} (verify : Sig → PK → List U8 → Bool) (messageBytes : List U8)
    {message : Message}
    (decoded : AspisE2E.PortH.L5.Night.LegacyMessage.decode messageBytes = some message)
    (keyTable : KeyTable keys message) (sanitized : message.sanitized = true)
    (signatures : List Sig) (signatureCount : signatures.length = message.required)
    (checked : (List.zipWith (fun sig key => verify sig key messageBytes)
      signatures (List.ofFn (fun i => keys i))).all id = true)
    {instructions : List (Compiled count)}
    (resolvedMessage : (AspisE2E.PortH.L5.Night.LegacyMessage.decode messageBytes).bind
      (Message.resolve count) = some instructions)
    {wire : Instruction} (wireAt : message.instructions[rootIndex]? = some wire)
    {programIndex : Fin count} {compiled : List (Fin count)}
    (wireView : wire.resolve count = some (programIndex, compiled, data))
    (wireProgram : ∀ i : Fin count, i.val = wire.program.val → keys i = ix.program_id)
    (pool : ix.program_id = n.pool)
    (wireData : ix.data.slice.val = wire.data)
    (wireAccounts : ∀ (slot : Usize) (a : AI), Slice.index_usize x.accounts slot = .ok a →
      ∃ b : U8, wire.accounts[slot.val]? = some b ∧
        (∀ i : Fin count, i.val = b.val → keys i = a.key) ∧
        a.is_signer = decide (b.val < message.required))
    (flags : PdaFlags x.va)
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
    (activePool : caller = ix.program_id)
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
      message.required ≤ childIndex.val ∧
      ∃ sig, signatures[payerIndex.val]? = some sig ∧ verify sig x.pa.key messageBytes = true) ∧
    keys childIndex = x.va.key ∧
    (frames (.inl (x.freshVaultRecord bump bytes minimum))).signers = [keys childIndex] ∧
    refreshed (metadataBuffer 9#usize) = c.post (keys childIndex) ∧
    c.post (keys childIndex) = vaultCopy n.pool funding ∧
    (c.post n.payer).copied_lamports.val + funding.val = (c.pre n.payer).copied_lamports.val := by
  have resolvedWire : message.resolve count = some instructions := by
    simpa [decoded] using resolvedMessage
  obtain ⟨out, compiledAt, view⟩ := resolve_at resolvedWire wireAt
  have outEq := Option.some.inj (view.symm.trans wireView)
  subst out
  obtain ⟨programVal, dataVal, position⟩ := Instruction.resolve_accounts wireView
  have program : keys programIndex = ix.program_id := wireProgram _ programVal
  have rootData : ix.data.slice = data := by
    apply Slice.ext
    exact wireData.trans dataVal.symm
  have resolved (slot : Usize) (a : AI) (slotAt : Slice.index_usize x.accounts slot = .ok a) :
      ∃ j, compiled[slot.val]? = some j ∧ keys j = a.key ∧
        a.is_signer = decide (j.val < message.required) := by
    obtain ⟨b, atWire, keyAt, signer⟩ := wireAccounts slot a slotAt
    obtain ⟨j, atCompiled, sameIndex⟩ := position atWire
    exact ⟨j, atCompiled, keyAt j sameIndex, sameIndex ▸ signer⟩
  have within := Message.requiredWithinStatic keyTable sanitized
  have loadedOrder : List.ofFn (fun i => keys i) = List.ofFn (fun i => keys i) ++ [] := by simp
  exact z.freshVaultPreparedPayment hr hv committed rootAt keys instructions compiledAt
    program pool rootData message.required resolved flags verify messageBytes
    (List.ofFn (fun i => keys i)) [] signatures loadedOrder within signatureCount checked
    frames hmatch horder unpassedSlots entry asRef find (activePool.trans program.symm)
    masterBytes addr groups vm derive eqRow child prepared childAt callerAt preparedCaller
    metadataBuffer wrapperBuffer selectedBuffer refreshed refreshOwner refreshLamports refreshData
    readback readOwner readLamports readData unpassed conserve

#print axioms Outputs.freshVaultLegacyPayment

end AspisE2E.PortH.L5.Sat.Nine.Input
