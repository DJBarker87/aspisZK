import E2EPortHL5NightVaultIndexTransport

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisE2E.PortH.G3 AspisE2E.PortH.M1

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

/-- The metadata lookup for a writable CPI account selects the parent
buffer. Successful refresh and the wrapper's reads refer to this buffer
at the same post-CPI cut. Each of the three copied fields is checked
against the selected loaded account. -/
theorem Outputs.freshVaultIndexedRefresh (z : Outputs y)
    {atom invoke} {ix signers before after body}
    (hr : x.root = .call ix x.accounts signers before after true body)
    (hv : x.root.Valid atom invoke)
    (frames : InvokeRecord RS → FrameData)
    {bump : U8} {bytes : alloc.vec.Vec U8} {minimum : U64}
    (hmatch : rootChildren x.root =
      (invokes (z.freshVaultLog bump bytes minimum)).map (frameInvoke frames))
    (horder : ∃ suffix, directSteps body = directCalls22 body ++ suffix)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    {count : Nat} (keys : Fin count ↪ PK) (compiled child : List (Fin count))
    {vaultIndex : Fin count} {callerSlot : Usize} {callerAccount : AI} {childIndex : Fin count}
    (vaultAt : compiled[9]? = some vaultIndex)
    (vaultKey : keys vaultIndex = x.va.key)
    (childKeys : child.map keys =
      (n.batch.vaultIx x.va.key bytes).accounts.val.map (fun m => m.pubkey))
    (childAt : child[1]? = some childIndex)
    (callerAt : Slice.index_usize x.accounts callerSlot = .ok callerAccount)
    (callerResolved : ∀ (slot : Usize) (a : AI), Slice.index_usize x.accounts slot = .ok a →
      ∃ j, compiled[slot.val]? = some j ∧ keys j = a.key)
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
    {seeds : Seeds} {payerOwner : PK} {copied : account_write.AccountCopyV1}
    (wrapperRead : account_write.invoke_signed_copy_owner_and_account_v1
      (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy) seeds 0#usize 1#usize =
      .ok (.Ok (payerOwner, copied)))
    (readOwner : copied.copied_owner = (refreshed (wrapperBuffer 1#usize)).copied_owner)
    (readLamports : copied.copied_lamports = (refreshed (wrapperBuffer 1#usize)).copied_lamports)
    (readData : copied.copied_data = (refreshed (wrapperBuffer 1#usize)).copied_data) :
    let c := freshVaultChild (x := x) frames bump bytes minimum
    ReachedCall (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) c ∧
    childIndex = vaultIndex ∧ callerSlot = 9#usize ∧
    refreshed (metadataBuffer 9#usize) = c.post (keys vaultIndex) ∧
    copied = c.post (keys vaultIndex) ∧
    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
      (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
      (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) seeds 0#usize 1#usize c := by
  dsimp only
  obtain ⟨reached, _⟩ := z.freshVaultReached hr hv frames hmatch horder
  obtain ⟨indexAt, caller, wrapperAt, _⟩ :=
    fresh_vault_index_transport y eqRow keys compiled child vaultAt vaultKey
      childKeys callerAt callerResolved preparedCaller
  have same := Option.some.inj (childAt.symm.trans indexAt)
  have bufferEq : refreshed (metadataBuffer callerSlot) =
      (freshVaultChild (x := x) frames bump bytes minimum).post (keys childIndex) := by
    cases h₁ : refreshed (metadataBuffer callerSlot)
    cases h₂ : (freshVaultChild (x := x) frames bump bytes minimum).post (keys childIndex)
    simp only [h₁, h₂] at refreshOwner refreshLamports refreshData
    simp [refreshOwner, refreshLamports, refreshData]
  have wrapperEq : copied = refreshed (metadataBuffer callerSlot) := by
    rw [selectedBuffer] at readOwner readLamports readData
    cases copied
    cases h : refreshed (metadataBuffer callerSlot)
    simp only [h] at readOwner readLamports readData
    simp [readOwner, readLamports, readData]
  have copiedEq := wrapperEq.trans bufferEq
  refine ⟨reached, same, caller, ?_, ?_, ?_⟩
  · simpa only [caller, same] using bufferEq
  · simpa only [same] using copiedEq
  · intro _ owner copy account ret atAccount
    have accountEq := Aeneas.Std.Result.ok_injective (atAccount.symm.trans wrapperAt)
    have resultEq := Aeneas.Std.Result.ok_injective (ret.symm.trans wrapperRead)
    have copyEq : copy = copied := by
      injection resultEq with pairEq
      exact congrArg Prod.snd pairEq
    rw [accountEq, copyEq, ← vaultKey, ← same]
    exact copiedEq.symm

#print axioms Outputs.freshVaultIndexedRefresh

end AspisE2E.PortH.L5.Sat.Nine.Input
