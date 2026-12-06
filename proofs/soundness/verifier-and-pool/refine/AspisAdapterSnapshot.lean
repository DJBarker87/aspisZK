import AspisAdapterAuthenticationSource
import contracts.S2TrustedSdkBorrow_tryBorrowData
import contracts.S2TrustedSdkBorrow_refDeref
import contracts.SdkTypeModels_pubkeyEq

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation

theorem to_vec_bytes (s : Slice U8) (v : alloc.vec.Vec U8)
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok v) : v.slice = s := by
  have hs := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (by intro x hx; rfl)
  rw [h] at hs
  have he : s = v.slice := by simpa using hs
  exact he.symm

theorem to_vec_deref_bytes (s : Slice U8) (v : alloc.vec.Vec U8)
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok v) : v.deref = s := by
  apply (Slice.eq_iff _ _).mpr
  simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using congrArg Slice.val (to_vec_bytes s v h)

/-- Metadata is copied even when snapshot defers a borrow/length error. -/
theorem snapshot_metadata (account : solana_account_info.AccountInfo)
    (length1 length2 : Usize) (oa : r1_pool_adapter.owned.OwnedAccount)
    (h : r1_pool_adapter.owned.snapshot account length1 length2 = .ok oa) :
    oa.key = account.key ∧ oa.owner = account.owner ∧
    oa.is_signer = account.is_signer ∧ oa.is_writable = account.is_writable ∧
    oa.executable = account.executable := by
  unfold r1_pool_adapter.owned.snapshot at h
  accepted_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The source copies the SDK read, on the explicitly restricted S2-ENTRY domain.
Wrong lengths still defer an error; a successful subsequent data read cannot
come from that deferred-error branch. -/
theorem snapshot_data
    (entryDomain : solana_account_info.AccountInfo → Prop)
    (cellBytes : alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData entryDomain cellBytes refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (account : solana_account_info.AccountInfo) (entry : entryDomain account)
    (length1 length2 : Usize) (oa : r1_pool_adapter.owned.OwnedAccount) (bytes : Slice U8)
    (h : r1_pool_adapter.owned.snapshot account length1 length2 = .ok oa)
    (hd : r1_pool_adapter.owned.OwnedAccount.data oa = .ok (.Ok bytes)) :
    bytes = cellBytes account.data := by
  obtain ⟨r,release,hb,hbytes⟩ := borrow account entry
  unfold r1_pool_adapter.owned.snapshot at h
  rw [hb] at h
  simp only [Aeneas.Std.uncurry, bind_ok] at h
  rw [deref r] at h
  simp only [bind_ok] at h
  rw [hbytes] at h
  accepted_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    unfold r1_pool_adapter.owned.OwnedAccount.data at hd
    accepted_steps hd
    all_goals
      have hout := core.result.Result.Ok.inj (Result.ok_injective hd)
      cases hout
      exact to_vec_deref_bytes _ _ (by assumption)

/-- The SDK value equality contract turns the emitted owner check into equality. -/
theorem readonly_account_owner (eqContract : AspisContracts.SdkTypeModels.pubkeyEq)
    (account : r1_pool_adapter.owned.OwnedAccount) (owner : solana_pubkey.Pubkey)
    (h : r1_pool_adapter.owned.require_readonly_account account owner = .ok (.Ok ())) :
    account.owner = owner ∧ account.is_signer = false ∧
      account.is_writable = false ∧ account.executable = false := by
  classical
  unfold r1_pool_adapter.owned.require_readonly_account r1_pool_adapter.owned.OwnedAccount.impl.owner at h
  simp only [bind_ok] at h
  simp only [r1_pool_adapter.readonly_meta_ok, core.cmp.impls.PartialEqShared.ne,
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default] at h
  rw [eqContract account.owner owner] at h
  simp only [bind_tc_eq, bind_ok] at h
  accepted_steps h
  all_goals
    constructor
    · simpa using (show ¬ (decide (¬ decide (account.owner = owner) = true)) = true from by assumption)
    · exact ⟨by simpa using (show ¬ account.is_signer = true from by assumption),
        by simpa using (show ¬ account.is_writable = true from by assumption),
        by simpa using (show ¬ account.executable = true from by assumption)⟩

#print axioms to_vec_bytes
#print axioms snapshot_metadata
#print axioms snapshot_data
#print axioms readonly_account_owner
end AspisRefine.Adapter
