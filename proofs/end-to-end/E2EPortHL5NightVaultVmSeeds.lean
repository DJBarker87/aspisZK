import E2EPortHL5NightVaultAuthority
import contracts.RuntimeCpi_S2TrustedSdkBorrow_ownerCopyStateAt
import contracts.SdkTypeModels_poolAsRef10

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisE2E.PortH.G3 AspisE2E.PortH.M1

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

private theorem slices_eq_of_bytes {a b : List (Slice U8)}
    (h : a.map Slice.val = b.map Slice.val) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons first rest ih =>
    cases b with
    | nil => simp at h
    | cons other tail =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [show first = other from Slice.ext _ _ h.1, ih h.2]

/-- The signed call carries one ordered group, including the bump as its
own one-byte seed and the exact bytes returned for the expected master. -/
theorem fresh_vault_seed_bytes
    (asRef : AspisContracts.SdkTypeModels.poolAsRef10)
    {master : Array U8 32#usize} {bump : U8}
    (masterBytes : solana_pubkey.Pubkey.to_bytes x.plan.expected_master = .ok master) :
    (seedArgs (vaultSeeds x.masterRef bump)).val.map (fun group => group.val.map Slice.val) =
      [[vault.POOL_V1_NATIVE_VAULT_SEED.val, master.val, [bump]]] := by
  have href : x.masterRef = master.to_slice :=
    Aeneas.Std.Result.ok_injective (x.refRead.symm.trans (asRef _ _ masterBytes))
  simp [href, seedArgs, vaultSeeds, Array.to_slice, Array.make]

/-- Byte equality suffices to transport the existing PDA derivation to a
separately reconstructed VM group. It also fixes the wrapper seed argument
used for the indexed readback of the matched child. -/
theorem fresh_vault_vm_group
    (asRef : AspisContracts.SdkTypeModels.poolAsRef10)
    (find : AspisContracts.SdkAddressDerivation.poolFind10)
    {master : Array U8 32#usize} {bump : U8} {group : Signer}
    (masterBytes : solana_pubkey.Pubkey.to_bytes x.plan.expected_master = .ok master)
    (addr : vault.pool_v1_native_vault_address n.pool x.plan.expected_master =
      .ok (x.va.key, bump))
    (vm : group.val.map Slice.val =
      [vault.POOL_V1_NATIVE_VAULT_SEED.val, master.val, [bump]]) :
    seedArgs group = seedArgs (vaultSeeds x.masterRef bump) ∧
    solana_pubkey.Pubkey.create_program_address group n.pool = .ok (.Ok x.va.key) := by
  have source := fresh_vault_seed_bytes (x := x) asRef masterBytes (bump := bump)
  have sourceGroup : (vaultSeeds x.masterRef bump).val.map Slice.val =
      [vault.POOL_V1_NATIVE_VAULT_SEED.val, master.val, [bump]] := by
    simpa [seedArgs, Array.to_slice, Array.make] using source
  have same : group = vaultSeeds x.masterRef bump :=
    Slice.ext _ _ (slices_eq_of_bytes (vm.trans sourceGroup.symm))
  rw [same]
  exact ⟨rfl, (fresh_vault_seed_authority (x := x) find addr).2⟩

/-- If the matched child's VM observation supplies the Pool caller and
the single ordered seed group, the derived key and the indexed readback
refer to that same child and wrapper argument. -/
theorem fresh_vault_copy_of_vm_group
    (asRef : AspisContracts.SdkTypeModels.poolAsRef10)
    (find : AspisContracts.SdkAddressDerivation.poolFind10)
    {master : Array U8 32#usize}
    {caller : PK} {group : Signer} {vmGroups : Seeds}
    {frames : InvokeRecord RS → FrameData} {bump : U8} {bytes : alloc.vec.Vec U8}
    {minimum : U64}
    (callerPool : caller = n.pool)
    (groups : vmGroups.val = [group])
    (masterBytes : solana_pubkey.Pubkey.to_bytes x.plan.expected_master = .ok master)
    (addr : vault.pool_v1_native_vault_address n.pool x.plan.expected_master =
      .ok (x.va.key, bump))
    (vm : group.val.map Slice.val =
      [vault.POOL_V1_NATIVE_VAULT_SEED.val, master.val, [bump]])
    (reached : ReachedCall (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) (freshVaultChild (x := x) frames bump bytes minimum))
    (copyAt : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
      (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
      (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) vmGroups 0#usize 1#usize
      (freshVaultChild (x := x) frames bump bytes minimum))
    (readback : account_write.invoke_signed_copy_owner_and_account_v1
      (n.batch.vaultIx x.va.key bytes) (accountArgs x.pa x.va x.sy)
      (seedArgs (vaultSeeds x.masterRef bump)) 0#usize 1#usize =
      .ok (.Ok (n.sys, vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64)))) :
    solana_pubkey.Pubkey.create_program_address group caller = .ok (.Ok x.va.key) ∧
    (freshVaultChild (x := x) frames bump bytes minimum).post x.va.key =
      vaultCopy n.pool (core.cmp.impls.OrdU64.max minimum 1#u64) := by
  obtain ⟨same, derived⟩ := fresh_vault_vm_group asRef find masterBytes addr vm
  have vmArgs : vmGroups = seedArgs group := by
    apply Slice.ext
    simpa [seedArgs, Array.to_slice, Array.make] using groups
  rw [vmArgs, same] at copyAt
  have atOne : Slice.index_usize (accountArgs x.pa x.va x.sy) 1#usize = .ok x.va := by
    simp [accountArgs, Slice.index_usize, Array.to_slice, Array.make]
  exact ⟨callerPool ▸ derived, copyAt reached _ _ _ readback atOne⟩

/-- The program indexes the payer and vault separately. When the compiled
instruction positions resolve to their reported message keys, aliasing those
two message indices is impossible on the selected initializer branch. -/
theorem fresh_vault_message_indices_distinct (images : x.Images data)
    (messageKeys : List PK) {payerIndex vaultIndex : Nat}
    (payer : messageKeys[payerIndex]? = some x.pa.key)
    (vault : messageKeys[vaultIndex]? = some x.va.key) :
    payerIndex ≠ vaultIndex := by
  intro same
  rw [same, vault, Option.some.injEq] at payer
  exact (fresh_vault_separated images).1 (payer.trans x.paKey)

/-- In the reference signature check, sanitization gives exactly one
signature per required static signer. A payer identified at a signing
index therefore has a verified signature over the very same message
bytes. The actual message, serialization and check result are inputs. -/
theorem payer_signature_at_verified_message_index {Sig : Type}
    (verify : Sig → PK → List U8 → Bool)
    (messageBytes : List U8) (staticKeys : List PK) (signatures : List Sig)
    {payerIndex required : Nat}
    (payer : staticKeys[payerIndex]? = some x.pa.key)
    (signing : payerIndex < required)
    (sanitized : signatures.length = required)
    (verified : (List.zipWith (fun sig key => verify sig key messageBytes) signatures staticKeys).all id = true) :
    ∃ sig, signatures[payerIndex]? = some sig ∧ verify sig x.pa.key messageBytes = true := by
  have idx : payerIndex < signatures.length := sanitized.symm ▸ signing
  let sig := signatures[payerIndex]
  have signature : signatures[payerIndex]? = some sig := List.getElem?_eq_some_iff.mpr ⟨idx, rfl⟩
  have checked :
      (List.zipWith (fun sig key => verify sig key messageBytes) signatures staticKeys)[payerIndex]? =
        some (verify sig x.pa.key messageBytes) := by
    simp [List.getElem?_zipWith, signature, payer]
  have mem := List.mem_iff_getElem?.mpr ⟨payerIndex, checked⟩
  exact ⟨sig, signature, List.all_eq_true.mp verified _ mem⟩

#print axioms fresh_vault_seed_bytes
#print axioms fresh_vault_vm_group
#print axioms fresh_vault_copy_of_vm_group
#print axioms fresh_vault_message_indices_distinct
#print axioms payer_signature_at_verified_message_index

end AspisE2E.PortH.L5.Sat.Nine.Input
