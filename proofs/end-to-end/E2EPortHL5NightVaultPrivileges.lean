import E2EPortHL5NightVaultMessageSlots

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisE2E.PortH.G3 AspisE2E.PortH.M1

variable {n : Nine} {x : Input n} {data : Slice U8}

/-- The two escalation checks of reference CPI preparation after the
transaction account has resolved to its caller slot. -/
def privilegeAllowed (a : AI) (signers : List PK)
    (m : solana_instruction.account_meta.AccountMeta) : Prop :=
  (m.is_writable = true → a.is_writable = true) ∧
  (m.is_signer = true → a.is_signer = true ∨ m.pubkey ∈ signers)

/-- After account resolution, checking every meta of this exact System
instruction reduces to one derived signer membership. The payer passes on
its caller signature, and the native PDA is writable but unsigned there. -/
theorem fresh_vault_privileges_iff (y : x.Images data) (flags : PdaFlags x.va)
    (bytes : alloc.vec.Vec U8) (signers : List PK) :
    (∀ m ∈ (n.batch.vaultIx x.va.key bytes).accounts.val,
      ∃ a ∈ [x.pa, x.va], a.key = m.pubkey ∧ privilegeAllowed a signers m) ↔
    x.va.key ∈ signers := by
  have distinct := (fresh_vault_separated y).1
  have distinct' : x.pa.key ≠ x.va.key := fun h => distinct (h.symm.trans x.paKey)
  rw [(fresh_vault_signer_requests (x := x) bytes).1]
  constructor
  · intro all
    obtain ⟨a, mem, key, _, signer⟩ :=
      all ⟨x.va.key, true, true⟩ (by simp)
    rcases List.mem_cons.mp mem with same | other
    · subst a
      exact False.elim (distinct' key)
    · obtain rfl := List.mem_singleton.mp other
      exact (signer rfl).resolve_left (by simp [flags.signer])
  · intro derived m mem
    rcases List.mem_cons.mp mem with rfl | other
    · exact ⟨x.pa, by simp, rfl, fun _ => x.paFlags.paWr, fun _ => .inl x.paFlags.paSig⟩
    · obtain rfl := List.mem_singleton.mp other
      exact ⟨x.va, by simp, rfl, fun _ => flags.writable, fun _ => .inr derived⟩

/-- The ordered successful VM derivations at the reached call determine
its entire derived signer list. For the two distinct System metas, this
list passes both privilege checks with the caller's reported flags. -/
theorem fresh_vault_recorded_privileges
    (y : x.Images data) (flags : PdaFlags x.va)
    (asRef : AspisContracts.SdkTypeModels.poolAsRef10)
    (find : AspisContracts.SdkAddressDerivation.poolFind10)
    {master : Array U8 32#usize} {bump : U8} {group : Signer} {vmGroups : Seeds}
    {frames : InvokeRecord RS → FrameData} {bytes : alloc.vec.Vec U8} {minimum : U64}
    (masterBytes : solana_pubkey.Pubkey.to_bytes x.plan.expected_master = .ok master)
    (addr : vault.pool_v1_native_vault_address n.pool x.plan.expected_master = .ok (x.va.key, bump))
    (groups : vmGroups.val = [group])
    (vm : group.val.map Slice.val =
      [vault.POOL_V1_NATIVE_VAULT_SEED.val, master.val, [bump]])
    (derive : List.Forall₂
      (fun g key => solana_pubkey.Pubkey.create_program_address g n.pool = .ok (.Ok key))
      vmGroups.val (frames (.inl (x.freshVaultRecord bump bytes minimum))).signers) :
    (frames (.inl (x.freshVaultRecord bump bytes minimum))).signers = [x.va.key] ∧
    ∀ m ∈ (n.batch.vaultIx x.va.key bytes).accounts.val,
      ∃ a ∈ [x.pa, x.va], a.key = m.pubkey ∧
        privilegeAllowed a (frames (.inl (x.freshVaultRecord bump bytes minimum))).signers m := by
  obtain ⟨_, key⟩ := fresh_vault_vm_group (x := x) asRef find masterBytes addr vm
  have signers : (frames (.inl (x.freshVaultRecord bump bytes minimum))).signers = [x.va.key] := by
    rw [groups] at derive
    rcases List.forall₂_cons_left_iff.mp derive with ⟨k, ks, hk, tail, eq⟩
    cases tail
    have same : x.va.key = k := by
      have h := Aeneas.Std.Result.ok_injective (key.symm.trans hk)
      cases h
      rfl
    simpa only [same] using eq
  exact ⟨signers, (fresh_vault_privileges_iff y flags bytes _).mpr (by simp [signers])⟩

#print axioms fresh_vault_privileges_iff
#print axioms fresh_vault_recorded_privileges

end AspisE2E.PortH.L5.Sat.Nine.Input
