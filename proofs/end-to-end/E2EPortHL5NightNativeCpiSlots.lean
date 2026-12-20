import E2EPortHL5NightCpiResolve

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit

variable {n : Nine} {x : Input n} {data : Slice U8}

/-- Parent slot zero is the master. Under the initializer's successful
uniqueness check it cannot resolve to the payer. -/
theorem native_master_slot_not_payer (y : x.Images data)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    {count : Nat} (keys : Fin count ↪ PK) (compiled : List (Fin count))
    (resolved : ∀ (slot : Usize) (a : AI), Slice.index_usize x.accounts slot = .ok a →
      ∃ j, compiled[slot.val]? = some j ∧ keys j = a.key)
    {payerIndex : Fin count} (payerKey : keys payerIndex = x.pa.key) :
    compiled[0]? ≠ some payerIndex := by
  obtain ⟨masterIndex, masterAt, masterKey⟩ := resolved _ _ x.masterInput.entry
  have masterAt0 : compiled[0]? = some masterIndex := by
    simpa [pair_forest.FOREST_MASTER_ACCOUNT_INDEX] using masterAt
  intro wrong
  have same := Option.some.inj (masterAt0.symm.trans wrong)
  have apart := unique13 eqRow x.accounts y.unique
    pair_forest.FOREST_MASTER_ACCOUNT_INDEX pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX
    (by unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX; decide)
    (by unfold pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX; decide)
    x.ma x.pa x.masterInput.entry x.paAt
    (by unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX
          pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX; decide)
  exact apart (masterKey.symm.trans ((congrArg (fun i => keys i) same).trans payerKey))

/-- The compiled payer and vault slots are 10 and 9 in the parent.
The tenth child's meta order is payer then vault. -/
theorem native_tenth_child_loaded_indices
    {count : Nat} (keys : Fin count ↪ PK) (compiled : List (Fin count)) (required : Nat)
    (resolved : ∀ (slot : Usize) (a : AI), Slice.index_usize x.accounts slot = .ok a →
      ∃ j, compiled[slot.val]? = some j ∧ keys j = a.key ∧
        a.is_signer = decide (j.val < required))
    (vaultUnsigned : x.va.is_signer = false)
    (bytes : alloc.vec.Vec U8) :
    ∃ payerIndex vaultIndex : Fin count,
      compiled[10]? = some payerIndex ∧ compiled[9]? = some vaultIndex ∧
      keys payerIndex = x.pa.key ∧ keys vaultIndex = x.va.key ∧
      payerIndex.val < required ∧ required ≤ vaultIndex.val ∧
      prepareCpiKeyIndices keys compiled
        ((n.batch.vaultIx x.va.key bytes).accounts.val.map (fun m => m.pubkey)) =
        some [payerIndex, vaultIndex] := by
  obtain ⟨payerIndex, vaultIndex, p, v, payerKey, vaultKey, signer, unsigned, _⟩ :=
    fresh_vault_resolve_message_slots (x := x) keys compiled required resolved vaultUnsigned
  have payerAt : compiled[10]? = some payerIndex := by
    simpa [pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX] using p
  have vaultAt : compiled[9]? = some vaultIndex := by
    simpa [pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX] using v
  have prepared := (prepare_cpi_key_indices_iff keys _ _ _).mpr
    ((resolve_cpi_keys_iff keys _ _ _).mpr (show
      [payerIndex, vaultIndex].map keys =
        (n.batch.vaultIx x.va.key bytes).accounts.val.map (fun m => m.pubkey) ∧
      ∀ i ∈ [payerIndex, vaultIndex], i ∈ compiled from by
      refine ⟨?_, ?_⟩
      · rw [(fresh_vault_signer_requests (x := x) bytes).1]
        simp [payerKey, vaultKey]
      · intro i mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact List.mem_iff_getElem?.mpr ⟨10, payerAt⟩
        · obtain rfl := List.mem_singleton.mp tail
          exact List.mem_iff_getElem?.mpr ⟨9, vaultAt⟩))
  exact ⟨payerIndex, vaultIndex, payerAt, vaultAt, payerKey, vaultKey, signer, unsigned, prepared⟩

#print axioms native_master_slot_not_payer
#print axioms native_tenth_child_loaded_indices

end AspisE2E.PortH.L5.Sat.Nine.Input
