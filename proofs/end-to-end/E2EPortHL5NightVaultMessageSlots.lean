import E2EPortHL5NightVaultVmSeeds

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit

variable {n : Nine} {x : Input n}

/-- Resolve the two source account positions through a compiled root's
transaction indices. In particular the signer prefix applies to those
indices, even when the compiled argument order differs from message order. -/
theorem fresh_vault_resolve_message_slots {count : Nat}
    (keys : Fin count ↪ PK) (compiled : List (Fin count)) (required : Nat)
    (resolved : ∀ (slot : Usize) (a : AI), Slice.index_usize x.accounts slot = .ok a →
      ∃ j, compiled[slot.val]? = some j ∧ keys j = a.key ∧
        a.is_signer = decide (j.val < required))
    (vaultNotSigner : x.va.is_signer = false) :
    ∃ payerIndex vaultIndex : Fin count,
      compiled[(pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX).val]? = some payerIndex ∧
      compiled[(pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX).val]? = some vaultIndex ∧
      keys payerIndex = x.pa.key ∧ keys vaultIndex = x.va.key ∧
      payerIndex.val < required ∧ required ≤ vaultIndex.val ∧ payerIndex ≠ vaultIndex := by
  obtain ⟨payerIndex, payerSlot, payerKey, payerFlag⟩ := resolved _ _ x.paAt
  obtain ⟨vaultIndex, vaultSlot, vaultKey, vaultFlag⟩ := resolved _ _ x.vaAt
  have payerSigner : payerIndex.val < required :=
    of_decide_eq_true (payerFlag.symm.trans x.paFlags.paSig)
  have vaultNonSigner : required ≤ vaultIndex.val :=
    Nat.le_of_not_gt (of_decide_eq_false (vaultFlag.symm.trans vaultNotSigner))
  have distinct : payerIndex ≠ vaultIndex := by
    intro same
    subst vaultIndex
    omega
  exact ⟨payerIndex, vaultIndex, payerSlot, vaultSlot, payerKey, vaultKey,
    payerSigner, vaultNonSigner, distinct⟩

/-- Given the observed checked message, the same loaded index map yields
the verified payer signature and the loaded-domain memberships consumed
by the indexed balance proof. The vault index is outside the signer prefix. -/
theorem fresh_vault_payer_signature_and_loaded_slots {Sig : Type}
    {count : Nat} (keys : Fin count ↪ PK)
    (compiled : List (Fin count)) (required : Nat)
    (resolved : ∀ (slot : Usize) (a : AI), Slice.index_usize x.accounts slot = .ok a →
      ∃ j, compiled[slot.val]? = some j ∧ keys j = a.key ∧
        a.is_signer = decide (j.val < required))
    (vaultNotSigner : x.va.is_signer = false)
    (verify : Sig → PK → List U8 → Bool) (messageBytes : List U8)
    (staticKeys lookupKeys : List PK) (signatures : List Sig)
    (loadedOrder : List.ofFn (fun i => keys i) = staticKeys ++ lookupKeys)
    (requiredWithinStatic : required ≤ staticKeys.length) (sanitized : signatures.length = required)
    (checked : (List.zipWith (fun sig key => verify sig key messageBytes) signatures staticKeys).all id = true) :
    ∃ payerIndex vaultIndex : Fin count,
      compiled[(pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX).val]? = some payerIndex ∧
      compiled[(pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX).val]? = some vaultIndex ∧
      keys payerIndex = n.payer ∧ keys vaultIndex = x.va.key ∧ required ≤ vaultIndex.val ∧
      n.payer ∈ Finset.univ.map keys ∧ x.va.key ∈ Finset.univ.map keys ∧
      ∃ sig, signatures[payerIndex.val]? = some sig ∧ verify sig x.pa.key messageBytes = true := by
  obtain ⟨payerIndex, vaultIndex, payerSlot, vaultSlot, payerKey, vaultKey,
    payerSigner, vaultNonSigner, _⟩ :=
    fresh_vault_resolve_message_slots (x := x) keys compiled required resolved vaultNotSigner
  have payerRead : (List.ofFn (fun i => keys i))[payerIndex.val]? = some (keys payerIndex) := by
    simp [payerIndex.isLt]
  rw [loadedOrder, List.getElem?_append_left (by omega), payerKey] at payerRead
  have payer := payerKey.trans x.paKey
  exact ⟨payerIndex, vaultIndex, payerSlot, vaultSlot, payer, vaultKey, vaultNonSigner,
    Finset.mem_map.mpr ⟨payerIndex, Finset.mem_univ _, payer⟩,
    Finset.mem_map.mpr ⟨vaultIndex, Finset.mem_univ _, vaultKey⟩,
    payer_signature_at_verified_message_index (x := x) verify messageBytes staticKeys signatures
      payerRead payerSigner sanitized checked⟩

#print axioms fresh_vault_resolve_message_slots
#print axioms fresh_vault_payer_signature_and_loaded_slots

end AspisE2E.PortH.L5.Sat.Nine.Input
