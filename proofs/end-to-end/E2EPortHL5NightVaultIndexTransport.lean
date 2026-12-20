import E2EPortHL5NightVaultMessageSlots
import E2EPortHL5Sep

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit

/-- Resolve account references by the injective loaded key map. The two
lists may each repeat a loaded index and need not share any slot numbers. -/
theorem loaded_index_transport {count : Nat} (keys : Fin count ↪ PK)
    {parent child : List (Fin count)} {p c : Nat} {j : Fin count}
    (parentAt : parent[p]? = some j)
    (childKey : (child.map keys)[c]? = (parent.map keys)[p]?) :
    child[c]? = some j := by
  rw [List.getElem?_map, List.getElem?_map, parentAt] at childKey
  cases h : child[c]? with
  | none => simp [h] at childKey
  | some k =>
    have same : keys k = keys j := by simpa [h] using childKey
    exact congrArg some (keys.injective same)

namespace Nine.Input

variable {n : Nine} {x : Input n} {data : Slice U8}

/-- The CPI's vault meta and the Pool vault argument resolve to one loaded
account. The vault is also the first key match in the wrapper infos array.
The canonical parent slot reported by CPI preparation is forced to be the
native vault slot by the actual initializer's uniqueness check. -/
theorem fresh_vault_index_transport (y : x.Images data)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    {count : Nat} (keys : Fin count ↪ PK) (compiled child : List (Fin count))
    {vaultIndex : Fin count} {callerSlot : Usize} {callerAccount : AI}
    {bytes : alloc.vec.Vec U8}
    (vaultAt : compiled[9]? = some vaultIndex)
    (vaultKey : keys vaultIndex = x.va.key)
    (childKeys : child.map keys =
      (n.batch.vaultIx x.va.key bytes).accounts.val.map (fun m => m.pubkey))
    (callerAt : Slice.index_usize x.accounts callerSlot = .ok callerAccount)
    (callerResolved : ∀ (slot : Usize) (a : AI), Slice.index_usize x.accounts slot = .ok a →
      ∃ j, compiled[slot.val]? = some j ∧ keys j = a.key)
    (preparedCaller : compiled[callerSlot.val]? = child[1]?) :
    child[1]? = some vaultIndex ∧
    callerSlot = 9#usize ∧
    Slice.index_usize (accountArgs x.pa x.va x.sy) 1#usize = .ok x.va ∧
    ∀ i < 1, ((accountArgs x.pa x.va x.sy).val.map (fun a => a.key))[i]? ≠ some (keys vaultIndex) := by
  have atChild : child[1]? = some vaultIndex := by
    apply loaded_index_transport keys vaultAt
    rw [childKeys, (fresh_vault_signer_requests (x := x) bytes).1,
      List.getElem?_map, List.getElem?_map, vaultAt]
    simpa using vaultKey.symm
  obtain ⟨j, jAt, jKey⟩ := callerResolved _ _ callerAt
  rw [atChild, jAt, Option.some.injEq] at preparedCaller
  have sameKey : callerAccount.key = x.va.key := by
    rw [← jKey, preparedCaller, vaultKey]
  have callerBound : callerSlot.val < 13 := by
    have hLen : callerSlot.val < x.accounts.val.length := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at callerAt
      cases read : x.accounts.val[callerSlot.val]? with
      | none => simp [read] at callerAt
      | some a => exact (List.getElem?_eq_some_iff.mp read).1
    have hc := congrArg (fun s : Usize => s.val) y.count
    simp [Slice.len, pair_forest.POOL_V1_PAIR_FOREST_NATIVE_INITIALIZE_ACCOUNT_COUNT] at hc
    omega
  have canonical : callerSlot = 9#usize := by
    by_contra distinct
    have sourceAt : Slice.index_usize x.accounts 9#usize = .ok x.va := by
      simpa [pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX] using x.vaAt
    exact (unique13 eqRow x.accounts y.unique callerSlot 9#usize callerBound (by decide)
      callerAccount x.va callerAt sourceAt distinct) sameKey
  refine ⟨atChild, canonical, ?_, ?_⟩
  · simp [accountArgs, Slice.index_usize, Array.to_slice, Array.make]
  · intro i hi
    have zero : i = 0 := by omega
    subst i
    have apart : x.pa.key ≠ x.va.key :=
      fun same => (fresh_vault_separated y).1 (same.symm.trans x.paKey)
    simpa [accountArgs, Array.to_slice, Array.make, vaultKey] using apart

#print axioms loaded_index_transport
#print axioms fresh_vault_index_transport

end Nine.Input
end AspisE2E.PortH.L5.Sat
