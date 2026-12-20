import E2EPortHL5NightVaultIndexTransport

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit

attribute [local instance] Classical.propDecidable

/-- Key projection of ordinary CPI preparation. The runtime first finds the key in
the loaded transaction and then checks caller membership. With injective loaded
keys, searching the caller's loaded indices gives the same index whenever both
checks succeed. Each request retains its position, including duplicate requests. -/
def resolveCpiKeys {count : Nat} (keys : Fin count ↪ PK)
    (caller : List (Fin count)) : List PK → Option (List (Fin count))
  | [] => some []
  | key :: rest => do
    let index ← caller.find? (fun i => decide (keys i = key))
    let tail ← resolveCpiKeys keys caller rest
    pure (index :: tail)

private theorem find_caller_index {count : Nat} (keys : Fin count ↪ PK)
    (caller : List (Fin count)) (key : PK) (i : Fin count) :
    caller.find? (fun j => decide (keys j = key)) = some i ↔
      i ∈ caller ∧ keys i = key := by
  induction caller with
  | nil => simp
  | cons j caller ih =>
    by_cases h : keys j = key
    · simp only [List.find?_cons, h, decide_true, Option.some.injEq, List.mem_cons]
      constructor
      · rintro rfl
        exact ⟨.inl rfl, h⟩
      · intro hi
        exact keys.injective (h.trans hi.2.symm)
    · simp only [List.find?_cons, h, decide_false, ih, List.mem_cons]
      constructor
      · exact fun hi => ⟨.inr hi.1, hi.2⟩
      · rintro ⟨rfl | mem, eq⟩
        · exact (h eq).elim
        · exact ⟨mem, eq⟩

/-- The ordered child projection is forced by key equality and caller
membership. This holds pointwise even for duplicate parent and child slots. -/
theorem resolve_cpi_keys_iff {count : Nat} (keys : Fin count ↪ PK)
    (caller child : List (Fin count)) (requested : List PK) :
    resolveCpiKeys keys caller requested = some child ↔
      child.map keys = requested ∧ ∀ i ∈ child, i ∈ caller := by
  induction requested generalizing child with
  | nil => cases child <;> simp [resolveCpiKeys]
  | cons key rest ih =>
    change (do
      let i ← caller.find? (fun j => decide (keys j = key))
      let tail ← resolveCpiKeys keys caller rest
      pure (i :: tail)) = some child ↔ _
    cases chosen : caller.find? (fun j => decide (keys j = key)) with
    | none =>
      constructor
      · simp
      · rintro ⟨projected, member⟩
        cases child with
        | nil => simp at projected
        | cons j js =>
          have hi : keys j = key := (List.cons.inj projected).1
          have found := (find_caller_index keys caller key j).mpr
            ⟨member j List.mem_cons_self, hi⟩
          simp [chosen] at found
    | some i =>
      obtain ⟨inCaller, foundKey⟩ := (find_caller_index keys caller key i).mp chosen
      change (do
        let tail ← resolveCpiKeys keys caller rest
        pure (i :: tail)) = some child ↔ _
      cases tailAt : resolveCpiKeys keys caller rest with
      | none =>
        constructor
        · simp
        · rintro ⟨projected, member⟩
          cases child with
          | nil => simp at projected
          | cons j js =>
            have tail := (ih js).mpr ⟨(List.cons.inj projected).2,
              fun q mem => member q (List.mem_cons_of_mem _ mem)⟩
            simp [tailAt] at tail
      | some tail =>
        change some (i :: tail) = some child ↔ _
        obtain ⟨tailKeys, tailScope⟩ := (ih tail).mp tailAt
        constructor
        · intro same
          obtain rfl := Option.some.inj same
          exact ⟨by simp [foundKey, tailKeys], fun q mem =>
            (List.mem_cons.mp mem).elim (fun eq => eq ▸ inCaller) (tailScope q)⟩
        · rintro ⟨projected, member⟩
          cases child with
          | nil => simp at projected
          | cons j js =>
            obtain ⟨jKey, jsKeys⟩ := List.cons.inj projected
            have same := keys.injective (foundKey.trans jKey.symm)
            have sameTail := (ih js).mpr ⟨jsKeys,
              fun q mem => member q (List.mem_cons_of_mem _ mem)⟩
            rw [tailAt] at sameTail
            rw [same, Option.some.inj sameTail]

/-- The two passes of the reference key checks. The first resolves every
requested key over the loaded transaction. The second checks each resulting
index against the caller's accounts. -/
def prepareCpiKeyIndices {count : Nat} (keys : Fin count ↪ PK)
    (caller : List (Fin count)) (requested : List PK) : Option (List (Fin count)) :=
  (resolveCpiKeys keys (List.ofFn id) requested).filter
    (fun child => child.all (fun i => decide (i ∈ caller)))

/-- Searching the caller scope fuses both runtime key checks and retains
the same ordered list of indices on success. -/
theorem prepare_cpi_key_indices_iff {count : Nat} (keys : Fin count ↪ PK)
    (caller child : List (Fin count)) (requested : List PK) :
    prepareCpiKeyIndices keys caller requested = some child ↔
      resolveCpiKeys keys caller requested = some child := by
  rw [resolve_cpi_keys_iff]
  constructor
  · intro accepted
    unfold prepareCpiKeyIndices at accepted
    cases checked : resolveCpiKeys keys (List.ofFn id) requested with
    | none => simp [checked] at accepted
    | some indices =>
      rw [checked] at accepted
      by_cases h : indices.all (fun i => decide (i ∈ caller)) = true
      · have same : indices = child := by simpa [Option.filter, h] using accepted
        subst indices
        exact ⟨((resolve_cpi_keys_iff keys _ _ _).mp checked).1, by simpa using h⟩
      · simp [Option.filter, h] at accepted
  · rintro ⟨projection, inCaller⟩
    have loaded : resolveCpiKeys keys (List.ofFn id) requested = some child :=
      (resolve_cpi_keys_iff keys _ _ _).mpr ⟨projection, by simp⟩
    have h : child.all (fun i => decide (i ∈ caller)) = true := by simpa using inCaller
    simp [prepareCpiKeyIndices, loaded, Option.filter, h]

/-- Repeated requests resolve to repeated indices, with order preserved.
A loaded key outside the caller's instruction is rejected. -/
theorem resolve_cpi_repeated_and_missing (keys : Fin 4 ↪ PK) :
    resolveCpiKeys keys [2, 0, 2] [keys 0, keys 2, keys 0] = some [0, 2, 0] ∧
    resolveCpiKeys keys [2, 0, 2] [keys 1] = none := by
  refine ⟨(resolve_cpi_keys_iff keys _ _ _).mpr ⟨rfl, by simp⟩, ?_⟩
  cases checked : resolveCpiKeys keys [2, 0, 2] [keys 1] with
  | none => rfl
  | some indices =>
    obtain ⟨projection, subset⟩ := (resolve_cpi_keys_iff keys _ _ _).mp checked
    have has : keys 1 ∈ indices.map keys := by rw [projection]; simp
    obtain ⟨j, member, equal⟩ := List.mem_map.mp has
    have index : j = 1 := keys.injective equal
    have impossible : (1 : Fin 4) ∈ ([2, 0, 2] : List (Fin 4)) := index ▸ subset j member
    exact False.elim ((by decide : (1 : Fin 4) ∉ ([2, 0, 2] : List (Fin 4))) impossible)

namespace Nine.Input

variable {n : Nine} {x : Input n}

/-- The two source-shaped metas of the tenth child resolve to the exact
compiled payer and vault indices, in that order. The wrapper's System account is supplied separately from the child metas. -/
theorem fresh_vault_resolved_cpi_keys {count : Nat} (keys : Fin count ↪ PK)
    (compiled : List (Fin count)) {payerIndex vaultIndex : Fin count}
    (payerAt : compiled[0]? = some payerIndex)
    (vaultAt : compiled[9]? = some vaultIndex)
    (payerKey : keys payerIndex = x.pa.key)
    (vaultKey : keys vaultIndex = x.va.key)
    (bytes : alloc.vec.Vec U8) :
    prepareCpiKeyIndices keys compiled
      ((n.batch.vaultIx x.va.key bytes).accounts.val.map (fun m => m.pubkey)) =
        some [payerIndex, vaultIndex] := by
  apply (prepare_cpi_key_indices_iff keys _ _ _).mpr
  apply (resolve_cpi_keys_iff keys _ _ _).mpr
  refine ⟨?_, ?_⟩
  · rw [(fresh_vault_signer_requests (x := x) bytes).1]
    simp [payerKey, vaultKey]
  · have payerIn := List.mem_iff_getElem?.mpr ⟨0, payerAt⟩
    have vaultIn := List.mem_iff_getElem?.mpr ⟨9, vaultAt⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact payerIn
    · obtain rfl := List.mem_singleton.mp tail
      exact vaultIn

end Nine.Input

#print axioms resolve_cpi_keys_iff
#print axioms prepare_cpi_key_indices_iff
#print axioms resolve_cpi_repeated_and_missing
#print axioms Nine.Input.fresh_vault_resolved_cpi_keys

end AspisE2E.PortH.L5.Sat
