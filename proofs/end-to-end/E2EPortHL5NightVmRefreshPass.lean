import E2EPortHL5NightVmRefresh

set_option autoImplicit false

namespace AspisE2E.PortH.L5.Night.VmRefresh

structure Features where
  restrictPointers : Bool
  adjustAddressSpace : Bool
  directMapping : Bool

def Features.mapped (features : Features) : Bool :=
  features.adjustAddressSpace && features.directMapping

/-- Resolved typed views of one Rust AccountInfo, after translating the
key and the inner pointers of its lamports and data RefCells. -/
structure InfoView (count : Nat) where
  index : Fin count
  handles : Handles

structure Translation (count : Nat) where
  callerSlot : Nat
  infoSlot : Nat
  update : Update count

private def Handles.matches (actual expected : Handles) : Bool :=
  actual.owner == expected.owner && actual.lamports == expected.lamports &&
    actual.data == expected.data

/-- Lookup of a canonical writable, non-executable child account in the
caller and syscall account tables. The serialized metadata is selected
by caller slot, and the AccountInfo is selected by the first key match. -/
def translateWritable {count : Nat} (features : Features)
    (caller : List (Fin count)) (metadata : List Handles) (infos : List (InfoView count))
    (index : Fin count) : Option (Translation count) := do
  let callerSlot ← caller.idxOf? index
  let expected ← metadata[callerSlot]?
  let infoSlot ← infos.findIdx? (fun view => view.index == index)
  let info ← infos[infoSlot]?
  if features.restrictPointers && !info.handles.matches expected then none
  else some ⟨callerSlot, infoSlot, ⟨info.handles, index, features.mapped⟩⟩

/-- The two writable accounts are already in canonical child order.
Read-only and executable accounts must be filtered by the caller. -/
def translatedPass {count : Nat} (features : Features)
    (caller : List (Fin count)) (metadata : List Handles) (infos : List (InfoView count))
    (writable : List (Fin count)) : Option (List (Translation count)) :=
  writable.mapM (translateWritable features caller metadata infos)

private theorem translateWritable_at {count : Nat} (features : Features)
    (caller : List (Fin count)) (metadata : List Handles) (infos : List (InfoView count))
    (index : Fin count) (parentSlot wrapperSlot : Nat) (serialized : Handles)
    (view : InfoView count)
    (callerAt : caller.idxOf? index = some parentSlot)
    (metadataAt : metadata[parentSlot]? = some serialized)
    (firstInfo : infos.findIdx? (fun v => v.index == index) = some wrapperSlot)
    (infoAt : infos[wrapperSlot]? = some view)
    (pointerCheck : features.restrictPointers = true → view.handles = serialized) :
    translateWritable features caller metadata infos index =
      some ⟨parentSlot, wrapperSlot, ⟨view.handles, index, features.mapped⟩⟩ := by
  cases restricted : features.restrictPointers with
  | false =>
    simp [translateWritable, callerAt, metadataAt, firstInfo, infoAt, restricted]
  | true =>
    simp [translateWritable, callerAt, metadataAt, firstInfo, infoAt, restricted,
      pointerCheck restricted, Handles.matches]

/-- Select payer at parent slot 10 and vault at slot 9. The syscall
AccountInfo list is payer, vault, System. Its System entry is never a
refresh destination because it is outside the two child metas. -/
theorem translate_native_pair {count : Nat} (features : Features)
    (caller : List (Fin count)) (metadata : List Handles)
    (payer vault system : InfoView count) (payerMeta vaultMeta : Handles)
    (distinct : payer.index ≠ vault.index)
    (payerSlot : caller.idxOf? payer.index = some 10)
    (vaultSlot : caller.idxOf? vault.index = some 9)
    (payerAt : metadata[10]? = some payerMeta)
    (vaultAt : metadata[9]? = some vaultMeta)
    (headerCheck : features.restrictPointers = true →
      payer.handles = payerMeta ∧ vault.handles = vaultMeta) :
    translatedPass features caller metadata [payer, vault, system]
      [payer.index, vault.index] =
      some [⟨10, 0, ⟨payer.handles, payer.index, features.mapped⟩⟩,
        ⟨9, 1, ⟨vault.handles, vault.index, features.mapped⟩⟩] := by
  have p := translateWritable_at features caller metadata [payer, vault, system]
    payer.index 10 0 payerMeta payer payerSlot payerAt (by simp [List.findIdx?_cons]) (by rfl)
    (fun h => (headerCheck h).1)
  have v := translateWritable_at features caller metadata [payer, vault, system]
    vault.index 9 1 vaultMeta vault vaultSlot vaultAt
    (by simp [List.findIdx?_cons, distinct]) (by rfl) (fun h => (headerCheck h).2)
  simp [translatedPass, List.mapM_cons, p, v]

/-- A completed account-info update writes owner and balance. It copies
visible data only on the serialized branch. -/
def infoStep {count : Nat} (loaded : Fin count → Account) (before : Memory count)
    (entry : Update count) : Memory count :=
  let next := entry.apply loaded before
  if entry.directMapped then { next with data := before.data } else next

/-- A completed region update changes the backing view on the mapped
branch. An empty mapped account has no observable byte reads even when
there is no reserved region to replace. -/
def regionStep {count : Nat} (before : Memory count) (entry : Update count) :
    Memory count :=
  if entry.directMapped then
    { before with data := Function.update before.data entry.destination.data (.mapped entry.source) }
  else before

def runPass {count : Nat} (loaded : Fin count → Account) (initial : Memory count)
    (entries : List (Update count)) : Memory count :=
  entries.foldl regionStep (entries.foldl (infoStep loaded) initial)

theorem native_pair_replay {count : Nat} (loaded : Fin count → Account)
    (initial : Memory count) (payer vault : Handles) (p v : Fin count) (mapped : Bool) :
    runPass loaded initial [⟨payer, p, mapped⟩, ⟨vault, v, mapped⟩] =
      replay loaded initial [⟨payer, p, mapped⟩, ⟨vault, v, mapped⟩] := by
  cases mapped <;> rfl

/-- In a completed native two-account pass the vault is last in both
loops. The copy uses the vault AccountInfo selected by the key search.
Any earlier typed store to the same handle is overwritten. -/
theorem read_native_pair {count : Nat} (loaded : Fin count → Account)
    (initial : Memory count) (payer vault : InfoView count) (features : Features) :
    (runPass loaded initial
      [⟨payer.handles, payer.index, features.mapped⟩,
       ⟨vault.handles, vault.index, features.mapped⟩]).copy loaded vault.handles =
      loaded vault.index := by
  rw [native_pair_replay]
  exact Update.copy_destination loaded _ ⟨vault.handles, vault.index, features.mapped⟩

#print axioms translate_native_pair
#print axioms read_native_pair

end AspisE2E.PortH.L5.Night.VmRefresh
