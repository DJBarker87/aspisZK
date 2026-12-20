import E2EPortHL5NightLegacyPayment

set_option autoImplicit false

namespace AspisE2E.PortH.L5.Night.VmRefresh

open Aeneas Aeneas.Std AspisX2
open AspisE2E.PortH.L5.Sat

abbrev Account := account_write.AccountCopyV1

/-- Typed caller locations selected by the metadata and by the wrapper.
The data handle describes the visible slice at syscall return. -/
structure Handles where
  owner : Nat
  lamports : Nat
  data : Nat

inductive DataView (count : Nat) where
  | serialized (bytes : alloc.vec.Vec U8)
  | mapped (backing : Fin count)

def DataView.read {count : Nat} (loaded : Fin count → Account) :
    DataView count → alloc.vec.Vec U8
  | .serialized bytes => bytes
  | .mapped backing => (loaded backing).copied_data

structure Memory (count : Nat) where
  owners : Nat → PK
  lamports : Nat → U64
  data : Nat → DataView count

def Memory.copy {count : Nat} (memory : Memory count) (loaded : Fin count → Account)
    (handles : Handles) : Account :=
  ⟨memory.owners handles.owner, memory.lamports handles.lamports,
    (memory.data handles.data).read loaded⟩

/-- One completed account refresh. The serialized branch copies the visible
data and the direct-mapped branch binds it to the loaded account region.
The model begins after successful pointer and reallocation checks. -/
structure Update (count : Nat) where
  destination : Handles
  source : Fin count
  directMapped : Bool

def Update.apply {count : Nat} (loaded : Fin count → Account)
    (before : Memory count) (update : Update count) : Memory count :=
  let account := loaded update.source
  ⟨Function.update before.owners update.destination.owner account.copied_owner,
    Function.update before.lamports update.destination.lamports account.copied_lamports,
    Function.update before.data update.destination.data
      (if update.directMapped then .mapped update.source else .serialized account.copied_data)⟩

theorem Update.copy_destination {count : Nat} (loaded : Fin count → Account)
    (before : Memory count) (update : Update count) :
    (update.apply loaded before).copy loaded update.destination = loaded update.source := by
  cases h : loaded update.source
  cases d : update.directMapped <;> simp [Update.apply, Memory.copy, DataView.read, d, h]

def Handles.separated (a b : Handles) : Prop :=
  a.owner ≠ b.owner ∧ a.lamports ≠ b.lamports ∧ a.data ≠ b.data

theorem Update.copy_separated {count : Nat} (loaded : Fin count → Account)
    (before : Memory count) (update : Update count) (handles : Handles)
    (separate : handles.separated update.destination) :
    (update.apply loaded before).copy loaded handles = before.copy loaded handles := by
  rcases separate with ⟨owner, lamports, data⟩
  simp [Update.apply, Memory.copy, Function.update_of_ne, owner, lamports, data]

def replay {count : Nat} (loaded : Fin count → Account) (before : Memory count)
    (writes : List (Update count)) : Memory count :=
  writes.foldl (Update.apply loaded) before

theorem replay_copy_separated {count : Nat} (loaded : Fin count → Account)
    (before : Memory count) (writes : List (Update count)) (handles : Handles)
    (separate : ∀ w ∈ writes, handles.separated w.destination) :
    (replay loaded before writes).copy loaded handles = before.copy loaded handles := by
  induction writes generalizing before with
  | nil => rfl
  | cons w rest ih =>
    change (replay loaded (w.apply loaded before) rest).copy loaded handles = _
    exact (ih _ (fun t ht => separate t (List.mem_cons_of_mem _ ht))).trans
      (w.copy_separated loaded before handles (separate w (List.mem_cons_self)))

/-- Read both views after the same ordered refresh pass. Updates after the
selected child account may address other buffers, provided the three
handles remain distinct. Earlier updates may address any handles. -/
theorem read_selected_refresh {count : Nat} (loaded : Fin count → Account)
    (before : Memory count) (earlier later : List (Update count)) (selected : Update count)
    (metadata wrapper : Handles)
    (metadataAt : selected.destination = metadata)
    (wrapperAt : wrapper = metadata)
    (laterSeparate : ∀ w ∈ later, metadata.separated w.destination) :
    let after := replay loaded before (earlier ++ selected :: later)
    after.copy loaded metadata = loaded selected.source ∧
    after.copy loaded wrapper = loaded selected.source := by
  change (replay loaded before (earlier ++ selected :: later)).copy loaded metadata = _ ∧ _
  have step : (replay loaded before (earlier ++ selected :: later)).copy loaded metadata =
      loaded selected.source := by
    rw [replay, List.foldl_append]
    change (replay loaded (selected.apply loaded (replay loaded before earlier)) later).copy
      loaded metadata = _
    rw [replay_copy_separated _ _ _ _ laterSeparate, ← metadataAt]
    exact selected.copy_destination loaded _
  simpa only [wrapperAt] using And.intro step step

#print axioms Update.copy_destination
#print axioms Update.copy_separated
#print axioms read_selected_refresh

end AspisE2E.PortH.L5.Night.VmRefresh
