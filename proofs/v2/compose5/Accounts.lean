import compose5.Snapshot
import compose4.Step
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

structure Handles (cb : PoolCellBytes24) (cl : PoolCellLamports24) where
  data : Slot → alloc.rc.Rc (core.cell.RefCell (Slice U8))
  coins : Slot → alloc.rc.Rc (core.cell.RefCell U64)
  bytesAt : ∀ i, cb (data i) = contents i
  coinsAt : ∀ i, cl (coins i) = amount i

variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
def keyAt (i : Slot) := pk s (address i)
def info (i : Slot) : AI :=
  ⟨keyAt s i,h.coins i,h.data i,pk s (owner i),rentEpoch i,signer i,writable i,executable i⟩
def inputs : Slice AI :=
  (Array.from (n := 19#usize) (List.ofFn (info s h)) (by rw [List.length_ofFn]; rfl)).to_slice
def copyAt (i : Slot) : account_write.AccountCopyV1 :=
  ⟨pk s (owner i),amount i,alloc.slice.Slice.into_vec (contents i)⟩
def initial : State :=
  Function.extend (keyAt s) (copyAt s) (fun k => ⟨k,0#u64,alloc.vec.Vec.new U8⟩)

private def tag (i : Slot) : Nat :=
  ((address i).val[0]?.getD 0#u8).val * 256 + ((address i).val[1]?.getD 0#u8).val
theorem distinct : ∀ i j : Slot, tag i = tag j → i = j := by decide
theorem injective : Function.Injective (keyAt s) := by
  intro i j e
  have same : address i = address j := by
    by_contra ne
    exact unique s ne e
  apply distinct
  unfold tag
  rw [same]
theorem lookup (i : Slot) : initial s (keyAt s i) = copyAt s i :=
  (injective s).extend_apply _ _ _

theorem list_eq : (inputs s h).val = List.ofFn (info s h) := by
  rw [inputs,Array.val_to_slice,Array.from_val]
theorem entry : AccountsMatchState24 cb cl (initial s) (inputs s h) := by
  unfold AccountsMatchState24
  rw [list_eq]
  intro i hi
  rw [List.getElem_ofFn]
  unfold AccountMatchesState24 info
  simp only [lookup,copyAt,h.coinsAt,h.bytesAt]
  exact ⟨trivial,trivial,rfl⟩

theorem vault_start :
    initial s (keys s).vault =
      ⟨pk s pk_token,2039280#u64,alloc.slice.Slice.into_vec before_vault.to_slice⟩ :=
  lookup s 12
theorem position (i : Slot) (n : Usize) (e : n.val = i.val) :
    (inputs s h).index_usize n = .ok (info s h i) := by
  have hi : n.val < (inputs s h).val.length := by rw [list_eq,List.length_ofFn,e]; exact i.isLt
  have idx : (inputs s h).val[n.val]? = some (info s h i) := by
    rw [List.getElem?_eq_getElem hi]
    congr 1
    simp only [list_eq, List.getElem_ofFn, e]
  unfold Slice.index_usize
  rw [show (inputs s h)[n]? = some (info s h i) from idx]
#print axioms entry
#print axioms vault_start
end V2.Compose.Step3.Capture
