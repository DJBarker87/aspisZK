import AspisDepositExecution14
import AspisDepositObservationCheck13

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable

/-- Separately named return premise, not part of the adopted byte predicate.
It supplies key representations before Obs is assumed. -/
def PubkeyBytesTotality14 : Prop :=
  ∀ key : solana_pubkey.Pubkey, ∃ bytes : Array U8 32#usize,
    solana_pubkey.Pubkey.to_bytes key = .ok bytes

def Assignments14 {I A B : Type} (sites : List I) (args : I → A) (results : I → B) : List (A × B) :=
  sites.map (fun i => (args i,results i))

theorem assignments_functional14 {I A B : Type} (sites : List I) (args : I → A) (results : I → B)
    (unique : Function.Injective args) : Functional13 (Assignments14 sites args results) := by
  intro x y hx hy equal
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact congrArg results (unique equal)

theorem assignments_of_implication14 {I A B : Type} (sites : List I) (args : I → A) (results : I → B)
    (compatible : ∀ i j, args i = args j → results i = results j) :
    Functional13 (Assignments14 sites args results) := by
  intro x y hx hy equal
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact compatible i j equal

/-- The finite key check includes inverse constructors and as_ref, so it
checks the cross-call byte row as well as each external's functionality. -/
def KeyAssignments14 (keys : Fin 7 → solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize) : Prop :=
  Functional13 (Assignments14 [0,0,1,2,3,3,4,4,5,5,6] keys (fun i => Result.ok (bytes i))) ∧
  Functional13 (Assignments14 [0,1,2,3,3,3,3,4,4,5,5,6,6,6,6,6,6,6,6,6,6]
    bytes (fun i => Result.ok (keys i))) ∧
  Functional13 (Assignments14 [0,0,0,1] keys (fun i => Result.ok (Array.to_slice (bytes i)))) ∧
  (∀ i j, bytes i = bytes j → keys i = keys j)

/-- No Obs hypothesis occurs here. Representations are selected from the
separately named return premise; inverse compatibility uses the adopted row. -/
theorem key_assignments_from_totality14
    (row : AspisContracts.SdkTypeModels.poolPubkeyBytes) (total : PubkeyBytesTotality14)
    (keys : Fin 7 → solana_pubkey.Pubkey) :
    ∃ bytes : Fin 7 → Array U8 32#usize,
      (∀ i, solana_pubkey.Pubkey.to_bytes (keys i) = .ok (bytes i)) ∧
      KeyAssignments14 keys bytes := by
  choose bytes returned using fun i => total (keys i)
  have byteSame : ∀ i j, keys i = keys j → bytes i = bytes j := by
    intro i j equal
    exact Result.ok_injective ((returned i).symm.trans (equal ▸ returned j))
  have keySame : ∀ i j, bytes i = bytes j → keys i = keys j := by
    intro i j equal
    exact key_bytes_injective14 row (keys i) (keys j) (bytes i) (returned i) (by rw [equal]; exact returned j)
  refine ⟨bytes,returned,?_,?_,?_,keySame⟩
  · exact assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (byteSame i j h))
  · exact assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (keySame i j h))
  · exact assignments_of_implication14 _ _ _ (fun i j h => congrArg (fun b => Result.ok (Array.to_slice b)) (byteSame i j h))

/-- Independent own-cell interpretation for every supplied data handle. -/
def Cells14 (a : Fin 8 → solana_account_info.AccountInfo) (images : Fin 8 → Slice U8) : PoolCellBytes :=
  fun cell => if h : ∃ i, (a i).data = cell then images (Classical.choose h) else Slice.from [] (by simp)

theorem cells_at14 (a : Fin 8 → solana_account_info.AccountInfo) (images : Fin 8 → Slice U8)
    (separate : Function.Injective (fun i => (a i).data)) (i : Fin 8) :
    Cells14 a images (a i).data = images i := by
  unfold Cells14
  split
  next h => rw [separate (Classical.choose_spec h)]
  next h => exact False.elim (h ⟨i,rfl⟩)

/-- The exact repeated borrow and dereference sites of the final Obs.
The two lane loads and the final length read use one whole borrow result. -/
def BorrowSites14 : List (Fin 8) := [0,1,1,1,2,2,3,4,6]

def BorrowAssignments14 (a : Fin 8 → solana_account_info.AccountInfo)
    (images : Fin 8 → Slice U8) (g : Fin 8 → Guard14) (r : Fin 8 → Release14) : Prop :=
  Functional13 (Assignments14 BorrowSites14 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 BorrowSites14 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 BorrowSites14 (fun i => (a i).data) images) ∧
  (∀ i ∈ BorrowSites14, images i = Cells14 a images (a i).data)

theorem borrow_assignments14 (a : Fin 8 → solana_account_info.AccountInfo)
    (images : Fin 8 → Slice U8) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (keys : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (cells : Function.Injective (fun i => (a i).data)) :
    BorrowAssignments14 a images g r := by
  have infos : Function.Injective a := fun _ _ h => keys (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ cells,fun i _ => (cells_at14 a images cells i).symm⟩

/-- Distinct account keys alone do not specify ownership of opaque handles.
The named supplied-handle domain entails the master/lane separation. -/
theorem master_lane_handles14 (a : Fin 8 → solana_account_info.AccountInfo)
    (separate : Function.Injective (fun i => (a i).data)) : (a 0).data ≠ (a 1).data := by
  intro equal
  have bad := congrArg Fin.val (separate equal)
  norm_num at bad

#print axioms assignments_functional14
#print axioms assignments_of_implication14
#print axioms key_assignments_from_totality14
#print axioms cells_at14
#print axioms borrow_assignments14
#print axioms master_lane_handles14
end AspisRefine.BorrowFix14
end
