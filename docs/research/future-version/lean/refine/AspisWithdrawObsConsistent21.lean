import AspisWithdrawTailConsistency21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def ExtendedKey21 (pool registryKey : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (i : Fin 19) : solana_pubkey.Pubkey :=
  if h : i.val < 18 then Key19 pool a ⟨i.val,h⟩ else registryKey

def ExtendedBytes21 (bytes : Fin 18 → Array U8 32#usize) (registryBytes : Array U8 32#usize)
    (i : Fin 19) : Array U8 32#usize :=
  if h : i.val < 18 then bytes ⟨i.val,h⟩ else registryBytes

/-- Complete finite tables for the proposed full observation set. This
asserts functionality and the displayed cross-call laws, not source reachability.
The C comparison's answer is checked as well as repeated-site agreement. -/
def ObsConsistent21 (pool token loader system nativeLoader zero registryKey : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (registryBytes : Array U8 32#usize) (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash) (rent : solana_rent.Rent)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1) (markerImage : Array U8 208#usize) : Prop :=
  ObsPrefixConsistent21 pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent
    (lamports (a 4).lamports) g r ∧
  ObsTailConsistent21 pool registryKey a bytes images inputs hints profile release rb eb g r back lamports dispatch verified v d token markerImage ∧
  Functional13 (Assignments14 (List.finRange 19) (ExtendedKey21 pool registryKey a)
    (fun i => Result.ok (ExtendedBytes21 bytes registryBytes i))) ∧
  Functional13 (Assignments14 (List.finRange 19) (ExtendedBytes21 bytes registryBytes)
    (fun i => Result.ok (ExtendedKey21 pool registryKey a i)) ++ [(ZeroKeyBytes20,Result.ok zero)]) ∧
  Functional13 (Assignments14 (List.finRange 19) (ExtendedKey21 pool registryKey a)
    (fun i => Result.ok (Array.to_slice (ExtendedBytes21 bytes registryBytes i)))) ∧
  (∀ i, ExtendedBytes21 bytes registryBytes i = ZeroKeyBytes20 → ExtendedKey21 pool registryKey a i = zero) ∧
  (decide ((images 14).val = []) = true) ∧
  (decide ((some 2#u64 : Option U64) = some verified.authenticated.value.verified_afterstate.next_pair_index) = true)

theorem obs_consistent21 (fixed : Fixed10)
    (pool token loader system nativeLoader zero registryKey : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (registryBytes : Array U8 32#usize) (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash) (rent : solana_rent.Rent)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1) (markerImage : Array U8 208#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i))
    (registryReturned : solana_pubkey.Pubkey.to_bytes registryKey = .ok registryBytes)
    (zeroCtor : solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero)
    (master : inputs.master.identity.pool = bytes 0) (mint : inputs.master.identity.asset_mint = bytes 11)
    (checkpoint : inputs.checkpoint.master = bytes 0) (lane : inputs.lane.master = bytes 0)
    (emptyAuthority : (images 14).val = [])
    (nextIndex : verified.authenticated.value.verified_afterstate.next_pair_index = 2#u64) :
    ObsConsistent21 pool token loader system nativeLoader zero registryKey a bytes registryBytes images inputs hints profile release rb eb
      digest seed hash rent g r back lamports dispatch verified v d markerImage := by
  have allReturned : ∀ i, solana_pubkey.Pubkey.to_bytes (ExtendedKey21 pool registryKey a i) =
      .ok (ExtendedBytes21 bytes registryBytes i) := by
    intro i
    unfold ExtendedKey21 ExtendedBytes21
    split
    · exact returned _
    · exact registryReturned
  obtain ⟨zero',ctor,zeroReturned⟩ := fixed.2.1.2 ZeroKeyBytes20
  have same : zero' = zero := Result.ok_injective (ctor.symm.trans zeroCtor)
  subst zero'
  have byteSame : ∀ i j, ExtendedKey21 pool registryKey a i = ExtendedKey21 pool registryKey a j →
      ExtendedBytes21 bytes registryBytes i = ExtendedBytes21 bytes registryBytes j := by
    intro i j equal
    exact Result.ok_injective ((allReturned i).symm.trans (equal ▸ allReturned j))
  have keySame : ∀ i j, ExtendedBytes21 bytes registryBytes i = ExtendedBytes21 bytes registryBytes j →
      ExtendedKey21 pool registryKey a i = ExtendedKey21 pool registryKey a j := by
    intro i j equal
    exact key_bytes_injective14 fixed.2.1 _ _ _ (allReturned i) (by rw [equal]; exact allReturned j)
  have zeroSame : ∀ i, ExtendedBytes21 bytes registryBytes i = ZeroKeyBytes20 →
      ExtendedKey21 pool registryKey a i = zero := by
    intro i equal
    exact key_bytes_injective14 fixed.2.1 _ _ _ (allReturned i) (by rw [equal]; exact zeroReturned)
  refine ⟨prefix_consistent21 fixed pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent
      (lamports (a 4).lamports) g r unique guards handles returned zeroCtor master mint checkpoint lane,
    tail_consistent21 pool registryKey a bytes images inputs hints profile release rb eb g r back lamports dispatch verified v d token markerImage
      unique guards handles,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (byteSame i j h)),?_,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg (fun b => Result.ok (Array.to_slice b)) (byteSame i j h)),
    zeroSame,by simp [emptyAuthority],by simp [nextIndex]⟩
  intro x y hx hy equal
  simp only [List.mem_append,List.mem_singleton] at hx hy
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact congrArg Result.ok (keySame i j equal)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact congrArg Result.ok (zeroSame i equal)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact congrArg Result.ok (zeroSame j equal.symm).symm
  · rfl

#print axioms obs_consistent21
end AspisRefine.BorrowFix21
end
