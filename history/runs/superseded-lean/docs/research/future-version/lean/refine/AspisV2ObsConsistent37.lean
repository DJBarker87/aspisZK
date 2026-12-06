import AspisV2Consistency37

/-! Round 37, item 2 (assembly). `ObsConsistentV2_37` is `ObsConsistent21` with the tail table of
`ObsTailConsistentV2_37` and the key/byte tables extended by the registry key, the upgradeable loader key and the
two programdata keys. `obs_consistent_v2_37` proves it from the prefix tables of round 21 (unchanged) and
`tail_consistent_v2_37`, before any observation is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix37
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix35 AspisRefine.BorrowFix36
attribute [local instance] Classical.propDecidable

def ObsConsistentV2_37 (pool token loader system nativeLoader zero registryKey upgradeable kR kE : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (registryBytes loaderBytes pdR pdE : Array U8 32#usize) (images : Fin 17 → Slice U8)
    (inputs : pair_forest.TerminalInputsV1) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (profile release : Array U8 32#usize) (rb eb rpb epb : U8)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash) (rent : solana_rent.Rent)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1) (markerImage : Array U8 208#usize)
    (registryValue : aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2)
    (entryValue : aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2) : Prop :=
  ObsPrefixConsistent21 pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent
    (lamports (a 4).lamports) g r ∧
  ObsTailConsistentV2_37 pool registryKey upgradeable kR kE a bytes images inputs hints profile release registryBytes
    rb eb rpb epb g r back lamports dispatch verified v d token markerImage registryValue entryValue ∧
  Functional13 (Assignments14 (List.finRange 22) (ExtendedKeyV2_37 pool registryKey upgradeable kR kE a)
    (fun i => Result.ok (ExtendedBytesV2_37 bytes registryBytes loaderBytes pdR pdE i))) ∧
  Functional13 (Assignments14 (List.finRange 22) (ExtendedBytesV2_37 bytes registryBytes loaderBytes pdR pdE)
    (fun i => Result.ok (ExtendedKeyV2_37 pool registryKey upgradeable kR kE a i)) ++ [(ZeroKeyBytes20,Result.ok zero)]) ∧
  Functional13 (Assignments14 (List.finRange 22) (ExtendedKeyV2_37 pool registryKey upgradeable kR kE a)
    (fun i => Result.ok (Array.to_slice (ExtendedBytesV2_37 bytes registryBytes loaderBytes pdR pdE i)))) ∧
  (∀ i, ExtendedBytesV2_37 bytes registryBytes loaderBytes pdR pdE i = ZeroKeyBytes20 →
    ExtendedKeyV2_37 pool registryKey upgradeable kR kE a i = zero) ∧
  (decide ((images 14).val = []) = true) ∧
  (decide ((some 2#u64 : Option U64) = some verified.authenticated.value.verified_afterstate.next_pair_index) = true)

theorem obs_consistent_v2_37 (fixed : Fixed10)
    (pool token loader system nativeLoader zero registryKey upgradeable kR kE : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (registryBytes loaderBytes pdR pdE : Array U8 32#usize) (images : Fin 17 → Slice U8)
    (inputs : pair_forest.TerminalInputsV1) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (profile release : Array U8 32#usize) (rb eb rpb epb : U8)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash) (rent : solana_rent.Rent)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1) (markerImage : Array U8 208#usize)
    (registryValue : aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2)
    (entryValue : aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i))
    (registryReturned : solana_pubkey.Pubkey.to_bytes registryKey = .ok registryBytes)
    (loaderReturned : solana_pubkey.Pubkey.to_bytes upgradeable = .ok loaderBytes)
    (kRBytes : solana_pubkey.Pubkey.to_bytes kR = .ok pdR) (kEBytes : solana_pubkey.Pubkey.to_bytes kE = .ok pdE)
    (hpd : registryBytes = bytes 9 → pdR = pdE)
    (zeroCtor : solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero)
    (master : inputs.master.identity.pool = bytes 0) (mint : inputs.master.identity.asset_mint = bytes 11)
    (checkpoint : inputs.checkpoint.master = bytes 0) (lane : inputs.lane.master = bytes 0)
    (emptyAuthority : (images 14).val = [])
    (nextIndex : verified.authenticated.value.verified_afterstate.next_pair_index = 2#u64) :
    ObsConsistentV2_37 pool token loader system nativeLoader zero registryKey upgradeable kR kE a bytes
      registryBytes loaderBytes pdR pdE images inputs hints profile release rb eb rpb epb digest seed hash rent
      g r back lamports dispatch verified v d markerImage registryValue entryValue := by
  have allReturned : ∀ i, solana_pubkey.Pubkey.to_bytes (ExtendedKeyV2_37 pool registryKey upgradeable kR kE a i) =
      .ok (ExtendedBytesV2_37 bytes registryBytes loaderBytes pdR pdE i) := by
    intro i
    unfold ExtendedKeyV2_37 ExtendedBytesV2_37
    split
    · exact returned _
    · split
      · exact registryReturned
      · split
        · exact loaderReturned
        · split
          · exact kRBytes
          · exact kEBytes
  obtain ⟨zero',ctor,zeroReturned⟩ := fixed.2.1.2 ZeroKeyBytes20
  have same : zero' = zero := Result.ok_injective (ctor.symm.trans zeroCtor)
  subst zero'
  have byteSame : ∀ i j, ExtendedKeyV2_37 pool registryKey upgradeable kR kE a i =
      ExtendedKeyV2_37 pool registryKey upgradeable kR kE a j →
      ExtendedBytesV2_37 bytes registryBytes loaderBytes pdR pdE i = ExtendedBytesV2_37 bytes registryBytes loaderBytes pdR pdE j := by
    intro i j equal
    exact Result.ok_injective ((allReturned i).symm.trans (equal ▸ allReturned j))
  have keySame : ∀ i j, ExtendedBytesV2_37 bytes registryBytes loaderBytes pdR pdE i =
      ExtendedBytesV2_37 bytes registryBytes loaderBytes pdR pdE j →
      ExtendedKeyV2_37 pool registryKey upgradeable kR kE a i = ExtendedKeyV2_37 pool registryKey upgradeable kR kE a j := by
    intro i j equal
    exact key_bytes_injective14 fixed.2.1 _ _ _ (allReturned i) (by rw [equal]; exact allReturned j)
  have zeroSame : ∀ i, ExtendedBytesV2_37 bytes registryBytes loaderBytes pdR pdE i = ZeroKeyBytes20 →
      ExtendedKeyV2_37 pool registryKey upgradeable kR kE a i = zero := by
    intro i equal
    exact key_bytes_injective14 fixed.2.1 _ _ _ (allReturned i) (by rw [equal]; exact zeroReturned)
  refine ⟨prefix_consistent21 fixed pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent
      (lamports (a 4).lamports) g r unique guards handles returned zeroCtor master mint checkpoint lane,
    tail_consistent_v2_37 fixed pool registryKey upgradeable kR kE a bytes images inputs hints profile release registryBytes pdR pdE
      rb eb rpb epb g r back lamports dispatch verified v d token markerImage registryValue entryValue
      unique guards handles kRBytes kEBytes hpd,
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

#print axioms obs_consistent_v2_37
end AspisRefine.BorrowFix37
end
