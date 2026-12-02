import AspisFeeConsistency32
import AspisWithdrawObsConsistent21
import AspisWithdrawCarrierObs31
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.FeeL1 AspisRefine.Fee27 AspisRefine.Fee28
attribute [local instance] Classical.propDecidable

def ObsConsistent32 (pool token loader system nativeLoader zero registryKey : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (registryBytes payout : Array U8 32#usize) (images : Fin 19 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash) (rent : solana_rent.Rent)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14) (back : Fin 19 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v1 d1 v2 p2 : account_write.AccountCopyV1) (markerImage : Array U8 208#usize) (H : solana_hash.Hash) (delivery : Array U8 32#usize) : Prop :=
  ObsConsistent21 pool token loader system nativeLoader zero registryKey (V19 a) bytes registryBytes (Vg images) inputs hints profile release rb eb
    digest seed hash rent (Vg g) (Vg r) (Vg back) lamports dispatch verified v1 d1 markerImage ∧
  KeysConsistent32 (ExtendedKey32 pool registryKey a) (ExtendedBytes32 bytes registryBytes payout) zero ∧
  ExtraConsistent32 a images g r back lamports ∧
  SignedConsistent32 token a (bytes 0) hints.vault_authority v1 d1 v2 p2 ∧
  CarrierConsistent32 a (bytes 0) images g r digest hash H delivery ∧
  Functional13 [((true,16#usize),Result.ok (some (16#usize))),((true,17#usize),Result.ok (some (17#usize)))]

theorem obs_consistent32 (fixed : Fixed10)
    (pool token loader system nativeLoader zero registryKey : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (registryBytes payout : Array U8 32#usize) (images : Fin 19 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash) (rent : solana_rent.Rent)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14) (back : Fin 19 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v1 d1 v2 p2 : account_write.AccountCopyV1) (markerImage : Array U8 208#usize) (H : solana_hash.Hash) (delivery : Array U8 32#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool (V19 a) i) = .ok (bytes i))
    (registryReturned : solana_pubkey.Pubkey.to_bytes registryKey = .ok registryBytes)
    (payoutReturned : solana_pubkey.Pubkey.to_bytes (a 16).key = .ok payout)
    (zeroCtor : solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero)
    (master : inputs.master.identity.pool = bytes 0) (mint : inputs.master.identity.asset_mint = bytes 11)
    (checkpoint : inputs.checkpoint.master = bytes 0) (lane : inputs.lane.master = bytes 0)
    (emptyAuthority : (images 14).val = [])
    (nextIndex : verified.authenticated.value.verified_afterstate.next_pair_index = 2#u64)
    (hashes : H = hash → delivery = digest) :
    ObsConsistent32 pool token loader system nativeLoader zero registryKey a bytes registryBytes payout images inputs hints
      profile release rb eb digest seed hash rent g r back lamports dispatch verified v1 d1 v2 p2 markerImage H delivery := by
  have handlesV : Function.Injective (fun i => (V19 a i).data) := by
    exact vg_injective32 (fun i => (a i).data) handles
  refine ⟨obs_consistent21 fixed pool token loader system nativeLoader zero registryKey (V19 a) bytes registryBytes (Vg images) inputs hints
    profile release rb eb digest seed hash rent (Vg g) (Vg r) (Vg back) lamports dispatch verified v1 d1 markerImage
    (unique_v19 a unique) (vg_injective32 g guards) handlesV returned registryReturned zeroCtor master mint checkpoint lane
    (by simpa [Vg,Vi] using emptyAuthority) nextIndex,
    keys_consistent32 fixed pool registryKey zero a bytes registryBytes payout returned registryReturned payoutReturned zeroCtor,
    extra_consistent32 a images g r back lamports unique guards handles,
    signed_consistent32 token a (bytes 0) hints.vault_authority v1 d1 v2 p2 unique,
    carrier_consistent32 a (bytes 0) images g r digest hash H delivery unique guards handles hashes,?_⟩
  rw [functional_pair13]
  intro equal
  have bad := congrArg (fun p => p.2.val) equal
  norm_num at bad

#print axioms obs_consistent32
end AspisRefine.Fee32
end
