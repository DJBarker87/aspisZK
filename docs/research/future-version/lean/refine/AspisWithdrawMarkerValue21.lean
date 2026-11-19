import AspisWithdrawMarkerAddress21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def MarkerPlain21 (master deployment profile release : Array U8 32#usize) :
    aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1 :=
  ⟨.Withdrawal,master,deployment,ZeroDigest11,1#u64,ZeroDigest11,profile,release⟩

/-- Four required bindings and two zero canonical digests; no SHA computation. -/
theorem marker_valid21 (master deployment profile release : Array U8 32#usize)
    (nonzero : ∀ b ∈ [master,deployment,profile,release], NonzeroBytes18 b) :
    aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker
      (MarkerPlain21 master deployment profile release) = .ok (.Ok ()) := by
  have nz (b) (mem : b ∈ [master,deployment,profile,release]) := nonzero b mem
  simp only [aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker,MarkerPlain21,
    nonzero_compare3 master (nz master (by simp)),nonzero_compare3 deployment (nz deployment (by simp)),
    nonzero_compare3 profile (nz profile (by simp)),nonzero_compare3 release (nz release (by simp)),
    bind_ok,Bool.false_eq_true,ite_false]
  simp [aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY,
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH,
    aspis_statement.pool_v1.nullifier_marker.digest_is_canonical,ZeroDigest11,
    aspis_core.field.P,Array.index_usize,Array.repeat,lift,bind_tc_eq,
    HShiftLeft.hShiftLeft,UScalar.shiftLeft_UScalar,UScalar.shiftLeft,
    UScalar.ofNatCore_val_eq,UScalarTy.U64_numBits_eq]

/-- Marker encoding and seed packing remain precisely named plain targets.
They have no AccountInfo, borrow or runtime input. -/
def ClosedMarker21 : Prop := MarkerEncodingGoal18 ∧ MarkerPackGoal18

def ObsMarker21 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (masterBytes digest seed : Array U8 32#usize) (hash : solana_hash.Hash) (text : Str)
    (g : Guard14) (r : Release14) : Prop :=
  ObsMarkerAddress21 pool (a 0).key (a 4).key masterBytes (digestEncoderBytes ZeroDigest11) digest seed hash text ∧
  solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok g,r) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice (zeroBytes3 (208#usize)))

/-- Positive composition on the same corrected accounts, including the
actual address planner, classifier and encoded image. -/
theorem marker_relative21 (fixed : Fixed10) (closed : ClosedMarker21)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo)
    (master deployment profile release digest : Array U8 32#usize)
    (hash : solana_hash.Hash) (text : Str) (g : Guard14) (r : Release14)
    (unique : Function.Injective (fun i => (raw i).key))
    (nonzero : ∀ b ∈ [master,deployment,profile,release], NonzeroBytes18 b) :
    let a := Accounts20 pool token loader system nativeLoader raw
    ∃ (image : Array U8 208#usize) (seed : Array U8 32#usize),
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
        (MarkerPlain21 master deployment profile release) = .ok (.Ok image) ∧
      nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧
      (∀ x ∈ seed.val, x.val < 128) ∧
      (solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master →
        ObsMarker21 pool a master digest seed hash text g r →
        nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
          (MarkerPlain21 master deployment profile release) =
          .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,image⟩)) := by
  dsimp only
  let a := Accounts20 pool token loader system nativeLoader raw
  obtain ⟨image,encoded⟩ := closed.1 _ (marker_valid21 master deployment profile release nonzero)
  obtain ⟨seed,packed,ascii⟩ := closed.2 digest
  refine ⟨image,seed,encoded,packed,ascii,?_⟩
  intro bytes obs
  have address := marker_address21 fixed pool (a 0).key (a 4).key master digest seed ZeroDigest11 hash text
    zero_canonical11 bytes packed obs.1
  exact marker_plan21 fixed pool a _ image seed g r
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by intro equal; have bad := unique equal; have impossible := congrArg Fin.val bad; norm_num at impossible)
    bytes encoded address obs.2.1 obs.2.2

#print axioms marker_valid21
#print axioms marker_relative21
end AspisRefine.BorrowFix21
end
