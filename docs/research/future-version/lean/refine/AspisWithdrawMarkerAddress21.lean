import AspisWithdrawPreparationFrontier20
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Exact three-part SHA input at this marker-address occurrence. -/
def MarkerHashInput21 (master nullifierBytes : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize
    [Array.to_slice nullifier.POOL_V1_PAIR_FOREST_MARKER_SEED_DOMAIN,
      Array.to_slice master,Array.to_slice nullifierBytes])

/-- Primitive observations at the marker-address site. Packing is deliberately
absent here: it is a plain emitted computation in Closed. -/
def ObsMarkerAddress21 (pool master marker : solana_pubkey.Pubkey)
    (masterBytes nullifierBytes digest seed : Array U8 32#usize)
    (hash : solana_hash.Hash) (text : Str) : Prop :=
  solana_sha256_hasher.hashv (MarkerHashInput21 masterBytes nullifierBytes) = .ok hash ∧
  solana_hash.Hash.to_bytes hash = .ok digest ∧
  core.str.converts.from_utf8 (Array.to_slice seed) = .ok (.Ok text) ∧
  solana_pubkey.Pubkey.create_with_seed master text pool = .ok (.Ok marker)

/-- Composes SHA, the plain packing result, UTF8 and seeded address creation.
No successful Aspis address helper is an observation. -/
theorem marker_address21 (fixed : Fixed10) (pool master marker : solana_pubkey.Pubkey)
    (masterBytes digest seed : Array U8 32#usize) (value : Digest12)
    (hash : solana_hash.Hash) (text : Str)
    (canonical : CanonicalWords11 value)
    (bytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (packed : nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed)
    (obs : ObsMarkerAddress21 pool master marker masterBytes (digestEncoderBytes value) digest seed hash text) :
    nullifier.pool_v1_pair_forest_nullifier_marker_address pool master (digestEncoderBytes value) =
      .ok (.Ok (marker,seed)) := by
  have asref := fixed.2.2.2.2.2.2.2.2.1 master masterBytes bytes
  obtain ⟨sha,hashBytes,utf8,create⟩ := obs
  simp only [MarkerHashInput21] at sha
  simp [nullifier.pool_v1_pair_forest_nullifier_marker_address,decode_encoded2 value canonical,
    nullifier.pool_v1_pair_forest_marker_seed_v1,asref,sha,hashBytes,packed,
    nullifier.pool_v1_pair_forest_marker_seed_str_v1,utf8,create,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

/-- The program-owned branch uses the same zero image for classification
and recheck; no source account is reread with a changed result. -/
theorem marker_plan21 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo)
    (value : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (image : Array U8 208#usize) (seed : Array U8 32#usize)
    (g : Guard14) (r : Release14)
    (owner : (a 4).owner = pool) (signer : (a 4).is_signer = false)
    (writable : (a 4).is_writable = true) (executable : (a 4).executable = false)
    (different : (a 4).key ≠ (a 0).key)
    (bytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok value.pool)
    (encoded : aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker value = .ok (.Ok image))
    (address : nullifier.pool_v1_pair_forest_nullifier_marker_address pool (a 0).key
      (digestEncoderBytes value.nullifier) = .ok (.Ok ((a 4).key,seed)))
    (borrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok g,r))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice (zeroBytes3 (208#usize)))) :
    nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4) value =
      .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,image⟩) := by
  have ctor := fixed.2.1.1 (a 0).key value.pool bytes
  have zero := marker_zero20 fixed pool (a 4) g r owner signer writable executable borrow read
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp [nullifier.plan_pair_forest_nullifier_marker_consumption_v1,encoded,ctor,
    aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1.canonical_nullifier_encoding,
    digest_encoder_returns,address,zero,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,eqRow,different,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms marker_address21
#print axioms marker_plan21
end AspisRefine.BorrowFix21
end
