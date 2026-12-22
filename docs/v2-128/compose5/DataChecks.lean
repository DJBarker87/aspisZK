import compose5.Seed
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample V2.Compose.Step3.Pool

open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open V2.Refine.Iff.Fixture
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h

structure PageCalls : Prop where
  asRef : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 2).key =
    .ok (address 2).to_slice
  addressOk : derived s h 3 pageSeeds

def SeedHash : Prop := ∃ d, AspisV2Pool.solana_sha256_hasher.hashv
    (Array.make 3#usize [NULLIFIER_MARKER_24_SEED_DOMAIN.to_slice,pk_master.to_slice,
      serialBytes.to_slice]).to_slice = .ok d ∧
    AspisV2Pool.solana_hash.Hash.to_bytes d = .ok seedDigest

theorem markerData (o : Operations s h) (sha : SeedHash) : SeedData s h := by
  obtain ⟨_,hash,bytes⟩ := sha
  refine ⟨readSerial,?_⟩
  unfold pool_v1_pair_forest_marker_seed_24
  simp only [lift,bind_ok,o.spl.asRef,hash,bytes,packed]

theorem pageData (eq : PoolPubkeyEqRow) (calls : PageCalls s h) : Page s h :=
  ⟨calls.asRef,calls.addressOk,pageChecked s eq⟩

#print axioms markerData
#print axioms pageData
end V2.Compose.Step3.Capture
