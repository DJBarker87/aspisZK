import E2EPortHNightSha
import AspisPoolHashMarkerPack4

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisV8R19.MemoizedProgramLaw

def markerParts (masterBytes : Slice U8) (nf : DigestBytes) : Parts :=
  Array.to_slice (Array.make 3#usize
    [Array.to_slice nullifier.POOL_V1_PAIR_FOREST_MARKER_SEED_DOMAIN,
      masterBytes, Array.to_slice nf])

/-- The marker seed helper has one direct hashv site. Borrowing the master
bytes precedes the query, and packing consumes its answer. -/
def markerSeed (master : solana_pubkey.Pubkey) (nf : DigestBytes) : Trace DigestBytes :=
  (Trace.lift (solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master)).bind fun bytes =>
    (query (markerParts bytes nf)).bind fun answer =>
      Trace.lift (nullifier.pack_pool_v1_pair_forest_marker_seed_v1 answer)

theorem markerSeed_sdk (master : solana_pubkey.Pubkey) (nf : DigestBytes) :
    outcome sdkDigest (markerSeed master nf) =
      nullifier.pool_v1_pair_forest_marker_seed_v1 master nf := by
  unfold markerSeed nullifier.pool_v1_pair_forest_marker_seed_v1
  simp only [outcome_bind, outcome_lift, outcome_query, markerParts, lift, bind_ok,
    sdkDigest]
  simp only [Aeneas.Std.bind_assoc]

/-- The single reached query is logged even if the SDK fails or packing
rejects. The return value remains the translated marker pack. -/
theorem markerSeed_reached (digest : Parts → Result DigestBytes)
    (master : solana_pubkey.Pubkey) (masterBytes : Slice U8) (nf : DigestBytes)
    (borrow : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master = .ok masterBytes) :
    eval digest (markerSeed master nf) =
      ([(markerParts masterBytes nf, digest (markerParts masterBytes nf))],
        do
          let bytes ← digest (markerParts masterBytes nf)
          nullifier.pack_pool_v1_pair_forest_marker_seed_v1 bytes) := by
  apply Prod.ext
  · unfold markerSeed
    rw [borrow]
    change (_ :: _) = _
    simp only [Trace.lift, AspisV8R19.OracleProgramOps.bind]
    rcases AspisE2E.PoolCostF.result_trichotomy (digest (markerParts masterBytes nf)) with
      ⟨bytes, h⟩ | ⟨e, h⟩ | h <;> simp [h, eval]
  · simp only [markerSeed, outcome_bind, outcome_lift, outcome_query, borrow,
      bind_ok]

theorem markerSeed_oracle_nonempty (H : Oracle)
    (master : solana_pubkey.Pubkey) (masterBytes : Slice U8) (nf : DigestBytes)
    (borrow : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master = .ok masterBytes) :
    ∃ seed, eval H (oracleProgram (markerSeed master nf)) =
      ([(flatten (markerParts masterBytes nf), H (flatten (markerParts masterBytes nf)))],
        .ok seed) := by
  rw [oracleProgram_eval, markerSeed_reached _ _ _ _ borrow]
  obtain ⟨seed, packed, _⟩ :=
    AspisRefine.PoolHash4.marker_pack4 (bytesOf (H (flatten (markerParts masterBytes nf))))
  refine ⟨seed, ?_⟩
  simp only [List.map_cons, List.map_nil, bind_ok, packed]

#print axioms markerSeed_sdk
#print axioms markerSeed_reached
#print axioms markerSeed_oracle_nonempty

end AspisE2E.PortH.Night.Sha
