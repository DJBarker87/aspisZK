# Round 15 full statements

Before: the complete round-14 final statement below has the explicit `closed : Closed14` binder. After: the complete new source below has the identical statement with that binder removed and POOL-HASH proof terms supplied. Quantifiers, carriers, conditional observation boundary and conclusions are unchanged.

## Before

Source: `lean/refine/AspisDepositRelativeWitness14.lean:31`.

```lean
theorem relative_whole_and_consistent14
    (pool token loader vaultAuthority : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality14 : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (unique : Function.Injective (fun i => (raw i).key))
    (tokenKey : (raw 7).key = token) (nonzeroKeys : NonzeroKeyDomain14 token raw)
    (dataHandlesDistinct14 : Function.Injective (fun i => (raw i).data))
    (refGuardsDistinct14 : Function.Injective g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) (closed : Closed14) :
    let a := Accounts13 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize) (pageImage : Array U8 8256#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    let images := EntryImages14 token base bytes masterImage laneImage pageImage
    let cells := Cells14 a images
    let root := WitnessRoot10 pool token a cells lamports base rest (Head14 (bytes 3) (bytes 4))
      (Head14 (bytes 3) (bytes 5)) inputs.next_lane_image rootBytes
    ObsConsistent13 pool token loader vaultAuthority zero a bytes images g r lamports back inputs rootBytes
      (SourceCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump ∧
    (∀ i, cells (a i).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero a i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs14 pool token loader vaultAuthority a (bytes 0) (bytes 1) (bytes 3) (bytes 2) (bytes 4) (bytes 5)
       pageBump vaultBump authorityBump masterImage laneImage pageImage rootBytes inputs cells lamports base g r back →
     HandlerSuccess10 pool a rent runtime runtime ∧ HypothesesExceptHandler10 pool token a cells lamports root)
```

## After and supporting instances

Source: `lean/refine/AspisDepositRelativeWitness15.lean`; source_sha256 `b531fd7ca0449353d2ef127744f33c86a747457e770af8cedd9712af97871951`.

```lean
import AspisDepositRelativeWitness14
import AspisPoolHashPrepare3
import AspisPoolHashEntry3
import AspisPoolHashMasterDecode3
import AspisPoolHashPageDecode3
import AspisPoolHashNote2
import AspisPoolHashDepositLane2
import AspisPoolHashSingleOutput2
import AspisPoolHashDigestEncoding2
import AspisPoolHashRootLocation2
import AspisPoolHashRequest14

/-! Consumer: Layer 2 through deposit_layer2_plug11. Round 15 removes
all Closed computation hypotheses from the round-14 relative witness.
The conclusion, domains and conditional SDK observations are unchanged. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix15
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix14 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Each target is proved at its original row-relative type. Prepare uses
the certified emitted table; neither false unrestricted target is assumed. -/
theorem closed_targets15 : Closed14 :=
  ⟨master_codec3,note_commitment_success,deposit_lane_success,
    single_output_success,entry_lane_codec3,prepare_append3,digest_encoding_success,
    page_image_decodes3,root_location_success⟩

/-- Any table returned by the emitted fixed-table term has the certified
empty chain. In particular both occurrences identified by load_relative14
refer to this table, rather than an arbitrary canonical table. -/
theorem fixed_empty_chain15 (empty : EmptyRoots12)
    (returned : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) :
    CanonicalNodes12 empty ∧ EmptyChain3 empty := by
  obtain ⟨table,success,canonical,chain⟩ := fixed_pair_empty_chain3
  have equal := Result.ok_injective (success.symm.trans returned)
  subst table
  exact ⟨canonical,chain⟩

/-- The unchanged witness wire is inside the corrected request domain.
The request bytes are identified by the already proved encoder equation. -/
theorem request_wire_decodes15 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    ∃ request, pair_forest.decode_pair_forest_deposit_instruction_v1 OneData10 = .ok (.Ok request) ∧
      request.owner_key = ZeroDigest11 ∧ request.salt = ZeroDigest11 ∧ request.amount = 1#u32 := by
  obtain ⟨bytes,request,encoded,_,decoded,owner,salt,amount⟩ :=
    request_codec14 row ZeroDigest11 ZeroDigest11 (1#u32)
      zero_canonical11 zero_canonical11 (by decide) (by decide)
  have equal := Result.ok_injective (encoded.symm.trans request_wire13)
  subst bytes
  exact ⟨request,decoded,owner,salt,amount⟩

/-- Same relative execution and independent finite observation check as
round 14, with every Closed premise supplied by POOL-HASH theorems.
Candidate rows A/B and the conditional adopted-row observations remain
explicit. This proves no clause of the Layer 1 statement. -/
theorem relative_whole_and_consistent15
    (pool token loader vaultAuthority : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality14 : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (unique : Function.Injective (fun i => (raw i).key))
    (tokenKey : (raw 7).key = token) (nonzeroKeys : NonzeroKeyDomain14 token raw)
    (dataHandlesDistinct14 : Function.Injective (fun i => (raw i).data))
    (refGuardsDistinct14 : Function.Injective g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts13 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize) (pageImage : Array U8 8256#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    let images := EntryImages14 token base bytes masterImage laneImage pageImage
    let cells := Cells14 a images
    let root := WitnessRoot10 pool token a cells lamports base rest (Head14 (bytes 3) (bytes 4))
      (Head14 (bytes 3) (bytes 5)) inputs.next_lane_image rootBytes
    ObsConsistent13 pool token loader vaultAuthority zero a bytes images g r lamports back inputs rootBytes
      (SourceCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump ∧
    (∀ i, cells (a i).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero a i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs14 pool token loader vaultAuthority a (bytes 0) (bytes 1) (bytes 3) (bytes 2) (bytes 4) (bytes 5)
       pageBump vaultBump authorityBump masterImage laneImage pageImage rootBytes inputs cells lamports base g r back →
     HandlerSuccess10 pool a rent runtime runtime ∧ HypothesesExceptHandler10 pool token a cells lamports root) := by
  exact relative_whole_and_consistent14 pool token loader vaultAuthority raw
    deployment registry authority binding masterBump laneBump pageBump vaultBump authorityBump
    base rest rent runtime lamports g r back fixed keyReturnTotality14 programsDifferent unique
    tokenKey nonzeroKeys dataHandlesDistinct14 refGuardsDistinct14 nonzeroBindings chunks closed_targets15

#print axioms closed_targets15
#print axioms fixed_empty_chain15
#print axioms request_wire_decodes15
#print axioms relative_whole_and_consistent15
end AspisRefine.BorrowFix15
end
```
