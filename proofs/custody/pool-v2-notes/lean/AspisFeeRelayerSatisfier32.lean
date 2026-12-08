import AspisFeeSatisfier32
import AspisFeeCoherent32
import AspisFeeL1Statement30
import AspisFeeObsConsistent32
import AspisWithdrawCoherentWitness22
import AspisPoolHashWithdrawBundle4
import AspisPoolHashRegistryCorrected4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix25 AspisRefine.FeeL1 AspisRefine.Fee27 AspisRefine.Fee28
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment

/-- Relative satisfier for the v2 relayer-shaped fee withdrawal: one unit plus fee one,
two-unit vault, zero decimals, 19 metas, 344-byte v2 carrier (136-byte change ciphertext),
and the selected terminal wire in the constructed instructions-sysvar image. -/
theorem fee_satisfier32
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 19 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump rb eb : U8) (delay : U64) (hdelay : delay ≠ 0#u64) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 19 → Slice U8)
    (carrierAuthority carrierPool proof requestHash change : Array U8 32#usize) (f0 : U8)
    (cipher : Array U8 136#usize) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (slot : U64)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14) (back : Fin 19 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (row : AspisRefine.Carrier26.OptionTry26)
    (ser : Bool → Bool → Array U8 32#usize → List U8) (msgSigner msgWritable : Fin 19 → Bool)
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data))
    (delivery : Array U8 32#usize) (H : solana_hash.Hash)
    (hashes : H = hash → delivery = digest) :
    SatisfierGoal32 pool token loader system nativeLoader raw deployment registry authority binding profile release masterBump checkpointBump laneBump rb eb delay hdelay hints (CarrierBackground32 background carrierAuthority carrierPool proof requestHash change f0 cipher ser) digest hash base rent runtime lamports rest slot g r back fixed total candidateC thenRow row ser msgSigner msgWritable different verifierPool verifierToken unique systemKey tokenKey guards handles delivery H hashes :=
  relative_whole_and_consistent32 pool token loader system nativeLoader raw deployment registry authority binding profile release masterBump checkpointBump laneBump rb eb delay hdelay hints (CarrierBackground32 background carrierAuthority carrierPool proof requestHash change f0 cipher ser) digest hash base rent runtime lamports rest slot g r back fixed total candidateC thenRow row ser msgSigner msgWritable different verifierPool verifierToken unique systemKey tokenKey guards handles delivery H hashes

#print axioms fee_satisfier32
end AspisRefine.Fee32
end
