import AspisFeeCoherentGoal32
import AspisWithdrawCoherentWitness25
import AspisFeeComplete32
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

theorem relative_coherent32
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 19 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump rb eb : U8) (delay : U64) (hdelay : delay ≠ 0#u64) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Background32) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (slot : U64)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14) (back : Fin 19 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data))
    (delivery : Array U8 32#usize) (H : solana_hash.Hash)
    (hashes : H = hash → delivery = digest) :
    CoherentGoal32 pool token loader system nativeLoader raw deployment registry authority binding profile release masterBump checkpointBump laneBump rb eb delay hdelay hints background digest hash base rent runtime lamports rest slot g r back fixed total candidateC different verifierPool verifierToken unique systemKey tokenKey guards handles delivery H hashes := by
  unfold CoherentGoal32
  obtain ⟨registryKey,registryCtor,registryReturned⟩ := fixed.2.1.2 registry
  let a := Accounts32 pool token loader system nativeLoader registryKey raw
  obtain ⟨bytes,returned,_⟩ := select_key_table19 fixed.2.1 total (Key19 pool (V19 a))
  obtain ⟨zero,zeroCtor,_⟩ := fixed.2.1.2 ZeroKeyBytes20
  obtain ⟨payout,payoutReturned⟩ := total (a 16).key
  have payoutCtor : solana_pubkey.Pubkey.new_from_array payout = .ok (raw 16).key := by
    simpa [a] using fixed.2.1.1 _ _ payoutReturned
  refine ⟨registryKey,bytes,zero,payout,registryCtor,registryReturned,zeroCtor,returned,payoutReturned,?_⟩
  obtain ⟨closedLoad,closedMarker,closedValues,closedTag⟩ := closed_groups25
  intro nonzero nextZero
  have nz (b) (hb : b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9,payout]) := nonzero b hb
  obtain ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,requestEq,masterEq,checkpointEq,laneMaster,indexOne,
    laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,prepared⟩ :=
    relative_prefix32 (delivery := delivery) pool token loader system nativeLoader registryKey raw bytes deployment registry authority binding profile release payout back
      masterBump checkpointBump laneBump hints digest hash base rent runtime (lamports (a 4).lamports) g r
      fixed closedLoad closedMarker unique systemKey tokenKey returned payoutCtor
      (by
      intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact nonzero _ (by simp)) nextZero (nonzero payout (by simp))
  obtain ⟨ri,ei,decodedR,decodedE⟩ := (AspisRefine.PoolHash4.registry_images_largest_domain4 fixed.2.2.2.2.1 (bytes 0) (bytes 9)
    authority binding profile release rb eb delay
    (by
      intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> exact nonzero _ (by simp))).mpr hdelay
  obtain ⟨result,next,nextImage,resultImage,nextIndex,against,nextOk,nextEncoded,resultEncoded,resultDecoded⟩ :=
    continuation_values_final22c (delivery := delivery) (fee := 1#u32) (payout := payout) (feeShape := ⟨by decide, by
      constructor
      · intro h; exact False.elim ((by decide : 1#u32 ≠ 0#u32) h)
      · intro h; exact False.elim (nonzero payout (by simp) (by simpa [Array.to_slice,Array.repeat] using congrArg Slice.val h))⟩) fixed candidateC closedValues (bytes 0) (bytes 1) (bytes 2) deployment (bytes 13)
      inputs.lane inputs.output_lane
      (by
      intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact nonzero _ (by simp))
      laneMaster laneRange indexOne canonical nodes routed
  have tagImage := closedTag inputs.request (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery 1#u32 payout) requestImage
    (by rw [requestEq]) requestEncoded
  have tag : wire.val[5]? = some (2#u8) := by
    rw [wireBytes]
    simpa only [List.getElem?_append,requestImage.length_eq,UScalar.ofNatCore_val_eq,
      show (5:Nat) < 388 from by decide,ite_true] using tagImage
  let images := FullImages32 (background a bytes payout wire) m c l (Page20 (bytes 2) inputs.lane) ri ei token base bytes payout
  let dispatch := Dispatch22 (V19 a) requestImage
  let verified := VerifiedImage21 result nextImage resultImage
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,key_acc32] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,data_acc32] using handles
  have master : inputs.master.identity.pool = bytes 0 := by rw [masterEq]; rfl
  have mint : inputs.master.identity.asset_mint = bytes 11 := by rw [masterEq]; rfl
  have checkpoint : inputs.checkpoint.master = bytes 0 := by rw [checkpointEq]; rfl
  have consistent := obs_consistent32 fixed pool token loader system nativeLoader zero registryKey a bytes registry payout images inputs hints
    profile release rb eb digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 1#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) payout) 1#u8) markerImage H delivery
    uniqueA guards handlesA returned registryReturned payoutReturned zeroCtor master mint checkpoint laneMaster
    (by simp [images,FullImages32,Lift32,ViewImages32,FullImages22,PrefixImages21]) nextIndex hashes
  refine ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,ri,ei,result,nextImage,resultImage,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,decodedR,decodedE,nextIndex,
    consistent,allocation_consistent22 result nextImage resultImage,?_⟩
  intro carrier carried cloneRow obs
  have completed := complete_observed32 (delivery := delivery) pool token loader system nativeLoader registryKey raw bytes deployment registry authority binding profile release payout
    masterBump checkpointBump rb eb delay hints (background a bytes payout wire) wire requestImage m c l inputs markerImage digest seed hash base rent runtime lamports rest
    g r back ri ei result next nextImage resultImage slot fixed unique handles different verifierPool verifierToken tokenKey registryCtor returned payoutCtor
    (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢
        rcases hb with rfl | rfl | rfl <;> simp)
    requestEq masterEq checkpointEq counter requestEncoded tag (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) decodedR decodedE against nextOk nextEncoded resultEncoded resultDecoded (prepared carrier)
    carried cloneRow obs
  exact ⟨completed,obs.1.1.1.2.2.2.2.1.2.2.2⟩

#print axioms relative_coherent32
end AspisRefine.Fee32
end
