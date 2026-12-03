import AspisFeeObservations32
import AspisFeeAntecedent32
import AspisWithdrawRegistryAuth25
import AspisWithdrawObservations22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.FeeL1 AspisRefine.Fee27 AspisRefine.Fee28
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
local notation "hostRuntime" => pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
/-- One common execution's source stages, whole antecedent, and exact
registered verifier observation. This is a conclusion, never a hypothesis. -/
def Completed32 (pool token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (images : Fin 19 → Slice U8) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (base : account_write.AccountCopyV1) (bytes : Fin 19 → Array U8 32#usize)
    (payout : Array U8 32#usize) (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (entry : EntryValue21) (entryImage : Array U8 192#usize)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14) (bump : U8) : Prop :=
  let plan := WPlan32 token a bump
  let fplan := FPlan32 token a bump
  let marker : nullifier.PlannedPairForestNullifierMarkerV1 := ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
  let append := PageAppend12 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root)
  let root := WitnessRoot32 pool a wire (Cells19 a images) lamports rest dispatch plan fplan verified marker append
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 1#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) payout) 1#u8)
  SourceSites19 pool a wire slot rent runtime runtime inputs ⟨(a 2).key,0#u64,0#u64,2#u16⟩ marker plan fplan verified dispatch append ∧
  pair_forest.write_terminal_accounts_v1 (Entry19 a) (Layout19 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)
    inputs.lane verified markerImage none = .ok (.Ok ()) ∧
  FeeAntecedent19 pool token a wire slot rent runtime runtime (Cells19 a images) lamports root
    (EntryInstruction32 pool a wire) 1#usize 1#usize 1 ∧
  VerifierConclusion22 (V19 a) dispatch (a 9).key (⟨Array.to_slice verified.result_bytes⟩ : alloc.vec.Vec U8) entry ∧
  solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok (g 8),r 8) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 8) = .ok (Array.to_slice entryImage) ∧
  aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice entryImage) = .ok (.Ok entry)

theorem complete_observed32 {delivery : Array U8 32#usize}
    (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 19 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (deployment registry authority binding profile release payout : Array U8 32#usize)
    (masterBump checkpointBump rb eb : U8) (delay : U64) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 19 → Slice U8) (wire : Slice U8) (requestImage : Array U8 388#usize)
    (m : Array U8 384#usize) (c : Array U8 192#usize) (l : Array U8 768#usize)
    (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (digest seed : Array U8 32#usize)
    (hash : solana_hash.Hash) (base : account_write.AccountCopyV1) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14) (back : Fin 19 → solana_account_info.AccountInfo → Unit)
    (ri : Array U8 128#usize) (ei : Array U8 192#usize) (result : TerminalResult18) (next : Lane12)
    (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize) (slot : U64)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (raw i).key))
    (handles : Function.Injective (fun i => (raw i).data))
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (tokenKey : (raw 15).key = token)
    (registryCtor : solana_pubkey.Pubkey.new_from_array registry = .ok registryKey)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (V19 (Accounts32 pool token loader system nativeLoader registryKey raw)) i) = .ok (bytes i))
    (payoutCtor : solana_pubkey.Pubkey.new_from_array payout = .ok (raw 16).key)
    (nonzero : ∀ b ∈ [registry,authority,binding], NonzeroBytes18 b)
    (requestEq : inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery 1#u32 payout)⟩)
    (masterEq : inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump)
    (checkpointEq : inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump)
    (counter : ∃ headBytes : Array U8 88#usize, ∃ tailBytes : Array U8 672#usize, Array.to_slice l = LaneCounter10 headBytes tailBytes)
    (requestEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 inputs.request = .ok (.Ok requestImage))
    (tag : wire.val[5]? = some (2#u8))
    (splitOk : pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok (Array.to_slice requestImage,hints)))
    (decodedR : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
      .ok (.Ok (AspisRefine.PoolHash4.RegistryDelay4 (bytes 0) authority binding rb delay)))
    (decodedE : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
      .ok (.Ok (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb)))
    (against : aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common22 (bytes 0) (bytes 1) (bytes 2) deployment inputs.lane inputs.output_lane result)
        (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery 1#u32 payout)) result = .ok (.Ok ()))
    (nextOk : pair_forest.next_pair_forest_lane_v1 inputs.lane result = .ok (.Ok next))
    (nextEncoded : pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage))
    (resultEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok resultImage))
    (resultDecoded : aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 (Array.to_slice resultImage) = .ok (.Ok result))
    (prepared : let a := Accounts32 pool token loader system nativeLoader registryKey raw
      ObsPrepare32 pool token loader system nativeLoader a bytes payout back inputs m c l (Page20 (bytes 2) inputs.lane)
        hints digest seed hash base rent (lamports (a 4).lamports) g r →
      pair_forest.load_terminal_inputs_v1 pool (Entry19 a) wire = .ok (.Ok inputs) ∧ inputs.hints = hints ∧
      pair_forest.prepare_terminal_marker_v1 solana pool (Entry19 a) inputs rent runtime =
        .ok (.Ok (Layout19 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,
          ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (.Spl (WPlan32 token a hints.vault_authority)),some (.Spl (FPlan32 token a hints.vault_authority)),none),runtime)) :
    let a := Accounts32 pool token loader system nativeLoader registryKey raw
    let images := FullImages32 background m c l (Page20 (bytes 2) inputs.lane) ri ei token base bytes payout
    let dispatch := Dispatch22 (V19 a) requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells19 a images) →
    AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
    Obs32 pool token loader system nativeLoader registryKey a bytes payout inputs m c l ri ei images profile release rb eb
      hints digest seed hash base rent lamports g r back dispatch verified markerImage →
    Completed32 pool token a wire slot rent runtime images lamports rest base bytes payout inputs markerImage seed dispatch verified
      (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority := by
  dsimp only
  let a := Accounts32 pool token loader system nativeLoader registryKey raw
  let images := FullImages32 background m c l (Page20 (bytes 2) inputs.lane) ri ei token base bytes payout
  let verified := VerifiedImage21 result nextImage resultImage
  let dispatch := Dispatch22 (V19 a) requestImage
  intro carried cloneRow obs
  obtain ⟨obsPrepare,obsRegistry,clones,call,allocation,signedW,signedF,writes,lengths,empty,balances,height,top,returnSet⟩ := obs
  obtain ⟨loaded,hintsEq,preparedOk⟩ := prepared obsPrepare
  obtain ⟨br,rr,be,re,findR,findE⟩ := obsRegistry
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,key_acc32] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,data_acc32] using handles
  have tokenKeyA : (a 15).key = token := by simpa only [a,key_acc32] using tokenKey
  have metadata : (V19 a 9).owner = loader ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true := by
    simp [V19,a,Accounts32,Accounts22,Accounts20,Accounts19,Vg,Vi]
  have transport : (a 10).is_signer = false ∧ (a 10).is_writable = false ∧ (a 10).executable = false ∧
      (a 17).owner = (a 9).key ∧ (a 17).is_signer = false ∧ (a 17).is_writable = false ∧ (a 17).executable = false := by
    simp [V19,a,Accounts32,Accounts22,Accounts20,Accounts19,Raw22,Vg,Vi]
  have readonly : (a 7).owner = registryKey ∧ (a 8).owner = registryKey ∧
      (a 7).is_signer = false ∧ (a 8).is_signer = false ∧ (a 7).is_writable = false ∧ (a 8).is_writable = false ∧
      (a 7).executable = false ∧ (a 8).executable = false := by simp [V19,a,Accounts32,Accounts22,Accounts20,Accounts19,Raw22,Vg,Vi]
  have entry : ∀ i ∈ ([0,1,2] : List (Fin 18)), (V19 a i).owner = pool ∧ (V19 a i).executable = false ∧ (V19 a i).is_signer = false := by
    intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [V19,a,Accounts32,Accounts22,Accounts20,Accounts19,Vg,Vi]
  obtain ⟨_,_,_,_,_,_,_,_,_,loaderId,tokenId,_⟩ := obsPrepare.2.2.1
  have auth := AspisRefine.BorrowFix25.registry_auth25 fixed (V19 a) registryKey (bytes 0) (bytes 9) registry authority binding profile release rb eb delay ri ei slot (Vg g) (Vg r)
    nonzero readonly (returned 0) registryCtor decodedR decodedE br rr be re findR findE
  have dispatched := dispatch22 fixed pool loader (V19 a) (bytes 18) (bytes 0) (bytes 9) registry authority binding profile release
    (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery 1#u32 payout) slot requestImage (unique_v19 a uniqueA) (returned 18) (returned 0) (returned 9)
    metadata transport entry loaderId (by rw [←requestEq]; exact requestEncoded) auth
  have dispatched' : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 (V19 a)) (a 9) (a 10) (VerifierCheckpoint18 (V19 a)) inputs.request slot = .ok (.Ok dispatch) := by
    rw [requestEq,masterEq]; exact dispatched
  have invoked := verifier_invoke22 fixed (V19 a) loader dispatch result resultImage (Vg back) (unique_v19 a uniqueA) rfl metadata transport loaderId resultDecoded clones call allocation
  have kb0 : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have kb1 : solana_pubkey.Pubkey.to_bytes (a 1).key = .ok (bytes 1) := returned 1
  have kb2 : solana_pubkey.Pubkey.to_bytes (a 2).key = .ok (bytes 2) := returned 2
  have commonOk : pair_forest.terminal_common_box_v1 (a 0).key (a 1).key (a 2).key inputs.master inputs.checkpoint
      inputs.lane inputs.output_lane result =
      .ok (Common22 (bytes 0) (bytes 1) (bytes 2) deployment inputs.lane inputs.output_lane result) := by
    simp [pair_forest.terminal_common_box_v1,kb0,kb1,kb2,masterEq,checkpointEq,
      MasterValue12,CheckpointValue19,Common22,lift,bind_tc_eq]
  have validated : pair_forest.validate_authenticated_terminal_result_v1 (a 0).key (a 1).key (a 2).key
      inputs.master inputs.checkpoint inputs.lane inputs.output_lane inputs.request result = .ok (.Ok ()) := by
    simp only [pair_forest.validate_authenticated_terminal_result_v1,commonOk,bind_ok,requestEq,
      pair_forest.withdrawal_terminal_statement_box_v1,against,core.result.Result.map_err]
  have checked := verify_from_calls32 pool a inputs slot dispatch result next nextImage resultImage dispatched' invoked validated nextOk nextEncoded resultEncoded
  have settled := settle_withdrawal32 fixed token runtime a uniqueA tokenKeyA tokenId base
    (bytes 0) (bytes 11) (bytes 14) (bytes 13) hints.vault_authority back _ _
    (returned 0) (fixed.2.1.1 _ _ (returned 11)) (fixed.2.1.1 _ _ (returned 14))
    (fixed.2.1.1 _ _ (returned 13)) rfl rfl pool signedW
  have feeSettled := settle_fee32 fixed token runtime a uniqueA tokenKeyA tokenId base
    (bytes 0) (bytes 11) (bytes 14) payout hints.vault_authority back _ _
    (returned 0) (fixed.2.1.1 _ _ (returned 11)) (fixed.2.1.1 _ _ (returned 14))
    (by simpa [a] using payoutCtor) rfl rfl pool signedF
  have wrote := writes32 a inputs.lane verified markerImage l (Page20 (bytes 2) inputs.lane) g r
    obsPrepare.1.1.2.2.2.2.2.1 obsPrepare.1.1.2.2.2.2.2.2.1 obsPrepare.1.2.1.1 obsPrepare.1.2.1.2.1
    obsPrepare.2.1.2.1 obsPrepare.2.1.2.2 writes
  have flagFields := load_fields20 pool (V19 a) wire (Array.to_slice requestImage) hints inputs splitOk
    (by rw [← load_reduce19]; exact loaded)
  have withdrawal : inputs.withdrawal = true := by simpa only [requestEq] using flagFields.2
  have handler := handler_from_stages32 pool a wire slot rent runtime inputs
    ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩ (WPlan32 token a hints.vault_authority) (FPlan32 token a hints.vault_authority) verified loaded preparedOk checked settled (by rw [withdrawal]; exact feeSettled) wrote returnSet
  have appendOk := page_append_two12 (⟨(a 2).key,0#u64,0#u64,2#u16⟩ : history.RootPageHeaderV1)
    result.verified_afterstate.next_root (digestEncoderBytes result.verified_afterstate.next_root) rfl (digest_encoder_returns _)
  have sites : SourceSites19 pool a wire slot rent runtime runtime inputs ⟨(a 2).key,0#u64,0#u64,2#u16⟩
      ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩ (WPlan32 token a hints.vault_authority) (FPlan32 token a hints.vault_authority) verified dispatch
      (PageAppend12 (digestEncoderBytes result.verified_afterstate.next_root)) :=
    ⟨loaded,preparedOk,rfl,dispatched',checked,settled,feeSettled,appendOk⟩
  have whole := antecedent_from_source32 pool token a wire slot rent runtime images lamports rest base inputs _
    ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩ (WPlan32 token a hints.vault_authority) (FPlan32 token a hints.vault_authority) verified dispatch
    (PageAppend12 (digestEncoderBytes result.verified_afterstate.next_root)) (bytes 0) (bytes 11) (bytes 14) (bytes 13) payout
    fixed uniqueA handlesA different
    (by simpa only [a,key_acc32] using verifierPool)
    (by simpa only [a,key_acc32] using verifierToken)
    (by simp [V19,a,Accounts32,Accounts22,Accounts20,Accounts19,Vg,Vi]) tag
    (by simpa [images,FullImages32,Lift32,ViewImages32,FullImages22,PrefixImages21,LayoutImages20,LoadImages19] using counter)
    (by simp [-List.reduceReplicate,images,FullImages32,Lift32,ViewImages32,FullImages22,PrefixImages21,zeroBytes3,Array.to_slice])
    (by simp [images,FullImages32,Lift32,ViewImages32,FullImages22,PrefixImages21]) (by simp [images,FullImages32,Lift32,ViewImages32,FullImages22,PrefixImages21])
    (by simp [images,FullImages32,Lift32]) sites
    (by rw [hintsEq]) (by rw [hintsEq]) (returned 0) carried cloneRow lengths empty balances signedW.2 signedF.2 tokenId height top handler
  refine ⟨sites,wrote,whole,?_,be,re,decodedE⟩
  exact ⟨rfl,returned 9,rfl,call,rfl,rfl,by simp [VerifierInstruction18,alloc.vec.Vec.val]⟩

#print axioms complete_observed32
end AspisRefine.Fee32
end
