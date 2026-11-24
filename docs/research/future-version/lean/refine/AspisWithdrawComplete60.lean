import AspisWithdrawComplete52
import AspisWithdrawObservations60
import AspisWithdrawObsConsistent53
import AspisWithdrawPage53
import AspisWithdrawGeneral60
import AspisPoolHashRequestDecode2

/-! Round 56, part 1f. `complete_observed53` with the digests separated and the destination owner field `o` (with `ownerKey`, `ownerCtor`: the owner key the emitted parser constructs from it; the signed settlement's delta check does not compare it). The proof is the round 53 proof with `settle60` and `PrefixImages60`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix60
open AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix47 AspisRefine.PoolHash52 AspisRefine.PoolHash4 AspisRefine.BorrowFix52
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
local notation "hostRuntime" => pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
/-- One common execution's source stages, whole antecedent, and exact
registered verifier observation. This is a conclusion, never a hypothesis. -/
def Completed60 (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (images : Fin 17 → Slice U8) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (base : account_write.AccountCopyV1) (bytes : Fin 18 → Array U8 32#usize) (o : Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (entry : EntryValue21) (entryImage : Array U8 192#usize)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (bump : U8) : Prop :=
  let plan := Plan21 token a bump
  let marker : nullifier.PlannedPairForestNullifierMarkerV1 := ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
  let append := PageAppend52 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root)
  let root := WitnessRoot22 pool a wire (Cells18 a images) lamports rest dispatch plan verified marker append
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) o) 1#u8)
  SourceSites18 pool a wire slot rent runtime runtime inputs ⟨(a 2).key,0#u64,0#u64,3#u16⟩ marker plan verified dispatch append ∧
  pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 ⟨(a 2).key,0#u64,0#u64,3#u16⟩)
    inputs.lane verified markerImage none = .ok (.Ok ()) ∧
  WithdrawAntecedent18 pool token a wire slot rent runtime runtime (Cells18 a images) lamports root
    (EntryInstruction22 pool a wire) 1#usize 1#usize 2 ∧
  VerifierConclusion22 a dispatch (a 9).key (⟨Array.to_slice verified.result_bytes⟩ : alloc.vec.Vec U8) entry ∧
  solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok (g 8),r 8) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 8) = .ok (Array.to_slice entryImage) ∧
  aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice entryImage) = .ok (.Ok entry)

theorem complete_observed60 (seq : U64) (lseq : Array U64 8#usize) (nx : U64) (mlast : Array U64 8#usize) (seqB : seq.val ≤ 1048576) (lseqB : ∀ n ∈ lseq.val, n.val ≤ 1048576) (nxNZ : nx ≠ 0#u64) (mlastB : ∀ n ∈ mlast.val, n.val ≤ 1048576) (masterCodec : MasterCodecGoal60) (anr nul chg ckr rtr p0 : Digest12) (hg : ckr = anr)
    (anrC : CanonicalWords11 anr) (nulC : CanonicalWords11 nul) (chgC : CanonicalWords11 chg) (ckrC : CanonicalWords11 ckr) (rtrC : CanonicalWords11 rtr) (p0C : CanonicalWords11 p0)
    (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize) (o : Array U8 32#usize) (ownerKey : solana_pubkey.Pubkey)
    (ownerCtor : solana_pubkey.Pubkey.new_from_array o = .ok ownerKey)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (prev : Digest12) (masterBump checkpointBump rb eb : U8) (delay : U64) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (wire : Slice U8) (requestImage : Array U8 320#usize)
    (m : Array U8 384#usize) (c : Array U8 192#usize) (l : Array U8 768#usize)
    (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (digest seed : Array U8 32#usize)
    (hash : solana_hash.Hash) (base : account_write.AccountCopyV1) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (ri : Array U8 128#usize) (ei : Array U8 192#usize) (result : TerminalResult18) (next : Lane12)
    (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize) (slot : U64)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (raw i).key))
    (handles : Function.Injective (fun i => (raw i).data))
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (tokenKey : (raw 15).key = token)
    (registryCtor : solana_pubkey.Pubkey.new_from_array registry = .ok registryKey)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (Accounts22 pool token loader system nativeLoader registryKey raw) i) = .ok (bytes i))
    (nonzero : ∀ b ∈ [registry,authority,binding], NonzeroBytes18 b)
    (requestEq : inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue60 seq anr nul chg (bytes 0) deployment (bytes 13))⟩)
    (masterEq : inputs.master = MasterValue60 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump nx mlast )
    (checkpointEq : inputs.checkpoint = CheckpointValue60 seq lseq ckr (bytes 0) deployment checkpointBump)
    (counter : ∃ headBytes : Array U8 88#usize, ∃ tailBytes : Array U8 672#usize, Array.to_slice l = LaneCounter52 headBytes tailBytes)
    (requestEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 inputs.request = .ok (.Ok requestImage))
    (tag : wire.val[5]? = some (2#u8))
    (decodedR : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
      .ok (.Ok (AspisRefine.PoolHash4.RegistryDelay4 (bytes 0) authority binding rb delay)))
    (decodedE : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
      .ok (.Ok (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb)))
    (against : aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common60 seq ckr 3#u64 (bytes 0) (bytes 1) (bytes 2) deployment inputs.lane inputs.output_lane result)
        (WithdrawalValue60 seq anr nul chg (bytes 0) deployment (bytes 13))) result = .ok (.Ok ()))
    (nextOk : pair_forest.next_pair_forest_lane_v1 inputs.lane result = .ok (.Ok next))
    (nextEncoded : pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage))
    (resultEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok resultImage))
    (resultDecoded : aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 (Array.to_slice resultImage) = .ok (.Ok result))
    (prepared : let a := Accounts22 pool token loader system nativeLoader registryKey raw
      ObsPrepare60 nul pool token loader system nativeLoader a bytes o inputs m c l (Page53 p0 (bytes 2) prev inputs.lane)
        hints digest seed hash base rent (lamports (a 4).lamports) g r →
      pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧ inputs.hints = hints ∧
      pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
        .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,3#u16⟩,
          ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (Plan21 token a hints.vault_authority),none),runtime)) :
    let a := Accounts22 pool token loader system nativeLoader registryKey raw
    let images := FullImages22 ri ei (PrefixImages60 background m c l (Page53 p0 (bytes 2) prev inputs.lane) token base bytes o)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
    AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
    Obs60 nul p0 prev pool token loader system nativeLoader registryKey a bytes o inputs m c l ri ei images profile release rb eb
      hints digest seed hash base rent lamports g r back dispatch verified markerImage →
    Completed60 pool token a wire slot rent runtime images lamports rest base bytes o inputs markerImage seed dispatch verified
      (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority := by
  dsimp only
  let a := Accounts22 pool token loader system nativeLoader registryKey raw
  let images := FullImages22 ri ei (PrefixImages60 background m c l (Page53 p0 (bytes 2) prev inputs.lane) token base bytes o)
  let verified := VerifiedImage21 result nextImage resultImage
  let dispatch := Dispatch22 a requestImage
  intro carried cloneRow obs
  obtain ⟨obsPrepare,obsRegistry,clones,call,allocation,signed,writes,lengths,empty,balances,height,top,returnSet⟩ := obs
  obtain ⟨loaded,hintsEq,preparedOk⟩ := prepared obsPrepare
  obtain ⟨br,rr,be,re,findR,findE⟩ := obsRegistry
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,Accounts22,corrected_key20,raw_key22] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,Accounts22,corrected_data20,raw_data22] using handles
  have tokenKeyA : (a 15).key = token := by simpa only [a,Accounts22,corrected_key20,raw_key22] using tokenKey
  have metadata : (a 9).owner = loader ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true := by
    simp [a,Accounts22,Accounts20,Accounts19]
  have transport : (a 10).is_signer = false ∧ (a 10).is_writable = false ∧ (a 10).executable = false ∧
      (a 16).owner = (a 9).key ∧ (a 16).is_signer = false ∧ (a 16).is_writable = false ∧ (a 16).executable = false := by
    simp [a,Accounts22,Accounts20,Accounts19,Raw22]
  have readonly : (a 7).owner = registryKey ∧ (a 8).owner = registryKey ∧
      (a 7).is_signer = false ∧ (a 8).is_signer = false ∧ (a 7).is_writable = false ∧ (a 8).is_writable = false ∧
      (a 7).executable = false ∧ (a 8).executable = false := by simp [a,Accounts22,Accounts20,Accounts19,Raw22]
  have entry : ∀ i ∈ ([0,1,2] : List (Fin 17)), (a i).owner = pool ∧ (a i).executable = false ∧ (a i).is_signer = false := by
    intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [a,Accounts22,Accounts20,Accounts19]
  obtain ⟨_,_,_,_,_,_,_,_,_,loaderId,tokenId,_⟩ := obsPrepare.2.2.1
  have auth := AspisRefine.BorrowFix25.registry_auth25 fixed a registryKey (bytes 0) (bytes 9) registry authority binding profile release rb eb delay ri ei slot g r
    nonzero readonly (returned 0) registryCtor decodedR decodedE br rr be re findR findE
  have dispatched := dispatch22 fixed pool loader a (bytes 17) (bytes 0) (bytes 9) registry authority binding profile release
    (WithdrawalValue60 seq anr nul chg (bytes 0) deployment (bytes 13)) slot requestImage uniqueA (returned 17) (returned 0) (returned 9)
    metadata transport entry loaderId (by rw [←requestEq]; exact requestEncoded) auth
  have dispatched' : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch) := by
    rw [requestEq,masterEq]; exact dispatched
  have invoked := verifier_invoke22 fixed a loader dispatch result resultImage back uniqueA rfl metadata transport loaderId resultDecoded clones call allocation
  have kb0 : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have kb1 : solana_pubkey.Pubkey.to_bytes (a 1).key = .ok (bytes 1) := returned 1
  have kb2 : solana_pubkey.Pubkey.to_bytes (a 2).key = .ok (bytes 2) := returned 2
  have commonOk : pair_forest.terminal_common_box_v1 (a 0).key (a 1).key (a 2).key inputs.master inputs.checkpoint
      inputs.lane inputs.output_lane result =
      .ok (Common60 seq ckr 3#u64 (bytes 0) (bytes 1) (bytes 2) deployment inputs.lane inputs.output_lane result) := by
    simp [pair_forest.terminal_common_box_v1,kb0,kb1,kb2,masterEq,checkpointEq,
      MasterValue60,CheckpointValue60,Common60,lift,bind_tc_eq]
  have validated : pair_forest.validate_authenticated_terminal_result_v1 (a 0).key (a 1).key (a 2).key
      inputs.master inputs.checkpoint inputs.lane inputs.output_lane inputs.request result = .ok (.Ok ()) := by
    simp only [pair_forest.validate_authenticated_terminal_result_v1,commonOk,bind_ok,requestEq,
      pair_forest.withdrawal_terminal_statement_box_v1,against,core.result.Result.map_err]
  have checked := verify_from_calls52 pool a inputs slot dispatch result next nextImage resultImage dispatched' invoked validated nextOk nextEncoded resultEncoded
  have settled := settle60 fixed token a hints.vault_authority uniqueA tokenKeyA base _ _ (bytes 0) (bytes 11) (bytes 14) o
    back runtime (returned 0) (fixed.2.1.1 _ _ (returned 11)) (fixed.2.1.1 _ _ (returned 14))
    ownerKey ownerCtor tokenId rfl rfl signed
  have wrote := writes52 a inputs.lane verified markerImage l (Page53 p0 (bytes 2) prev inputs.lane) g r
    obsPrepare.1.1.2.2.2.2.2.1 obsPrepare.1.1.2.2.2.2.2.2.1 obsPrepare.1.2.1.1 obsPrepare.1.2.1.2.1
    obsPrepare.2.1.2.1 obsPrepare.2.1.2.2 writes
  have handler := handler_from_stages52 pool a wire slot rent runtime inputs
    ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩ (Plan21 token a hints.vault_authority) verified loaded preparedOk checked settled wrote returnSet
  have appendOk := page_append_three52 (⟨(a 2).key,0#u64,0#u64,3#u16⟩ : history.RootPageHeaderV1)
    result.verified_afterstate.next_root (digestEncoderBytes result.verified_afterstate.next_root) rfl (digest_encoder_returns _)
  have sites : SourceSites18 pool a wire slot rent runtime runtime inputs ⟨(a 2).key,0#u64,0#u64,3#u16⟩
      ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩ (Plan21 token a hints.vault_authority) verified dispatch
      (PageAppend52 (digestEncoderBytes result.verified_afterstate.next_root)) :=
    ⟨loaded,preparedOk,rfl,dispatched',checked,settled,appendOk⟩
  have whole := antecedent_from_source52 pool token a wire slot rent runtime images lamports rest base inputs _
    ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩ (Plan21 token a hints.vault_authority) verified dispatch
    (PageAppend52 (digestEncoderBytes result.verified_afterstate.next_root)) (bytes 0) (bytes 11) (bytes 14) o
    fixed uniqueA handlesA different
    (by simpa only [a,Accounts22,corrected_key20,raw_key22] using verifierPool)
    (by simpa only [a,Accounts22,corrected_key20,raw_key22] using verifierToken)
    (by simp [a,Accounts22,Accounts20,Accounts19]) tag
    (by simpa [images,FullImages22,PrefixImages60,PrefixImages21,LayoutImages20,LoadImages19] using counter)
    (by simp [-List.reduceReplicate,images,FullImages22,PrefixImages60,PrefixImages21,zeroBytes3,Array.to_slice])
    (by simp [images,FullImages22,PrefixImages60,PrefixImages21]) (by simp [images,FullImages22,PrefixImages60,PrefixImages21]) sites
    (by rw [hintsEq]) (returned 0) carried cloneRow lengths empty balances signed.2 tokenId height top handler
  refine ⟨sites,wrote,whole,?_,be,re,decodedE⟩
  exact ⟨rfl,returned 9,rfl,call,rfl,rfl,by simp [VerifierInstruction18,alloc.vec.Vec.val]⟩

#print axioms complete_observed60
end AspisRefine.BorrowFix60
end
