import AspisV2ObsConsistent37
import AspisWithdrawComplete25
import AspisWithdrawComplete22

/-! Round 37, item 3 (completion). The V2 analogues of `Obs22`, `VerifierConclusion22`, `Completed22`,
`verifier_invoke22` and `complete_observed25`, over `AccountsTwoLoader36`, `MasterValueV2_36`, `FullImagesV2_36`,
`dispatch_v2_36` and `obs_registry_auth_v2_36`. The execution tail (verify, settle, write, handler, antecedent) is
the round 22 code unchanged: those stages are generic in the tuple and read account 9 only through its key and the
metadata facts supplied here. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix37
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix35 AspisRefine.BorrowFix36
open AspisRefine.BorrowFix1 AspisRefine.Payment
open AspisRefine.BorrowFix25 (EntryValueV2_25)
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def VerifierConclusionV2_37 (a : Fin 18 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (reported : solana_pubkey.Pubkey)
    (returnedBytes : alloc.vec.Vec U8) (entry : EntryValueV2_25) : Prop :=
  dispatch.selected_verifier = (a 9).key ∧
  solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok entry.verifier_program ∧
  reported = dispatch.selected_verifier ∧
  account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) =
    .ok (.Ok (some (reported,returnedBytes))) ∧
  (VerifierInstruction18 a dispatch).program_id = dispatch.selected_verifier ∧
  (VerifierInstruction18 a dispatch).data = dispatch.request_bytes ∧
  (VerifierInstruction18 a dispatch).accounts.val =
    [⟨(a 10).key,false,false⟩,⟨(a 0).key,false,false⟩,⟨(a 1).key,false,false⟩,
      ⟨(a 2).key,false,false⟩,⟨(a 7).key,false,false⟩,⟨(a 8).key,false,false⟩,⟨(a 16).key,false,false⟩]


/-- One common execution's source stages, whole antecedent, and exact
registered verifier observation. This is a conclusion, never a hypothesis. -/
def CompletedV2_37 (pool token : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (images : Fin 18 → Slice U8) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (base : account_write.AccountCopyV1) (bytes : Fin 19 → Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (entry : EntryValueV2_25) (entryImage : Array U8 320#usize)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14) (bump : U8) : Prop :=
  let plan := Plan21 token a bump
  let marker : nullifier.PlannedPairForestNullifierMarkerV1 := ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
  let append := PageAppend12 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root)
  let root := WitnessRoot22 pool a wire (Cells18 a images) lamports rest dispatch plan verified marker append
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
  SourceSites18 pool a wire slot rent runtime runtime inputs ⟨(a 2).key,0#u64,0#u64,2#u16⟩ marker plan verified dispatch append ∧
  pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)
    inputs.lane verified markerImage none = .ok (.Ok ()) ∧
  WithdrawAntecedent18 pool token a wire slot rent runtime runtime (Cells18 a images) lamports root
    (EntryInstruction22 pool a wire) 1#usize 1#usize 1 ∧
  VerifierConclusionV2_37 a dispatch (a 9).key (⟨Array.to_slice verified.result_bytes⟩ : alloc.vec.Vec U8) entry ∧
  solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok (g 8),r 8) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 8) = .ok (Array.to_slice entryImage) ∧
  aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2 (Array.to_slice entryImage) = .ok (.Ok entry)


theorem verifier_invoke_v2_37 (fixed : Fixed10)
    (a : Fin 18 → solana_account_info.AccountInfo) (legacy upgradeable : solana_pubkey.Pubkey)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (result : TerminalResult18)
    (bytes : Array U8 792#usize) (back : Fin 18 → solana_account_info.AccountInfo → Unit)
    (unique : Function.Injective (fun i => (a i).key))
    (selected : dispatch.selected_verifier = (a 9).key)
    (metadata : (a 9).owner = upgradeable ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true)
    (transport : (a 10).is_signer = false ∧ (a 10).is_writable = false ∧ (a 10).executable = false ∧
      (a 16).owner = (a 9).key ∧ (a 16).is_signer = false ∧ (a 16).is_writable = false ∧ (a 16).executable = false)
    (legacyId : solana_sdk_ids.bpf_loader.id = .ok legacy)
    (upgradeableId : solana_sdk_ids.bpf_loader_upgradeable.id = .ok upgradeable)
    (decoded : aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice bytes) = .ok (.Ok result))
    (clones : ObsVerifierClones22 a back) (call : ObsVerifierCall22 a dispatch bytes)
    (allocation : alloc.vec.Vec.into_boxed_slice alloc.alloc.Global
      (⟨Array.to_slice bytes⟩ : alloc.vec.Vec U8) = .ok (Array.to_slice bytes)) :
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
      .ok (.Ok ⟨result,Array.to_slice bytes⟩,()) := by
  have program := verifier_program_v2_36 fixed a legacy upgradeable metadata legacyId upgradeableId
  have trans := verifier_transport21 fixed a unique transport
  have distinct := checkpoint_distinct21 fixed a unique
  have metas := fixed.2.2.1
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metas
  have c10 := clones 10 (by simp)
  have c0 := clones 0 (by simp)
  have c1 := clones 1 (by simp)
  have c2 := clones 2 (by simp)
  have c7 := clones 7 (by simp)
  have c8 := clones 8 (by simp)
  have c16 := clones 16 (by simp)
  have c9 := clones 9 (by simp)
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold ObsVerifierCall22 VerifierInstruction18 VerifierInfos18 at call
  rw [selected] at call
  have width : aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES = .ok 792#usize := by
    unfold aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES
      aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES
      aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_PAYLOAD_BYTES
    rw [AspisRefine.Parser.usize_mul_result 3#usize 32#usize 96#usize (by decide)]
    simp only [bind_ok]
    rw [AspisRefine.Parser.usize_add_result 8#usize 96#usize 104#usize (by decide),
      AspisRefine.Parser.usize_add_result 8#usize 680#usize 688#usize (by decide)]
    simp only [bind_ok]
    exact AspisRefine.Parser.usize_add_result 104#usize 688#usize 792#usize (by decide)
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
  rw [selected,program]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  rw [trans]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  rw [distinct]
  simp only [Array.to_slice,Array.make_val] at call decoded allocation
  simp [Registry18,VerifierCheckpoint18,Slice.len,Slice.index_usize,metas.2,c10,c0,c1,c2,c7,c8,c16,c9,
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1,
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1,
    call,selected,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,eqRow,
    Array.to_slice,Array.make_val,alloc.slice.Slice.into_vec,alloc.vec.Vec.len,alloc.vec.Vec.val,alloc.vec.Vec.deref,
    width,bytes.length_eq,
    decoded,allocation,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]


theorem nz_subset37 {l₁ l₂ : List (Array U8 32#usize)} (sub : l₁ ⊆ l₂)
    (nz : ∀ b ∈ l₂, NonzeroBytes18 b) : ∀ b ∈ l₁, NonzeroBytes18 b := fun b hb => nz b (sub hb)

/-- Finite primitive SDK/runtime observations of the V2 branch. The registry group is `ObsRegistryV2_36`. -/
def ObsV2_37 (pool token loader system nativeLoader registryKey upgradeable : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (m : Array U8 384#usize) (c : Array U8 192#usize)
    (l : Array U8 768#usize) (ri : Array U8 256#usize) (ei : Array U8 320#usize)
    (images : Fin 18 → Slice U8) (profile release registry binding loaderBytes pdR pdE hashR hashE : Array U8 32#usize)
    (rb rpb eb epb : U8) (generation delay activation : U64)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (digest seed : Array U8 32#usize)
    (hash : solana_hash.Hash) (base : account_write.AccountCopyV1) (rent : solana_rent.Rent)
    (lamports : PoolCellLamports) (g : Fin 18 → Guard14) (r : Fin 18 → Release14)
    (back : Fin 18 → solana_account_info.AccountInfo → Unit)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (markerImage : Array U8 208#usize) : Prop :=
  ObsPrepare21 pool token loader system nativeLoader a bytes inputs m c l (Page20 (bytes 2) inputs.lane)
    hints digest seed hash base rent (lamports (a 4).lamports) g r ∧
  ObsRegistryV2_36 a registryKey upgradeable (bytes 0) binding registry (bytes 9) profile release loaderBytes pdR pdE hashR hashE
    rb rpb eb epb generation delay activation ri ei g r ∧
  ObsVerifierClones22 a back ∧ ObsVerifierCall22 a dispatch verified.result_bytes ∧
  alloc.vec.Vec.into_boxed_slice alloc.alloc.Global (⟨Array.to_slice verified.result_bytes⟩ : alloc.vec.Vec U8) =
    .ok verified.authenticated.exact_bytes ∧
  ObsSigned21 token a (bytes 0) hints.vault_authority
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) back ∧
  ObsWrites21 a verified.next_lane_image (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root) markerImage ∧
  (∀ i, solana_account_info.AccountInfo.data_len (a i) = .ok (Slice.len (images i))) ∧
  (∀ i, solana_account_info.AccountInfo.data_is_empty (a i) = .ok (decide ((images i).val = []))) ∧
  (∀ i, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lamports (a i).lamports)) ∧
  processor.runtime_stack_height_v1 = .ok 1#usize ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok 1#usize ∧
  solana_program.program.set_return_data (Array.to_slice verified.result_bytes) = .ok ()

theorem complete_observed_v2_37 {delivery : Array U8 32#usize}
    (pool token loader upgradeable system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (deployment registry binding profile release loaderBytes pdR pdE hashR hashE : Array U8 32#usize)
    (masterBump checkpointBump rb rpb eb epb : U8) (generation delay activation : U64)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 18 → Slice U8) (wire : Slice U8) (requestImage : Array U8 388#usize)
    (m : Array U8 384#usize) (c : Array U8 192#usize) (l : Array U8 768#usize)
    (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (digest seed : Array U8 32#usize)
    (hash : solana_hash.Hash) (base : account_write.AccountCopyV1) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14) (back : Fin 18 → solana_account_info.AccountInfo → Unit)
    (result : TerminalResult18) (next : Lane12)
    (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize) (slot : U64)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (raw i).key))
    (handles : Function.Injective (fun i => (raw i).data))
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (tokenKey : (raw 15).key = token)
    (registryCtor : solana_pubkey.Pubkey.new_from_array registry = .ok registryKey)
    (registryBack : solana_pubkey.Pubkey.to_bytes registryKey = .ok registry)
    (loaderBack : solana_pubkey.Pubkey.to_bytes upgradeable = .ok loaderBytes)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool (AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw) i) = .ok (bytes i))
    (nonzero : ∀ b ∈ [bytes 0,bytes 9,registry,binding,profile,release,loaderBytes,pdR,pdE,hashR,hashE], NonzeroBytes18 b)
    (hslot : activation ≤ slot) (positive : delay ≠ 0#u64)
    (requestEq : inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩)
    (masterEq : inputs.master = MasterValueV2_36 (bytes 0) (bytes 11) (bytes 15) deployment registry binding 1#u32 masterBump)
    (checkpointEq : inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump)
    (counter : ∃ headBytes : Array U8 88#usize, ∃ tailBytes : Array U8 672#usize, Array.to_slice l = LaneCounter10 headBytes tailBytes)
    (requestEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 inputs.request = .ok (.Ok requestImage))
    (tag : wire.val[5]? = some (2#u8))
    (splitOk : pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok (Array.to_slice requestImage,hints)))
    (against : aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common22 (bytes 0) (bytes 1) (bytes 2) deployment inputs.lane inputs.output_lane result)
        (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)) result = .ok (.Ok ()))
    (nextOk : pair_forest.next_pair_forest_lane_v1 inputs.lane result = .ok (.Ok next))
    (nextEncoded : pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage))
    (resultEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok resultImage))
    (resultDecoded : aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 (Array.to_slice resultImage) = .ok (.Ok result))
    (prepared : let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
      ObsPrepare21 pool token loader system nativeLoader a bytes inputs m c l (Page20 (bytes 2) inputs.lane)
        hints digest seed hash base rent (lamports (a 4).lamports) g r →
      pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧ inputs.hints = hints ∧
      pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
        .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,
          ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (.Spl (Plan21 token a hints.vault_authority)),none,none),runtime)) :
    let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
    let images := FullImagesV2_36 (registryV2Image35 (bytes 0) binding registry loaderBytes pdR hashR rb rpb generation delay) (entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes pdE hashE binding eb epb activation)
      (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
    AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
    ObsV2_37 pool token loader system nativeLoader registryKey upgradeable a bytes inputs m c l (registryV2Image35 (bytes 0) binding registry loaderBytes pdR hashR rb rpb generation delay) (entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes pdE hashE binding eb epb activation) images
      profile release registry binding loaderBytes pdR pdE hashR hashE rb rpb eb epb generation delay activation
      hints digest seed hash base rent lamports g r back dispatch verified markerImage →
    CompletedV2_37 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified
      (EntryV2Value35 (bytes 0) (bytes 9) profile release loaderBytes pdE hashE binding eb epb activation)
      (entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes pdE hashE binding eb epb activation) g r hints.vault_authority := by
  dsimp only
  let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
  let ri := registryV2Image35 (bytes 0) binding registry loaderBytes pdR hashR rb rpb generation delay
  let ei := entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes pdE hashE binding eb epb activation
  let images := FullImagesV2_36 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
  let verified := VerifiedImage21 result nextImage resultImage
  let dispatch := Dispatch22 a requestImage
  intro carried cloneRow obs
  obtain ⟨obsPrepare,obsRegistry,clones,call,allocation,signed,writes,lengths,empty,balances,height,top,returnSet⟩ := obs
  obtain ⟨loaded,hintsEq,preparedOk⟩ := prepared obsPrepare
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,two_loader_key36] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,two_loader_data36] using handles
  have tokenKeyA : (a 15).key = token := by simpa only [a,two_loader_key36] using tokenKey
  have metadata := two_loader_verifier36 pool token loader upgradeable system nativeLoader registryKey raw
  have transportAndRest := two_loader_metadata36 pool token loader upgradeable system nativeLoader registryKey raw
  have transport := transportAndRest.1
  have readonly := transportAndRest.2.1
  have entry := transportAndRest.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,legacyId,tokenId,_⟩ := obsPrepare.2.2.1
  have upgradeableId := obsRegistry.1
  have hr : NonzeroBytes18 registry := nonzero registry (by simp)
  have hb : NonzeroBytes18 binding := nonzero binding (by simp)
  have auth := obs_registry_auth_v2_36 fixed a registryKey upgradeable (a 9).key (bytes 0) registry binding (bytes 9) profile release
    loaderBytes pdR pdE hashR hashE rb rpb eb epb generation delay activation slot hslot positive
    (nz_subset37 (by simp [List.cons_subset]) nonzero)
    (nz_subset37 (by simp [List.cons_subset]) nonzero)
    registryBack (returned 9) g r readonly (returned 0) registryCtor (fixed.2.1.1 _ _ (returned 9)) loaderBack obsRegistry
  have dispatched := dispatch_v2_36 fixed pool loader upgradeable a (bytes 18) (bytes 0) (bytes 9) registry binding profile release
    loaderBytes generation (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery) slot requestImage uniqueA hr hb
    (returned 18) (returned 0) (returned 9) metadata transport entry legacyId upgradeableId loaderBack
    (by rw [←requestEq]; exact requestEncoded) auth
  have dispatched' : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch) := by
    rw [requestEq,masterEq]; exact dispatched
  have invoked := verifier_invoke_v2_37 fixed a loader upgradeable dispatch result resultImage back uniqueA rfl metadata transport
    legacyId upgradeableId resultDecoded clones call allocation
  have kb0 : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have kb1 : solana_pubkey.Pubkey.to_bytes (a 1).key = .ok (bytes 1) := returned 1
  have kb2 : solana_pubkey.Pubkey.to_bytes (a 2).key = .ok (bytes 2) := returned 2
  have commonOk : pair_forest.terminal_common_box_v1 (a 0).key (a 1).key (a 2).key inputs.master inputs.checkpoint
      inputs.lane inputs.output_lane result =
      .ok (Common22 (bytes 0) (bytes 1) (bytes 2) deployment inputs.lane inputs.output_lane result) := by
    simp [pair_forest.terminal_common_box_v1,kb0,kb1,kb2,masterEq,checkpointEq,
      MasterValueV2_36,masterValueV2_36,CheckpointValue19,Common22,lift,bind_tc_eq]
  have validated : pair_forest.validate_authenticated_terminal_result_v1 (a 0).key (a 1).key (a 2).key
      inputs.master inputs.checkpoint inputs.lane inputs.output_lane inputs.request result = .ok (.Ok ()) := by
    simp only [pair_forest.validate_authenticated_terminal_result_v1,commonOk,bind_ok,requestEq,
      pair_forest.withdrawal_terminal_statement_box_v1,against,core.result.Result.map_err]
  have checked := verify_from_calls22 pool a inputs slot dispatch result next nextImage resultImage dispatched' invoked validated nextOk nextEncoded resultEncoded
  have settled := settle21 fixed token a hints.vault_authority uniqueA tokenKeyA base _ _ (bytes 0) (bytes 11) (bytes 14) (bytes 13)
    back runtime (returned 0) (fixed.2.1.1 _ _ (returned 11)) (fixed.2.1.1 _ _ (returned 14))
    (fixed.2.1.1 _ _ (returned 13)) tokenId rfl rfl pool signed
  have wrote := writes21 a inputs.lane verified markerImage l (Page20 (bytes 2) inputs.lane) g r
    obsPrepare.1.1.2.2.2.2.2.1 obsPrepare.1.1.2.2.2.2.2.2.1 obsPrepare.1.2.1.1 obsPrepare.1.2.1.2.1
    obsPrepare.2.1.2.1 obsPrepare.2.1.2.2 writes
  have handler := handler_from_stages22 pool a wire slot rent runtime inputs
    ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩ (Plan21 token a hints.vault_authority) verified loaded preparedOk checked settled wrote returnSet
  have appendOk := page_append_two12 (⟨(a 2).key,0#u64,0#u64,2#u16⟩ : history.RootPageHeaderV1)
    result.verified_afterstate.next_root (digestEncoderBytes result.verified_afterstate.next_root) rfl (digest_encoder_returns _)
  have sites : SourceSites18 pool a wire slot rent runtime runtime inputs ⟨(a 2).key,0#u64,0#u64,2#u16⟩
      ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩ (Plan21 token a hints.vault_authority) verified dispatch
      (PageAppend12 (digestEncoderBytes result.verified_afterstate.next_root)) :=
    ⟨loaded,preparedOk,rfl,dispatched',checked,settled,appendOk⟩
  have flagFields := load_fields20 pool a wire (Array.to_slice requestImage) hints inputs splitOk loaded
  have flagOk : inputs.withdrawal = true := by simpa only [requestEq] using flagFields.2
  have whole := antecedent_from_source22 pool token a wire slot rent runtime images lamports rest base inputs _
    ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩ (Plan21 token a hints.vault_authority) verified dispatch
    (PageAppend12 (digestEncoderBytes result.verified_afterstate.next_root)) (bytes 0) (bytes 11) (bytes 14) (bytes 13)
    fixed uniqueA handlesA different
    (by simpa only [a,two_loader_key36] using verifierPool)
    (by simpa only [a,two_loader_key36] using verifierToken)
    (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19]) tag flagOk
    (by simpa [images,ri,ei,FullImagesV2_36,PrefixImages21,LayoutImages20,LoadImages19] using counter)
    (by simp [-List.reduceReplicate,images,ri,ei,FullImagesV2_36,PrefixImages21,zeroBytes3,Array.to_slice])
    (by simp [images,ri,ei,FullImagesV2_36,PrefixImages21]) (by simp [images,ri,ei,FullImagesV2_36,PrefixImages21]) sites
    (by rw [hintsEq]) (returned 0) carried cloneRow lengths empty balances signed.2 tokenId height top handler
  have decodedE := entry_v2_decode35 fixed.2.2.2.2.1 (bytes 0) (bytes 9) profile release loaderBytes pdE hashE binding eb epb activation
    (nz_subset37 (by simp [List.cons_subset]) nonzero)
  refine ⟨sites,wrote,whole,?_,obsRegistry.2.2.2.1,obsRegistry.2.2.2.2.1,decodedE⟩
  exact ⟨rfl,returned 9,rfl,call,rfl,rfl,by simp [VerifierInstruction18,alloc.vec.Vec.val]⟩

#print axioms verifier_invoke_v2_37
#print axioms complete_observed_v2_37
end AspisRefine.BorrowFix37
end
