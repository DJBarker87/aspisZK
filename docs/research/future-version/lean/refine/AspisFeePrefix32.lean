import AspisFeeAccounts32
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.FeeL1 AspisRefine.Fee27 AspisRefine.Fee28
attribute [local instance] Classical.propDecidable

def ObsTokenPlan32 (pool token loader system : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (base : account_write.AccountCopyV1)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 11) = .ok (.Ok (g 11),r 11) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 11) = .ok (Array.to_slice MintImage14) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 12) = .ok (.Ok (g 12),r 12) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 12) =
    .ok (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) (2#u8)).copied_data.deref ∧
  solana_account_info.AccountInfo.try_borrow_data (a 13) = .ok (.Ok (g 13),r 13) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 13) =
    .ok (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) (0#u8)).copied_data.deref ∧
  solana_account_info.AccountInfo.data_is_empty (a 14) = .ok true ∧
  solana_pubkey.Pubkey.find_program_address (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0)) pool = .ok ((a 14).key,hints.vault_authority) ∧
  solana_pubkey.Pubkey.create_program_address (VaultSeeds18 (bytes 0) hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
  solana_sdk_ids.bpf_loader.id = .ok loader ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧ solana_sdk_ids.system_program.id = .ok system

def ObsPrepare32 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (payout : Array U8 32#usize) (back : Fin 19 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.TerminalInputsV1) (m : Array U8 384#usize) (c : Array U8 192#usize)
    (l : Array U8 768#usize) (p : Array U8 8256#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (balance : U64)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14) : Prop :=
  ObsLayout20 pool (V19 a) bytes inputs m c l p hints.current_page (Vg g) (Vg r) ∧
  ObsMarker21 pool (V19 a) (bytes 0) digest seed hash (Array.to_slice seed) (g 4) (r 4) ∧
  ObsTokenPlan32 pool token loader system a bytes hints base g r ∧
  solana_sdk_ids.system_program.id = .ok system ∧
  solana_sdk_ids.native_loader.id = .ok nativeLoader ∧
  solana_account_info.AccountInfo.impl.lamports (a 4) = .ok balance ∧
  solana_rent.Rent.is_exempt rent balance 208#usize = .ok true ∧
  ObsThen32 ∧
  solana_account_info.AccountInfo.try_borrow_data (a 16) = .ok (.Ok (g 16),r 16) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 16) =
    .ok (TokenImage10 base token (Head14 (bytes 11) payout) 0#u8).copied_data.deref ∧
  (∀ i ∈ ([11,12,16,14,15] : List (Fin 19)),
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a i) = .ok (a i,back i)) ∧
  vault.is_native_sol_identity_v1 inputs.master.identity = .ok false

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Exposes every plain image precursor before Obs, retaining one request,
checkpoint, lane and stored-bump CREATE. Source stages then follow in order. -/
theorem relative_prefix32
    (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 19 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (deployment registry authority binding profile release payout : Array U8 32#usize)
    (back : Fin 19 → solana_account_info.AccountInfo → Unit)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest : Array U8 32#usize) (hash : solana_hash.Hash) (base : account_write.AccountCopyV1)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1) (balance : U64)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14)
    (fixed : Fixed10) (closedLoad : ClosedLoad19) (closedMarker : ClosedMarker21)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (V19 (Accounts32 pool token loader system nativeLoader registryKey raw)) i) = .ok (bytes i))
    (payoutCtor : solana_pubkey.Pubkey.new_from_array payout = .ok (raw 16).key)
    (nonzero : ∀ b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release],
      NonzeroBytes18 b) (nextZero : hints.next_page = 0#u8)
    (payoutNonzero : NonzeroBytes18 payout)
    (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) :
    let a := Accounts32 pool token loader system nativeLoader registryKey raw
    ∃ (wire : Slice U8) (requestImage : Array U8 388#usize) (masterImage : Array U8 384#usize)
      (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize),
    inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery 1#u32 payout)⟩ ∧
    inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump ∧
    inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
    inputs.lane.lane_id = inputs.output_lane ∧ inputs.lane.lane_id.val < 8 ∧
    CanonicalWords11 inputs.lane.tree.root ∧ CanonicalNodes12 inputs.lane.tree.frontier ∧
    (∃ headBytes : Array U8 88#usize, ∃ tailBytes : Array U8 672#usize, Array.to_slice laneImage = LaneCounter10 headBytes tailBytes) ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok inputs.output_lane) ∧
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 inputs.request = .ok (.Ok requestImage) ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok checkpointImage) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    (pair_forest.require_delivery_carrier_v1 pool ((Accounts32 pool token loader system nativeLoader registryKey raw) 18) ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery 1#u32 payout)⟩ = .ok (.Ok ()) →
      ObsPrepare32 pool token loader system nativeLoader a bytes payout back inputs masterImage checkpointImage laneImage
      (Page20 (bytes 2) inputs.lane) hints digest seed hash base rent balance g r →
      pair_forest.load_terminal_inputs_v1 pool (Entry19 a) wire = .ok (.Ok inputs) ∧ inputs.hints = hints ∧
      pair_forest.prepare_terminal_marker_v1 solana pool (Entry19 a) inputs rent runtime =
        .ok (.Ok (Layout19 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,
          ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (.Spl (WPlan32 token a hints.vault_authority)),some (.Spl (FPlan32 token a hints.vault_authority)),none),runtime)) := by
  dsimp only
  let raw' := Raw22 registryKey (Vg raw)
  let a := Accounts32 pool token loader system nativeLoader registryKey raw
  have view : V19 a = Accounts20 pool token loader system nativeLoader raw' := v32_accounts _ _ _ _ _ _ _
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,key_acc32] using unique
  have uniqueRaw : Function.Injective (fun i => (raw' i).key) := by simpa only [raw',raw_key22,v19_eq_vg] using unique_v19 raw unique
  have systemRaw : (raw' 6).key = system := by simpa [raw',V19,Vg,Vi] using systemKey
  have tokenRaw : (raw' 15).key = token := by simpa [raw',V19,Vg,Vi] using tokenKey
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,wireBytes,checkpointEncoded,load⟩ :=
    load_relative22 (delivery := delivery) (fee := 1#u32) (payout := payout) (feeShape := ⟨by decide, by
      constructor
      · intro h; exact False.elim ((by decide : 1#u32 ≠ 0#u32) h)
      · intro h
        exact False.elim (payoutNonzero (by simpa [Array.to_slice,Array.repeat] using congrArg Slice.val h))⟩) pool token loader system raw' (bytes 18) (bytes 0) (bytes 11) (bytes 15)
      deployment registry authority binding (bytes 1) (bytes 13) profile release masterBump checkpointBump laneBump hints fixed closedLoad nonzero
  have nz : ∀ b ∈ [bytes 0,deployment,profile,release], NonzeroBytes18 b := by
    intro b hb; apply nonzero b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto
  obtain ⟨markerImage,encoded⟩ := closedMarker.1 _ (marker_valid21 (bytes 0) deployment profile release nz)
  obtain ⟨seed,packed,ascii⟩ := closedMarker.2 digest
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,markerImage,seed,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,
    wireBytes,checkpointEncoded,encoded,packed,ascii,?_⟩
  intro carrier obs
  obtain ⟨layoutObs,markerObs,tokenObs,systemId,nativeId,lamports,exempt,thenObs,payoutBorrow,payoutRead,clones,notNative⟩ := obs
  have oldObs : ObsLoad19 pool (Accounts19 pool token loader system raw') (bytes 18) (bytes 1)
      inputs masterImage checkpointImage laneImage (Vg g) (Vg r) := by
    simpa [ObsLoad19,ObsCheckpoint19,Accounts20] using (show ObsLoad19 pool (Accounts20 pool token loader system nativeLoader raw') (bytes 18) (bytes 1) inputs masterImage checkpointImage laneImage (Vg g) (Vg r) from by rw [← view]; exact layoutObs.1)
  have loaded : pair_forest.load_terminal_inputs_v1 pool (Entry19 a) wire = .ok (.Ok inputs) := by
    rw [load_reduce19,view,corrected_load20]; exact load (Vg g) (Vg r) oldObs
  have fields := load_fields20 pool (V19 a) wire (Array.to_slice requestImage) hints inputs
    (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) (by rw [← load_reduce19]; exact loaded)
  have withdrawal : inputs.withdrawal = true := by simpa only [requestEq] using fields.2
  have hasFee : inputs.has_fee = true := by
    have h := load_fee_flag20 pool (V19 a) wire (Array.to_slice requestImage) hints inputs
      (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) (by rw [← load_reduce19]; exact loaded)
    simp only [requestEq] at h
    simpa only [WithdrawalValue19,show (1#u32 != 0#u32) = true from by decide] using h
  have page := page_boundary20 fixed pool (V19 a) inputs.lane (bytes 2) hints.current_page (g 3) (r 3)
    (by simp [a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi]) (by simp [a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi])
    (by simp [a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi]) (by simp [a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi]) indexOne canonical layoutObs.2.1
  have page' : pair_forest.validate_lane_current_page pool (a 2) (a 3) inputs.lane true (some inputs.hints.current_page) =
      .ok (.Ok ⟨(a 2).key,0#u64,0#u64,2#u16⟩) := by rw [fields.1]; exact page
  have layout := layout_fee32 fixed pool a inputs.lane inputs.hints _ uniqueA indexOne
    (by rw [fields.1]; exact nextZero) thenObs page'
  have layout' : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry19 a) inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints =
      .ok (.Ok (Layout19 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)) := by simpa only [withdrawal,hasFee] using layout
  have masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have address := marker_address21 fixed pool (a 0).key (a 4).key (bytes 0) digest seed ZeroDigest11 hash
    (Array.to_slice seed) zero_canonical11 masterBytes packed markerObs.1
  have markerPlain := marker_plan21 fixed pool (V19 a) (MarkerPlain21 (bytes 0) deployment profile release) markerImage seed (g 4) (r 4)
    (by simp [a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi]) (by simp [a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi])
    (by simp [a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi]) (by simp [a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi])
    (by intro eq; have bad := congrArg Fin.val (uniqueA eq); norm_num at bad) masterBytes encoded address markerObs.2.1 markerObs.2.2
  have markerValue : MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery 1#u32 payout) =
      MarkerPlain21 (bytes 0) deployment profile release := by
    simp [MarkerValue20,MarkerPlain21,masterEq,checkpointEq,requestEq,CheckpointValue19,WithdrawalValue19,MasterValue12]
  have markerOk : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
      (MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery 1#u32 payout)) =
      .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩) := by rw [markerValue]; exact markerPlain
  obtain ⟨bm,rm,bv,rv,bd,rd,empty,authPda,vaultPda,loaderId,tokenId,systemId'⟩ := tokenObs
  have tokenKeyA : (a 15).key = token := by simpa [a] using tokenKey
  have ctor (i : Fin 18) : solana_pubkey.Pubkey.new_from_array (bytes ⟨i.val,by omega⟩) = .ok (V19 a i).key :=
    fixed.2.1.1 _ _ (by simpa [Key19] using returned ⟨i.val,by omega⟩)
  have tbytes : solana_pubkey.Pubkey.to_bytes token = .ok (bytes 15) := by
    have h : solana_pubkey.Pubkey.to_bytes (a 15).key = .ok (bytes 15) := returned 15
    rwa [tokenKeyA] at h
  have metaW : FiveMeta32 system token (a 11) (a 12) (a 13) (a 14) (a 15) := by
    simp [FiveMeta32,a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi,tokenKey]
  have metaF : FiveMeta32 system token (a 11) (a 12) (a 16) (a 14) (a 15) := by
    simp [FiveMeta32,a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi,tokenKey]
  have o15 : (a 15).owner = loader := by simp [a,Accounts32,Accounts22,Accounts20,Accounts19]
  have planned := withdrawal_plan32 fixed pool token loader system a (bytes 0) (bytes 11) (bytes 15) (bytes 13)
    (bytes 14) deployment registry authority binding profile release (bytes 18) delivery masterBump hints base
    (g 11) (g 12) (g 13) (r 11) (r 12) (r 13) 1#u32 payout uniqueA masterBytes tbytes
    (ctor 11) (ctor 13) (ctor 14) bm rm bv rv bd rd empty authPda vaultPda loaderId tokenId systemId' metaW o15 rent
  have fplanned := fee_plan32 fixed pool token loader system a back (bytes 0) (bytes 11) (bytes 15) (bytes 13)
    payout (bytes 14) deployment registry authority binding profile release (bytes 18) delivery masterBump hints base
    (g 11) (g 12) (g 16) (r 11) (r 12) (r 16) uniqueA clones masterBytes tbytes
    (ctor 11) (by simpa [a] using payoutCtor) (ctor 14) bm rm bv rv payoutBorrow payoutRead empty authPda vaultPda loaderId tokenId systemId' metaF o15 rent
  have planned' : pair_forest.plan_terminal_withdrawal_v1 pool (Entry19 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints false rent = .ok (.Ok (some (.Spl (WPlan32 token a hints.vault_authority)))) := by
    rw [fields.1,masterEq,requestEq]; exact planned
  have fplanned' : pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints inputs.withdrawal false rent = .ok (.Ok (.Spl (FRaw32 token a hints.vault_authority))) := by
    rw [fields.1,masterEq,requestEq,withdrawal]; exact fplanned
  have payer := payer_corrected20 fixed pool token loader system nativeLoader raw' systemRaw systemId nativeId
  have prepared := prepare_fee_from_plans32 fixed pool a inputs _ _ markerImage seed _ _ 1#u64 0#u64 rent runtime (bytes 0)
    (by rw [requestEq]) masterBytes notNative layout' payer markerOk planned' fplanned' (by change U64.checked_sub 2#u64 1#u64 = some 1#u64; decide) (by change U64.checked_sub 1#u64 1#u64 = some 0#u64; decide) (g 4) (r 4) balance
    (by simp [a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi]) (by simp [a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi])
    (by simp [a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi]) (by simp [a,Accounts32,Accounts22,Accounts20,Accounts19,V19,Vg,Vi])
    markerObs.2.1 markerObs.2.2 lamports exempt hasFee (by rw [requestEq]; exact carrier)
  exact ⟨loaded,fields.1,by simpa only [FRaw32,FPlan32,Plan32] using prepared⟩

#print axioms relative_prefix32
end AspisRefine.Fee32
end
