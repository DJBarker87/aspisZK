import AspisV2Load37
import AspisWithdrawRelativePrefix22
import AspisWithdrawRelativePrepare21
import AspisWithdrawJointTail21

/-! Round 37, item 1 (prefix chain). The round 22 prefix over the two-loader tuple `AccountsTwoLoader36` and the V2
master: `token_plan37` is `token_plan21` and `relative_prefix37` is `relative_prefix22`, each with the tuple and the
master replaced. Reused unchanged: `load_local20` (the load reads only accounts 0, 1, 2), `load_fields20`,
`page_boundary20`, `layout_from_page20`, the marker stages and `prepare_from_plan21` (all generic in the tuple),
and `payer_corrected20` (accounts 5 and 6 equal their `Accounts20` values). Only account 9's owner differs from the
round 22 tuple; none of these stages reads it. -/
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
attribute [local instance] Classical.propDecidable

-- Matching the local account abbreviation to its fixed metadata requires
-- transparent elaboration; this changes no reduction or resource limit.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem token_plan37 (fixed : Fixed10)
    (pool token loader upgradeable system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (deployment registry binding profile release : Array U8 32#usize)
    (masterBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (base : account_write.AccountCopyV1) (g : Fin 18 → Guard14) (r : Fin 18 → Release14)
    (unique : Function.Injective (fun i => (raw i).key)) (tokenKey : (raw 15).key = token)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw) i) = .ok (bytes i))
    (rent : solana_rent.Rent)
    (obs : ObsTokenPlan21 pool token loader system (AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw)
      bytes hints base g r) (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) :
    let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
    pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0)
      (MasterValueV2_36 (bytes 0) (bytes 11) (bytes 15) deployment registry binding 1#u32 masterBump)
      ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ 11#usize hints false rent =
      .ok (.Ok (some (.Spl (Plan21 token a hints.vault_authority)))) := by
  dsimp only
  let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
  change pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0)
    (MasterValueV2_36 (bytes 0) (bytes 11) (bytes 15) deployment registry binding 1#u32 masterBump)
    ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ 11#usize hints false rent =
    .ok (.Ok (some (.Spl (Plan21 token a hints.vault_authority))))
  have uniqueA : Function.Injective (fun i => (a i).key)  := by simpa only [a,two_loader_key36] using unique
  have ctor (i : Fin 18) : solana_pubkey.Pubkey.new_from_array (bytes ⟨i.val,by omega⟩) = .ok (a i).key :=
    fixed.2.1.1 _ _ (by simpa [Key19,a] using returned ⟨i.val,by omega⟩)
  have masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have tbytes : solana_pubkey.Pubkey.to_bytes token = .ok (bytes 15) := by
    have value : solana_pubkey.Pubkey.to_bytes (a 15).key = .ok (bytes 15) := returned 15
    simpa only [a,two_loader_key36,tokenKey] using value
  have asref := fixed.2.2.2.2.2.2.2.2.1 _ _ masterBytes
  obtain ⟨bm,rm,bv,rv,bd,rd,empty,authPda,vaultPda,loaderId,tokenId,systemId⟩ := obs
  have eqRow := fixed.1
  have combinator := fixed.2.2.2.2.2.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  have sourceParse := token_parses14 base token (a 11).key (a 14).key (bytes 11) (bytes 14) 1#u8 (ctor 11) (ctor 14)
  have destParse := token_parses14 base token (a 11).key (a 13).key (bytes 11) (bytes 13) 0#u8 (ctor 11) (ctor 13)
  have programOk : processor.require_token_program_account (a 15) = .ok (.Ok ()) := by
    simp [processor.require_token_program_account,processor.supported_program_loader,
      a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19,Raw22,tokenKey,tokenId,loaderId,eqRow,core.cmp.impls.PartialEqShared.ne,
      core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,lift,bind_tc_eq]
  have end16 : Usize.wrapping_add 11#usize 5#usize = 16#usize := usize_add_eq _ _ _ (by decide)
  have authorityAddress : vault.pool_v1_vault_authority_address pool (a 0).key =
      .ok ((a 14).key,hints.vault_authority) := by
    simpa only [vault.pool_v1_vault_authority_address,asref,VaultSeeds14,lift,bind_ok] using authPda
  have vaultMatch : AspisX2.registry.stored_bump_address_matches
      (VaultSeeds18 (bytes 0) hints.vault_token_account) pool (a 12).key = .ok true := by
    simp [AspisX2.registry.stored_bump_address_matches,vaultPda,combinator,
      AspisX2.registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
      AspisX2.registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,eqRow,a,lift,bind_tc_eq]
  change AspisX2.registry.stored_bump_address_matches
    (Array.to_slice (Array.make 3#usize [vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,
      Array.to_slice (bytes 0),Array.to_slice (Array.make 1#usize [hints.vault_token_account])]))
    pool (a 12).key = .ok true at vaultMatch
  have d0 : core.num.U64.from_le_bytes (AmountArray10 0#u8) = 0#u64 := by rfl
  have d1 : core.num.U64.from_le_bytes (AmountArray10 1#u8) = 1#u64 := by rfl
  have tokenAt : Slice.index_usize (Token18 a) 4#usize = .ok (a 15) := by simp [Token18,Slice.index_usize]
  have metadata : (a 11).owner = token ∧ (a 12).owner = token ∧ (a 13).owner = token ∧
      (a 11).executable = false ∧ (a 12).executable = false ∧ (a 13).executable = false ∧
      (a 11).is_signer = false ∧ (a 12).is_signer = false ∧ (a 13).is_signer = false ∧
      (a 11).is_writable = false ∧ (a 12).is_writable = true ∧ (a 13).is_writable = true ∧
      (a 14).owner = system ∧ (a 14).is_signer = false ∧ (a 14).is_writable = false ∧ (a 14).executable = false ∧
      (a 15).key = token ∧ (a 15).is_signer = false ∧ (a 15).is_writable = false ∧ (a 15).executable = true := by
    simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19,Raw22,tokenKey]
  obtain ⟨o11,o12,o13,e11,e12,e13,s11,s12,s13,w11,w12,w13,o14,s14,w14,e14,k15,s15,w15,e15⟩ := metadata
  have c11 : solana_pubkey.Pubkey.new_from_array (bytes 11) = .ok (a 11).key := ctor 11
  have c13 : solana_pubkey.Pubkey.new_from_array (bytes 13) = .ok (a 13).key := ctor 13
  have five := exact_five21 a uniqueA fixed.1
  have built := checked_plan21 fixed token a hints.vault_authority tokenId
  dsimp only [a] at *
  simp only [pair_forest.plan_terminal_withdrawal_v1,Bool.false_eq_true,ite_false,end16,lift,bind_ok,token_suffix21,
    tokenAt,programOk,WithdrawalValue19,
    c13,pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault,
    core.result.Result.Insts.CoreOpsTry.branch]
  simp [-two_loader_key36,-two_loader_data36,vault.plan_legacy_withdrawal_transfer_from_identity_v1,five,c13,
    Array.index_usize,Array.make_val,MasterValueV2_36,masterValueV2_36,WithdrawalValue19,tokenId,tbytes,c11,
    eqRow,tokenKey,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.array.equality.PartialEqArray.ne,byte_array_eq3,vault.require_token_owned_account,bm,rm,bv,rv,bd,rd,mint_parses14,sourceParse,destParse,
    empty,vault.withdrawal_vault_authority_v1,vault.withdrawal_vault_address_ok_v1,asref,authorityAddress,vaultMatch,
    systemId,built,
    o11,o12,o13,e11,e12,e13,s11,s12,s13,w11,w12,w13,o14,s14,w14,e14,k15,s15,w15,e15,d0,d1,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]


local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Exposes every plain image precursor before Obs, retaining one request,
checkpoint, lane and stored-bump CREATE. Source stages then follow in order. -/
theorem relative_prefix37
    (pool token loader upgradeable system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (deployment registry binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest : Array U8 32#usize) (hash : solana_hash.Hash) (base : account_write.AccountCopyV1)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1) (balance : U64)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14)
    (fixed : Fixed10) (closedLoad : ClosedLoad19) (closedMarker : ClosedMarker21)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw) i) = .ok (bytes i))
    (nonzero : ∀ b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,binding,bytes 1,bytes 13,profile,release],
      NonzeroBytes18 b) (nextZero : hints.next_page = 0#u8)
    (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) :
    let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
    ∃ (wire : Slice U8) (requestImage : Array U8 388#usize) (masterImage : Array U8 384#usize)
      (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize),
    inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ ∧
    inputs.master = MasterValueV2_36 (bytes 0) (bytes 11) (bytes 15) deployment registry binding 1#u32 masterBump ∧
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
    (pair_forest.require_delivery_carrier_v1 pool ((AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw) 17) ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ = .ok (.Ok ()) →
      ObsPrepare21 pool token loader system nativeLoader a bytes inputs masterImage checkpointImage laneImage
      (Page20 (bytes 2) inputs.lane) hints digest seed hash base rent balance g r →
      pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧ inputs.hints = hints ∧
      pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
        .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,
          ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (.Spl (Plan21 token a hints.vault_authority)),none,none),runtime)) := by
  dsimp only
  let raw' := Raw22 registryKey raw
  let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
  have agree (i : Fin 18) (h : i ≠ 9) : a i = Accounts20 pool token loader system nativeLoader raw' i :=
    two_loader_other36 pool token loader upgradeable system nativeLoader registryKey raw i h
  have uniqueRaw : Function.Injective (fun i => (raw' i).key) := by simpa only [raw',raw_key22] using unique
  have systemRaw : (raw' 6).key = system := by simpa only [raw',raw_key22] using systemKey
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,wireBytes,checkpointEncoded,load⟩ :=
    load_relative37 (delivery := delivery) pool token loader system raw' (bytes 18) (bytes 0) (bytes 11) (bytes 15)
      deployment registry binding (bytes 1) (bytes 13) profile release masterBump checkpointBump laneBump hints fixed closedLoad nonzero
  have nz : ∀ b ∈ [bytes 0,deployment,profile,release], NonzeroBytes18 b := by
    intro b hb; apply nonzero b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto
  obtain ⟨markerImage,encoded⟩ := closedMarker.1 _ (marker_valid21 (bytes 0) deployment profile release nz)
  obtain ⟨seed,packed,ascii⟩ := closedMarker.2 digest
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,markerImage,seed,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,
    wireBytes,checkpointEncoded,encoded,packed,ascii,?_⟩
  intro carrier obs
  obtain ⟨layoutObs,markerObs,tokenObs,systemId,nativeId,lamports,exempt,notNative⟩ := obs
  have oldObs : ObsLoad19 pool (Accounts19 pool token loader system raw') (bytes 18) (bytes 1)
      inputs masterImage checkpointImage laneImage g r := by
    simpa [ObsLoad19,ObsCheckpoint19,a,AccountsTwoLoader36,Accounts22,Accounts20,raw'] using layoutObs.1
  have loaded : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) := by
    rw [load_local20 pool a (Accounts19 pool token loader system raw') wire
      (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19,raw'])
      (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19,raw'])
      (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19,raw'])]
    exact load g r oldObs
  have fields := load_fields20 pool a wire (Array.to_slice requestImage) hints inputs
    (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) loaded
  have withdrawal : inputs.withdrawal = true := by simpa only [requestEq] using fields.2
  have hasFee : inputs.has_fee = false := by
    have h := load_fee_flag20 pool a wire (Array.to_slice requestImage) hints inputs
      (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) loaded
    simp only [requestEq] at h
    simpa [WithdrawalValue19] using h
  have page := page_boundary20 fixed pool a inputs.lane (bytes 2) hints.current_page (g 3) (r 3)
    (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19]) (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19])
    (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19]) (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19]) indexOne canonical layoutObs.2.1
  have page' : pair_forest.validate_lane_current_page pool (a 2) (a 3) inputs.lane true (some inputs.hints.current_page) =
      .ok (.Ok ⟨(a 2).key,0#u64,0#u64,2#u16⟩) := by rw [fields.1]; exact page
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,two_loader_key36] using unique
  have layout := layout_from_page20 fixed pool a inputs.lane inputs.hints _ uniqueA indexOne
    (by rw [fields.1]; exact nextZero) layoutObs.2.2 page'
  have layout' : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints =
      .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)) := by simpa only [withdrawal,hasFee] using layout
  have masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have address := marker_address21 fixed pool (a 0).key (a 4).key (bytes 0) digest seed ZeroDigest11 hash
    (Array.to_slice seed) zero_canonical11 masterBytes packed markerObs.1
  have markerPlain := marker_plan21 fixed pool a _ markerImage seed (g 4) (r 4)
    (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19]) (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19])
    (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19]) (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19])
    (by intro eq; have bad := congrArg Fin.val (uniqueA eq); norm_num at bad) masterBytes encoded address markerObs.2.1 markerObs.2.2
  have markerValue : MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery) =
      MarkerPlain21 (bytes 0) deployment profile release := by
    simp [MarkerValue20,MarkerPlain21,masterEq,checkpointEq,requestEq,CheckpointValue19,WithdrawalValue19,MasterValueV2_36,masterValueV2_36]
  have markerOk : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
      (MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)) =
      .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩) := by rw [markerValue]; exact markerPlain
  have planned := token_plan37 (delivery := delivery) fixed pool token loader upgradeable system nativeLoader registryKey raw bytes deployment registry binding profile release
    masterBump hints base g r unique tokenKey returned rent tokenObs
  have planned' : pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints false rent = .ok (.Ok (some (.Spl (Plan21 token a hints.vault_authority)))) := by
    rw [fields.1,masterEq,requestEq]; exact planned
  have payer : processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()) := by
    rw [agree 5 (by decide),agree 6 (by decide)]
    exact payer_corrected20 fixed pool token loader system nativeLoader raw' systemRaw systemId nativeId
  have prepared := prepare_from_plan21 fixed pool a inputs _ _ markerImage seed _ rent runtime (bytes 0)
    (by rw [requestEq]) masterBytes notNative layout' payer markerOk planned' (g 4) (r 4) balance
    (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19]) (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19])
    (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19]) (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19])
    markerObs.2.1 markerObs.2.2 lamports exempt hasFee (by rw [requestEq]; exact carrier)
  exact ⟨loaded,fields.1,prepared⟩

#print axioms token_plan37
#print axioms relative_prefix37
end AspisRefine.BorrowFix37
end
