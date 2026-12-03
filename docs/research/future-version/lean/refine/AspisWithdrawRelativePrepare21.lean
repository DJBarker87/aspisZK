import AspisWithdrawPrefixConsistency21
import AspisWithdrawWrites21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def ObsPrepare21 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (m : Array U8 384#usize) (c : Array U8 192#usize)
    (l : Array U8 768#usize) (p : Array U8 8256#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (balance : U64)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14) : Prop :=
  ObsLayout20 pool a bytes inputs m c l p hints.current_page g r ∧
  ObsMarker21 pool a (bytes 0) digest seed hash (Array.to_slice seed) (g 4) (r 4) ∧
  ObsTokenPlan21 pool token loader system a bytes hints base g r ∧
  solana_sdk_ids.system_program.id = .ok system ∧
  solana_sdk_ids.native_loader.id = .ok nativeLoader ∧
  solana_account_info.AccountInfo.impl.lamports (a 4) = .ok balance ∧
  solana_rent.Rent.is_exempt rent balance 208#usize = .ok true ∧
  vault.is_native_sol_identity_v1 inputs.master.identity = .ok false

/-- Extends the unchanged round-20 joint witness through actual marker
consumption and preparation. Its consistency check is independent of Obs. -/
theorem relative_prepare_and_consistent21
    (pool token loader system nativeLoader : solana_pubkey.Pubkey) (raw : Fin 18 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 18 → Slice U8) (g : Fin 18 → Guard14) (r : Fin 18 → Release14)
    (digest : Array U8 32#usize) (hash : solana_hash.Hash) (base : account_write.AccountCopyV1)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1) (balance : U64)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) :
    let a := Accounts20 pool token loader system nativeLoader raw
    ∃ (bytes : Fin 19 → Array U8 32#usize) (zero : solana_pubkey.Pubkey),
      (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
      ∀ (closedLoad : ClosedLoad19) (closedMarker : ClosedMarker21),
      (∀ b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release],
        NonzeroBytes18 b) → hints.next_page = 0#u8 →
      ∃ (wire : Slice U8) (requestImage : Array U8 388#usize) (masterImage : Array U8 384#usize)
        (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
        (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize),
      inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ ∧
      inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump ∧
      inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
      inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
      wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok checkpointImage) ∧
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
        (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
      nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧
      (∀ x ∈ seed.val, x.val < 128) ∧
      let page := Page20 (bytes 2) inputs.lane
      let images := PrefixImages21 background masterImage checkpointImage laneImage page token base bytes
      ObsPrefixConsistent21 pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent balance g r ∧
      (pair_forest.require_delivery_carrier_v1 pool (a 17) ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ = .ok (.Ok ()) →
        ObsPrepare21 pool token loader system nativeLoader a bytes inputs masterImage checkpointImage laneImage page
        hints digest seed hash base rent balance g r →
        pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧
        inputs.hints = hints ∧
        pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints =
          .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)) ∧
        nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
          (MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)) =
          .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩) ∧
        pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
          11#usize inputs.hints false rent = .ok (.Ok (some (.Spl (Plan21 token a hints.vault_authority)))) ∧
        pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
          .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,
            ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (.Spl (Plan21 token a hints.vault_authority)),none,none),runtime)) := by
  dsimp only
  let a := Accounts20 pool token loader system nativeLoader raw
  obtain ⟨bytes,oldZero,returned,witness⟩ := relative_layout_and_consistent20 (delivery := delivery) pool token loader system nativeLoader raw
    deployment registry authority binding profile release masterBump checkpointBump laneBump hints background g r
    fixed total unique guards handles
  obtain ⟨zero,zeroCtor,_⟩ := fixed.2.1.2 ZeroKeyBytes20
  refine ⟨bytes,zero,returned,?_⟩
  intro closedLoad closedMarker nonzero nextZero
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,wireBytes,checkpointEncoded,_,_,layoutWitness⟩ := witness closedLoad nonzero nextZero
  have nz : ∀ b ∈ [bytes 0,deployment,profile,release], NonzeroBytes18 b := by
    intro b hb
    apply nonzero b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢
    tauto
  obtain ⟨markerImage,encoded⟩ := closedMarker.1 _ (marker_valid21 (bytes 0) deployment profile release nz)
  obtain ⟨seed,packed,ascii⟩ := closedMarker.2 digest
  let page := Page20 (bytes 2) inputs.lane
  let images := PrefixImages21 background masterImage checkpointImage laneImage page token base bytes
  have master : inputs.master.identity.pool = bytes 0 := by rw [masterEq]; rfl
  have mint : inputs.master.identity.asset_mint = bytes 11 := by rw [masterEq]; rfl
  have checkpoint : inputs.checkpoint.master = bytes 0 := by rw [checkpointEq]; rfl
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,corrected_key20] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,corrected_data20] using handles
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,markerImage,seed,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,encoded,packed,ascii,
    prefix_consistent21 fixed pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent balance g r
      uniqueA guards handlesA returned zeroCtor master mint checkpoint laneMaster,?_⟩
  intro carrier obs
  obtain ⟨layoutObs,markerObs,tokenObs,systemId,nativeId,lamports,exempt,notNative⟩ := obs
  obtain ⟨loaded,pageOk,layoutOk,_⟩ := layoutWitness layoutObs
  have hintsEq := (load_fields20 pool a wire (Array.to_slice requestImage) hints inputs
    (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) loaded).1
  have hasFee : inputs.has_fee = false := by
    have h := load_fee_flag20 pool a wire (Array.to_slice requestImage) hints inputs
      (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) loaded
    simp only [requestEq] at h
    simpa [WithdrawalValue19] using h
  have masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have address := marker_address21 fixed pool (a 0).key (a 4).key (bytes 0) digest seed ZeroDigest11 hash
    (Array.to_slice seed) zero_canonical11 masterBytes packed markerObs.1
  have markerPlain := marker_plan21 fixed pool a _ markerImage seed (g 4) (r 4)
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by intro equal; have bad := congrArg Fin.val (uniqueA equal); norm_num at bad)
    masterBytes encoded address markerObs.2.1 markerObs.2.2
  have markerValue : MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery) =
      MarkerPlain21 (bytes 0) deployment profile release := by
    simp [MarkerValue20,MarkerPlain21,masterEq,checkpointEq,requestEq,CheckpointValue19,WithdrawalValue19,MasterValue12]
  have markerOk : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
      (MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)) =
      .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩) := by rw [markerValue]; exact markerPlain
  have planned := token_plan21 (delivery := delivery) fixed pool token loader system nativeLoader raw bytes deployment registry authority binding profile release
    masterBump hints base g r unique tokenKey returned rent tokenObs
  have planned' : pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints false rent = .ok (.Ok (some (.Spl (Plan21 token a hints.vault_authority)))) := by
    rw [hintsEq,masterEq,requestEq]; exact planned
  have payer := payer_corrected20 fixed pool token loader system nativeLoader raw systemKey systemId nativeId
  have prepared := prepare_from_plan21 fixed pool a inputs _ _ markerImage seed _ rent runtime (bytes 0)
    (by rw [requestEq]) masterBytes notNative layoutOk payer markerOk planned' (g 4) (r 4) balance
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    markerObs.2.1 markerObs.2.2 lamports exempt hasFee (by rw [requestEq]; exact carrier)
  exact ⟨loaded,hintsEq,layoutOk,markerOk,planned',prepared⟩

#print axioms relative_prepare_and_consistent21
end AspisRefine.BorrowFix21
end
