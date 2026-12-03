import AspisWithdrawAntecedent22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

/-- Registry and verifier-checkpoint ownership are fixed before selecting
observations. Every supplied key and opaque handle is retained. -/
def Raw22 (registryKey : solana_pubkey.Pubkey) (raw : Fin 18 → solana_account_info.AccountInfo)
    (i : Fin 18) : solana_account_info.AccountInfo :=
  if i = 7 ∨ i = 8 then {raw i with owner := registryKey}
  else if i = 16 then {raw i with owner := (raw 9).key} else raw i

def Accounts22 (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) :=
  Accounts20 pool token loader system nativeLoader (Raw22 registryKey raw)

@[simp] theorem raw_key22 (registryKey : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) (i : Fin 18) :
    (Raw22 registryKey raw i).key = (raw i).key := by
  unfold Raw22
  split <;> first | rfl | (split <;> rfl)
@[simp] theorem raw_data22 (registryKey : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) (i : Fin 18) :
    (Raw22 registryKey raw i).data = (raw i).data := by
  unfold Raw22
  split <;> first | rfl | (split <;> rfl)

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Exposes every plain image precursor before Obs, retaining one request,
checkpoint, lane and stored-bump CREATE. Source stages then follow in order. -/
theorem relative_prefix22
    (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest : Array U8 32#usize) (hash : solana_hash.Hash) (base : account_write.AccountCopyV1)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1) (balance : U64)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14)
    (fixed : Fixed10) (closedLoad : ClosedLoad19) (closedMarker : ClosedMarker21)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (Accounts22 pool token loader system nativeLoader registryKey raw) i) = .ok (bytes i))
    (nonzero : ∀ b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release],
      NonzeroBytes18 b) (nextZero : hints.next_page = 0#u8)
    (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) :
    let a := Accounts22 pool token loader system nativeLoader registryKey raw
    ∃ (wire : Slice U8) (requestImage : Array U8 388#usize) (masterImage : Array U8 384#usize)
      (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize),
    inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ ∧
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
    (pair_forest.require_delivery_carrier_v1 pool ((Accounts22 pool token loader system nativeLoader registryKey raw) 17) ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ = .ok (.Ok ()) →
      ObsPrepare21 pool token loader system nativeLoader a bytes inputs masterImage checkpointImage laneImage
      (Page20 (bytes 2) inputs.lane) hints digest seed hash base rent balance g r →
      pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧ inputs.hints = hints ∧
      pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
        .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,
          ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (.Spl (Plan21 token a hints.vault_authority)),none,none),runtime)) := by
  dsimp only
  let raw' := Raw22 registryKey raw
  let a := Accounts20 pool token loader system nativeLoader raw'
  have uniqueRaw : Function.Injective (fun i => (raw' i).key) := by simpa only [raw',raw_key22] using unique
  have systemRaw : (raw' 6).key = system := by simpa only [raw',raw_key22] using systemKey
  have tokenRaw : (raw' 15).key = token := by simpa only [raw',raw_key22] using tokenKey
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,wireBytes,checkpointEncoded,load⟩ :=
    load_relative22 (delivery := delivery) pool token loader system raw' (bytes 18) (bytes 0) (bytes 11) (bytes 15)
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
  obtain ⟨layoutObs,markerObs,tokenObs,systemId,nativeId,lamports,exempt,notNative⟩ := obs
  have oldObs : ObsLoad19 pool (Accounts19 pool token loader system raw') (bytes 18) (bytes 1)
      inputs masterImage checkpointImage laneImage g r := by
    simpa [ObsLoad19,ObsCheckpoint19,a,Accounts22,Accounts20,raw'] using layoutObs.1
  have loaded : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) := by
    rw [corrected_load20]; exact load g r oldObs
  have fields := load_fields20 pool a wire (Array.to_slice requestImage) hints inputs
    (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) loaded
  have withdrawal : inputs.withdrawal = true := by simpa only [requestEq] using fields.2
  have hasFee : inputs.has_fee = false := by
    have h := load_fee_flag20 pool a wire (Array.to_slice requestImage) hints inputs
      (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) loaded
    simp only [requestEq] at h
    simpa [WithdrawalValue19] using h
  have page := page_boundary20 fixed pool a inputs.lane (bytes 2) hints.current_page (g 3) (r 3)
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19]) indexOne canonical layoutObs.2.1
  have page' : pair_forest.validate_lane_current_page pool (a 2) (a 3) inputs.lane true (some inputs.hints.current_page) =
      .ok (.Ok ⟨(a 2).key,0#u64,0#u64,2#u16⟩) := by rw [fields.1]; exact page
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,corrected_key20] using uniqueRaw
  have layout := layout_from_page20 fixed pool a inputs.lane inputs.hints _ uniqueA indexOne
    (by rw [fields.1]; exact nextZero) layoutObs.2.2 page'
  have layout' : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints =
      .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)) := by simpa only [withdrawal,hasFee] using layout
  have masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have address := marker_address21 fixed pool (a 0).key (a 4).key (bytes 0) digest seed ZeroDigest11 hash
    (Array.to_slice seed) zero_canonical11 masterBytes packed markerObs.1
  have markerPlain := marker_plan21 fixed pool a _ markerImage seed (g 4) (r 4)
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by intro eq; have bad := congrArg Fin.val (uniqueA eq); norm_num at bad) masterBytes encoded address markerObs.2.1 markerObs.2.2
  have markerValue : MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery) =
      MarkerPlain21 (bytes 0) deployment profile release := by
    simp [MarkerValue20,MarkerPlain21,masterEq,checkpointEq,requestEq,CheckpointValue19,WithdrawalValue19,MasterValue12]
  have markerOk : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
      (MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)) =
      .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩) := by rw [markerValue]; exact markerPlain
  have planned := token_plan21 (delivery := delivery) fixed pool token loader system nativeLoader raw' bytes deployment registry authority binding profile release
    masterBump hints base g r uniqueRaw tokenRaw returned rent tokenObs
  have planned' : pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints false rent = .ok (.Ok (some (.Spl (Plan21 token a hints.vault_authority)))) := by
    rw [fields.1,masterEq,requestEq]; exact planned
  have payer := payer_corrected20 fixed pool token loader system nativeLoader raw' systemRaw systemId nativeId
  have prepared := prepare_from_plan21 fixed pool a inputs _ _ markerImage seed _ rent runtime (bytes 0)
    (by rw [requestEq]) masterBytes notNative layout' payer markerOk planned' (g 4) (r 4) balance
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    markerObs.2.1 markerObs.2.2 lamports exempt hasFee (by rw [requestEq]; exact carrier)
  exact ⟨loaded,fields.1,prepared⟩

#print axioms raw_key22
#print axioms raw_data22
#print axioms relative_prefix22
end AspisRefine.BorrowFix22
end
