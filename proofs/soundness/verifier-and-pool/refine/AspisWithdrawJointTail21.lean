import AspisWithdrawRelativePrepare21
import AspisWithdrawTokenFrame21
import AspisWithdrawObsConsistent21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Payment
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem relative_prepare_tail21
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
      (pair_forest.require_delivery_carrier_v1 pool (Accounts20 pool token loader system nativeLoader raw 17) ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ = .ok (.Ok ()) →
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
            ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (.Spl (Plan21 token a hints.vault_authority)),none,none),runtime)) ∧
      (∀ (verified : pair_forest.TerminalVerifiedV1)
        (back : Fin 18 → solana_account_info.AccountInfo → Unit) (before : PhysicalAccountState),
        ObsPrepare21 pool token loader system nativeLoader a bytes inputs masterImage checkpointImage laneImage page
          hints digest seed hash base rent balance g r →
        ObsSigned21 token a (bytes 0) hints.vault_authority
          (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
          (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) back →
        ObsWrites21 a verified.next_lane_image
          (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root) markerImage →
        pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize
          (some (.Spl (Plan21 token a hints.vault_authority))) = .ok (.Ok (),runtime) ∧
        pair_forest.write_terminal_accounts_v1 (Entry18 a)
          (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) inputs.lane verified markerImage none = .ok (.Ok ()) ∧
        (let after := TokenPost21 a before
          (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
          (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
         let child := Execution21.call (Plan21 token a hints.vault_authority).instruction (Settlement18 a) [(a 14).key]
           before after true (.atom before after)
         AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 (Plan21 token a hints.vault_authority).instruction (Settlement18 a) child)) := by
  dsimp only
  let a := Accounts20 pool token loader system nativeLoader raw
  obtain ⟨bytes,zero,returned,witness⟩ := relative_prepare_and_consistent21 (delivery := delivery) pool token loader system nativeLoader raw
    deployment registry authority binding profile release masterBump checkpointBump laneBump hints background g r digest hash base rent runtime balance
    fixed total unique systemKey tokenKey guards handles
  refine ⟨bytes,zero,returned,?_⟩
  intro closedLoad closedMarker nonzero nextZero
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,markerImage,seed,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,wireBytes,checkpointEncoded,encoded,packed,ascii,consistent,prepared⟩ :=
    witness closedLoad closedMarker nonzero nextZero
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,markerImage,seed,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,encoded,packed,ascii,consistent,prepared,?_⟩
  intro verified back before obsPrepare obsSigned obsWrites
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,corrected_key20] using unique
  have tokenKeyA : (a 15).key = token := by simpa only [a,corrected_key20] using tokenKey
  have masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have c11 : solana_pubkey.Pubkey.new_from_array (bytes 11) = .ok (a 11).key := fixed.2.1.1 _ _ (returned 11)
  have c14 : solana_pubkey.Pubkey.new_from_array (bytes 14) = .ok (a 14).key := fixed.2.1.1 _ _ (returned 14)
  have c13 : solana_pubkey.Pubkey.new_from_array (bytes 13) = .ok (a 13).key := fixed.2.1.1 _ _ (returned 13)
  obtain ⟨obsLayout,obsMarker,obsToken,_,_,_,_,_⟩ := obsPrepare
  have tokenId := obsToken.2.2.2.2.2.2.2.2.2.2.1
  have settled := settle21 fixed token a hints.vault_authority uniqueA tokenKeyA base _ _
    (bytes 0) (bytes 11) (bytes 14) (bytes 13) back runtime masterBytes c11 c14 c13 tokenId rfl rfl pool obsSigned
  have loadObs := obsLayout.1
  have pageObs := obsLayout.2.1
  have wrote := writes21 a inputs.lane verified markerImage laneImage (Page20 (bytes 2) inputs.lane) g r
    loadObs.2.2.2.2.2.1 loadObs.2.2.2.2.2.2.1 pageObs.1 pageObs.2.1 obsMarker.2.1 obsMarker.2.2 obsWrites
  exact ⟨settled,wrote,withdrawal_token_frame21 token a hints.vault_authority before _ _⟩

#print axioms relative_prepare_tail21
end AspisRefine.BorrowFix21
end
