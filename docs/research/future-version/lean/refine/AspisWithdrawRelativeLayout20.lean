import AspisWithdrawLayoutConsistency20
import AspisWithdrawAccountMetadata20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def LayoutImages20 (background : Fin 18 → Slice U8) (m : Array U8 384#usize)
    (c : Array U8 192#usize) (l : Array U8 768#usize) (p : Array U8 8256#usize) (i : Fin 18) : Slice U8 :=
  if i = 3 then Array.to_slice p else LoadImages19 background m c l i

def ObsLayout20 (pool : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (bytes : Fin 19 → Array U8 32#usize) (inputs : pair_forest.TerminalInputsV1)
    (m : Array U8 384#usize) (c : Array U8 192#usize) (l : Array U8 768#usize)
    (p : Array U8 8256#usize) (bump : U8) (g : Fin 18 → Guard14) (r : Fin 18 → Release14) : Prop :=
  ObsLoad19 pool a (bytes 18) (bytes 1) inputs m c l g r ∧
  ObsPage20 pool a (bytes 2) p bump (g 3) (r 3) ∧ ObsThen20

/-- One tuple through the actual load, page validator and full layout.
This retains relative_load_and_consistent19 (delivery := delivery) unchanged. It does not assert
success of marker preparation, verification, settlement, writes or handler. -/
theorem relative_layout_and_consistent20
    (pool token loader system nativeLoader : solana_pubkey.Pubkey) (raw : Fin 18 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 18 → Slice U8) (g : Fin 18 → Guard14) (r : Fin 18 → Release14)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (unique : Function.Injective (fun i => (raw i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) :
    let a := Accounts20 pool token loader system nativeLoader raw
    ∃ (bytes : Fin 19 → Array U8 32#usize) (zero : solana_pubkey.Pubkey),
      (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
      ∀ closed : ClosedLoad19,
      (∀ b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release],
        NonzeroBytes18 b) → hints.next_page = 0#u8 →
      ∃ (wire : Slice U8) (requestImage : Array U8 388#usize) (masterImage : Array U8 384#usize)
        (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
        (inputs : pair_forest.TerminalInputsV1),
      inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ ∧
      inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding (1#u32) masterBump ∧
      inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
      inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
      wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok checkpointImage) ∧
      let pageImage := Page20 (bytes 2) inputs.lane
      let images := LayoutImages20 background masterImage checkpointImage laneImage pageImage
      ObsLoadConsistent19 pool a bytes images inputs g r ∧
      ObsLayoutConsistent20 pool a bytes zero images inputs hints.current_page g r ∧
      (ObsLayout20 pool a bytes inputs masterImage checkpointImage laneImage pageImage hints.current_page g r →
        pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧
        pair_forest.validate_lane_current_page pool (a 2) (a 3) inputs.lane true (some inputs.hints.current_page) =
          .ok (.Ok ⟨(a 2).key,0#u64,0#u64,2#u16⟩) ∧
        pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints =
          .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)) ∧
        SamePageLayoutBoundary19 pool a inputs) := by
  dsimp only
  let a := Accounts20 pool token loader system nativeLoader raw
  obtain ⟨bytes,returned,loadWitness⟩ := relative_load_and_consistent19 (delivery := delivery) pool token loader system raw
    deployment registry authority binding profile release masterBump checkpointBump laneBump hints background g r
    fixed total unique guards handles
  let old := Accounts19 pool token loader system raw
  have keyRoles : Key19 pool a = Key19 pool old := by
    funext i
    simp [Key19,a,old,Accounts19]
  have returnedA : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i) := by
    simpa only [keyRoles] using returned
  obtain ⟨zero,zeroCtor,_⟩ := fixed.2.1.2 (Array.repeat 32#usize (0#u8))
  refine ⟨bytes,zero,returnedA,?_⟩
  intro closed nonzero nextZero
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,wireBytes,checkpointEncoded,loadChecked,_,load⟩ := loadWitness closed nonzero
  let pageImage := Page20 (bytes 2) inputs.lane
  let images := LayoutImages20 background masterImage checkpointImage laneImage pageImage
  have master : inputs.master.identity.pool = bytes 0 := by rw [masterEq]; rfl
  have mint : inputs.master.identity.asset_mint = bytes 11 := by rw [masterEq]; rfl
  have checkpoint : inputs.checkpoint.master = bytes 0 := by rw [checkpointEq]; rfl
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,corrected_key20] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,corrected_data20] using handles
  have keyChecked : KeyConsistent19 (Key19 pool a) bytes := by
    simpa only [keyRoles] using loadChecked.2.2.2.2.1
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,wireBytes,checkpointEncoded,
    load_observations_consistent19 pool a bytes images inputs g r uniqueA guards handlesA keyChecked master mint checkpoint laneMaster,
    layout_observations_consistent20 pool a bytes zero images inputs hints.current_page g r fixed.2.1 returnedA zeroCtor
      uniqueA guards handlesA master mint checkpoint laneMaster,?_⟩
  intro obs
  have oldObs : ObsLoad19 pool old (bytes 18) (bytes 1) inputs masterImage checkpointImage laneImage g r := by
    simpa [ObsLoad19,ObsCheckpoint19,a,old,Accounts20] using obs.1
  have loaded : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) := by
    rw [corrected_load20]
    exact load oldObs
  have fields := load_fields20 pool a wire (Array.to_slice requestImage) hints inputs
    (split_wire20 closed.2.1 requestImage hints wire wireBytes) loaded
  have withdrawal : inputs.withdrawal = true := by simpa only [requestEq] using fields.2
  have hasFee : inputs.has_fee = false := by
    have h := load_fee_flag20 pool a wire (Array.to_slice requestImage) hints inputs
      (split_wire20 closed.2.1 requestImage hints wire wireBytes) loaded
    simp only [requestEq] at h
    simpa [WithdrawalValue19] using h
  have hintNext : inputs.hints.next_page = 0#u8 := by rw [fields.1]; exact nextZero
  have page := page_boundary20 fixed pool a inputs.lane (bytes 2) hints.current_page (g 3) (r 3)
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    indexOne (load_root_canonical20 pool a wire inputs loaded) obs.2.1
  have page' : pair_forest.validate_lane_current_page pool (a 2) (a 3) inputs.lane true (some inputs.hints.current_page) =
      .ok (.Ok ⟨(a 2).key,0#u64,0#u64,2#u16⟩) := by rw [fields.1]; exact page
  have layout := layout_from_page20 fixed pool a inputs.lane inputs.hints _ uniqueA indexOne hintNext obs.2.2 page'
  have layout' : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints =
      .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)) := by
    simpa only [withdrawal,hasFee] using layout
  exact ⟨loaded,page',layout',⟨_,layout'⟩⟩

#print axioms relative_layout_and_consistent20
end AspisRefine.BorrowFix20
end
