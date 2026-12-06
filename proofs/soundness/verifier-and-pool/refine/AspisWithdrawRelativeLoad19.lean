import AspisWithdrawLoadConsistency19
import AspisWithdrawEncodingGoals18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix19
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

def LoadImages19 (background : Fin 18 → Slice U8) (m : Array U8 384#usize) (c : Array U8 192#usize) (l : Array U8 768#usize)
    (i : Fin 18) : Slice U8 :=
  if i = 0 then Array.to_slice m else if i = 1 then Array.to_slice c
  else if i = 2 then Array.to_slice l else background i

/-- One checked load witness. The independent finite check precedes Obs.
The whole handler and WithdrawAntecedent18 are not conclusions. -/
theorem relative_load_and_consistent19
    (pool token loader system : solana_pubkey.Pubkey) (raw : Fin 18 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 18 → Slice U8)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (unique : Function.Injective (fun i => (raw i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) :
    let a := Accounts19 pool token loader system raw
    ∃ bytes : Fin 19 → Array U8 32#usize,
      (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
      ∀ closed : ClosedLoad19,
      (∀ b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release],
        NonzeroBytes18 b) →
      ∃ (wire : Slice U8) (requestImage : Array U8 388#usize) (masterImage : Array U8 384#usize)
        (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
        (inputs : pair_forest.TerminalInputsV1),
      inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ ∧
      inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding (1#u32) masterBump ∧
      inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
      inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
      wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok checkpointImage) ∧
      let images := LoadImages19 background masterImage checkpointImage laneImage
      ObsLoadConsistent19 pool a bytes images inputs g r ∧
      (∀ i, Cells18 a images (a i).data = images i) ∧
      (ObsLoad19 pool a (bytes 18) (bytes 1) inputs masterImage checkpointImage laneImage g r →
        pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs)) := by
  dsimp only
  let a := Accounts19 pool token loader system raw
  obtain ⟨bytes,returned,checked⟩ := select_key_table19 fixed.2.1 total (Key19 pool a)
  refine ⟨bytes,returned,?_⟩
  intro closed nonzero
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,laneMaster,
    indexOne,wireBytes,checkpointEncoded,load⟩ := load_relative19 (delivery := delivery) pool token loader system raw
      (bytes 18) (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding
      (bytes 1) (bytes 13) profile release masterBump checkpointBump laneBump hints fixed closed nonzero
  have master : inputs.master.identity.pool = bytes 0 := by rw [masterEq]; rfl
  have mint : inputs.master.identity.asset_mint = bytes 11 := by rw [masterEq]; rfl
  have checkpoint : inputs.checkpoint.master = bytes 0 := by rw [checkpointEq]; rfl
  have uniqueA : Function.Injective (fun i => (a i).key) := unique
  have handlesA : Function.Injective (fun i => (a i).data) := handles
  let images := LoadImages19 background masterImage checkpointImage laneImage
  exact ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,wireBytes,checkpointEncoded,
    load_observations_consistent19 pool a bytes images inputs g r uniqueA guards handlesA checked master mint checkpoint laneMaster,
    cells_at18 a images handlesA,load g r⟩

/-- The next unmet stage is an environment composition, excluded from Closed.
A successful load alone asserts no page selection or marker preparation. -/
def SamePageLayoutBoundary19 (pool : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) : Prop :=
  ∃ header, pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints =
    .ok (.Ok (Layout18 header))

#print axioms relative_load_and_consistent19
#print axioms SamePageLayoutBoundary19
end AspisRefine.BorrowFix19
end
