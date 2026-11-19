import AspisWithdrawLoad19
import AspisWithdrawEncodingGoals18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix19
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

/-- These sites are the complete load prefix: the lane borrow occurs twice. -/
def LoadReadSites19 : List (Fin 17) := [0,1,2,2]
def Key19 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (i : Fin 18) : solana_pubkey.Pubkey :=
  if h : i.val < 17 then (a ⟨i.val,h⟩).key else pool

/-- Exact finite key equations and their inverse/as_ref consistency.
Repeated master bytes are represented explicitly in the load site list. -/
def KeyConsistent19 (keys : Fin 18 → solana_pubkey.Pubkey) (bytes : Fin 18 → Array U8 32#usize) : Prop :=
  Functional13 (Assignments14 [0,0,0,1,17] keys (fun i => Result.ok (bytes i))) ∧
  Functional13 (Assignments14 [0,1,2,11,13,15,17] bytes (fun i => Result.ok (keys i))) ∧
  Functional13 (Assignments14 [0,0] keys (fun i => Result.ok (Array.to_slice (bytes i)))) ∧
  (∀ i j, bytes i = bytes j → keys i = keys j)

theorem select_key_table19 (row : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (total : PubkeyBytesTotality14) (keys : Fin 18 → solana_pubkey.Pubkey) :
    ∃ bytes : Fin 18 → Array U8 32#usize,
      (∀ i, solana_pubkey.Pubkey.to_bytes (keys i) = .ok (bytes i)) ∧ KeyConsistent19 keys bytes := by
  choose bytes returned using fun i => total (keys i)
  have byteSame : ∀ i j, keys i = keys j → bytes i = bytes j := by
    intro i j equal
    exact Result.ok_injective ((returned i).symm.trans (equal ▸ returned j))
  have keySame : ∀ i j, bytes i = bytes j → keys i = keys j := by
    intro i j equal
    exact key_bytes_injective14 row (keys i) (keys j) (bytes i) (returned i) (by rw [equal]; exact returned j)
  exact ⟨bytes,returned,assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (byteSame i j h)),
    assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (keySame i j h)),
    assignments_of_implication14 _ _ _ (fun i j h => congrArg (fun b => Result.ok (Array.to_slice b)) (byteSame i j h)),keySame⟩

def LoadCreateSeeds19 (inputs : pair_forest.TerminalInputsV1) (i : Fin 3) : Slice (Slice U8) :=
  if i = 0 then MasterSeeds12 inputs.master.identity.asset_mint inputs.master.bump
  else if i = 1 then CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump
  else LaneSeeds13 inputs.lane.master inputs.lane.lane_id inputs.lane.bump

theorem load_create_seeds_injective19 (inputs : pair_forest.TerminalInputsV1) :
    Function.Injective (LoadCreateSeeds19 inputs) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [LoadCreateSeeds19,MasterSeeds12,CheckpointSeeds19,LaneSeeds13,
    pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
    pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,Array.to_slice,Array.make_val] at heads

/-- Independent finite check for exactly ObsLoad19. It includes carried
cells and inverse key bytes, the cross-call relations used by that prefix.
It is deliberately named for the prefix and asserts no whole-handler check. -/
def ObsLoadConsistent19 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (bytes : Fin 18 → Array U8 32#usize) (images : Fin 17 → Slice U8)
    (inputs : pair_forest.TerminalInputsV1) (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  Functional13 (Assignments14 LoadReadSites19 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 LoadReadSites19 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 LoadReadSites19 (fun i => (a i).data) images) ∧
  (∀ i ∈ LoadReadSites19, Cells18 a images (a i).data = images i) ∧
  KeyConsistent19 (Key19 pool a) bytes ∧
  Functional13 (Assignments14 [0,1,2] (fun i => (LoadCreateSeeds19 inputs i,pool))
    (fun i => Result.ok (core.result.Result.Ok ((a ⟨i.val,by omega⟩).key) :
      core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))) ∧
  inputs.master.identity.pool = bytes 0 ∧ inputs.master.identity.asset_mint = bytes 11 ∧
  inputs.checkpoint.master = bytes 0 ∧ inputs.lane.master = bytes 0

theorem load_observations_consistent19
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (bytes : Fin 18 → Array U8 32#usize) (images : Fin 17 → Slice U8)
    (inputs : pair_forest.TerminalInputsV1) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (keyTable : KeyConsistent19 (Key19 pool a) bytes)
    (master : inputs.master.identity.pool = bytes 0) (mint : inputs.master.identity.asset_mint = bytes 11)
    (checkpoint : inputs.checkpoint.master = bytes 0) (lane : inputs.lane.master = bytes 0) :
    ObsLoadConsistent19 pool a bytes images inputs g r := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  refine ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,fun i _ => cells_at18 a images handles i,
    keyTable,assignments_functional14 _ _ _ ?_,master,mint,checkpoint,lane⟩
  intro i j equal
  exact load_create_seeds_injective19 inputs (congrArg Prod.fst equal)

/-- This would be the next stage of the requested witness, not a Closed
computation target and not an assumed SDK row. -/
def PrepareBoundary19 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) : Prop :=
  ∃ header marker plan,
    marker.preparation = nullifier.PairForestNullifierMarkerPreparationV1.PopulateProgramOwnedZeroed ∧
    pair_forest.prepare_terminal_marker_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (Layout18 header,marker,some plan,none),runtime)

#print axioms select_key_table19
#print axioms load_create_seeds_injective19
#print axioms load_observations_consistent19
#print axioms PrepareBoundary19
end AspisRefine.BorrowFix19
end
