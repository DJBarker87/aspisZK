import AspisWithdrawLayout20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def ZeroKeyBytes20 : Array U8 32#usize := Array.repeat 32#usize (0#u8)

def LayoutReadSites20 : List (Fin 17) := [0,1,2,2,3]

def LayoutCreateSeeds20 (inputs : pair_forest.TerminalInputsV1)
    (laneBytes : Array U8 32#usize) (bump : U8) (i : Fin 4) : Slice (Slice U8) :=
  if h : i.val < 3 then LoadCreateSeeds19 inputs ⟨i.val,h⟩ else PageSeeds20 laneBytes bump

theorem layout_create_injective20 (inputs : pair_forest.TerminalInputsV1)
    (laneBytes : Array U8 32#usize) (bump : U8) :
    Function.Injective (LayoutCreateSeeds20 inputs laneBytes bump) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [LayoutCreateSeeds20,LoadCreateSeeds19,MasterSeeds12,CheckpointSeeds19,
    LaneSeeds13,PageSeeds20,pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
    pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,Array.to_slice,Array.make_val] at heads

/-- Finite check for the load-plus-layout observation set, before Obs.
It checks inverse key constructors, zero-key construction, carried cells,
all four CREATE families and the one then_some site. -/
def ObsLayoutConsistent20 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (bytes : Fin 18 → Array U8 32#usize) (zero : solana_pubkey.Pubkey)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (bump : U8) (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  Functional13 (Assignments14 LayoutReadSites20 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 LayoutReadSites20 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 LayoutReadSites20 (fun i => (a i).data) images) ∧
  (∀ i, Cells18 a images (a i).data = images i) ∧
  Functional13 (Assignments14 [0,0,0,1,17,2] (Key19 pool a) (fun i => Result.ok (bytes i))) ∧
  Functional13 (Assignments14 [2] bytes (fun i => Result.ok (Key19 pool a i)) ++
    [(ZeroKeyBytes20,Result.ok zero)]) ∧
  Functional13 (Assignments14 [0,0,2] (Key19 pool a) (fun i => Result.ok (Array.to_slice (bytes i)))) ∧
  (∀ i j, bytes i = bytes j → Key19 pool a i = Key19 pool a j) ∧
  (∀ i, bytes i = ZeroKeyBytes20 → Key19 pool a i = zero) ∧
  Functional13 (Assignments14 [0,1,2,2,3]
    (fun i => (LayoutCreateSeeds20 inputs (bytes 2) bump i,pool))
    (fun i => Result.ok (core.result.Result.Ok ((a ⟨i.val,by omega⟩).key) :
      core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))) ∧
  Functional13 [((true,16#usize),Result.ok (some (16#usize)))] ∧
  inputs.master.identity.pool = bytes 0 ∧ inputs.master.identity.asset_mint = bytes 11 ∧
  inputs.checkpoint.master = bytes 0 ∧ inputs.lane.master = bytes 0

theorem layout_observations_consistent20
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (bytes : Fin 18 → Array U8 32#usize) (zero : solana_pubkey.Pubkey)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (bump : U8) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (row : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i))
    (zeroCtor : solana_pubkey.Pubkey.new_from_array (ZeroKeyBytes20) = .ok zero)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (master : inputs.master.identity.pool = bytes 0) (mint : inputs.master.identity.asset_mint = bytes 11)
    (checkpoint : inputs.checkpoint.master = bytes 0) (lane : inputs.lane.master = bytes 0) :
    ObsLayoutConsistent20 pool a bytes zero images inputs bump g r := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  have byteSame : ∀ i j, Key19 pool a i = Key19 pool a j → bytes i = bytes j := by
    intro i j equal
    exact Result.ok_injective ((returned i).symm.trans (equal ▸ returned j))
  have keySame : ∀ i j, bytes i = bytes j → Key19 pool a i = Key19 pool a j := by
    intro i j equal
    exact key_bytes_injective14 row _ _ _ (returned i) (by rw [equal]; exact returned j)
  have zeroBytes := row.2 (ZeroKeyBytes20)
  obtain ⟨zero',zeroCtor',zeroReturned⟩ := zeroBytes
  have same := Result.ok_injective (zeroCtor'.symm.trans zeroCtor)
  subst zero'
  have zeroCompatible : ∀ i, bytes i = ZeroKeyBytes20 → Key19 pool a i = zero := by
    intro i equal
    exact key_bytes_injective14 row _ _ _ (returned i) (by rw [equal]; exact zeroReturned)
  refine ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,cells_at18 a images handles,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (byteSame i j h)),?_,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg (fun b => Result.ok (Array.to_slice b)) (byteSame i j h)),
    keySame,zeroCompatible,assignments_functional14 _ _ _ ?_,?_,master,mint,checkpoint,lane⟩
  · change Functional13 [(bytes 2,Result.ok (Key19 pool a 2)),
      (ZeroKeyBytes20,Result.ok zero)]
    rw [functional_pair13]
    exact fun equal => congrArg Result.ok (zeroCompatible 2 equal)
  · intro i j equal
    exact layout_create_injective20 inputs (bytes 2) bump (congrArg Prod.fst equal)
  · intro x y hx hy _
    simp only [List.mem_singleton] at hx hy
    subst x; subst y; rfl

#print axioms layout_create_injective20
#print axioms layout_observations_consistent20
end AspisRefine.BorrowFix20
end
