import AspisWithdrawTokenPlan21
import AspisWithdrawMarkerReady21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def PrefixImages21 (background : Fin 17 → Slice U8) (m : Array U8 384#usize)
    (c : Array U8 192#usize) (l : Array U8 768#usize) (p : Array U8 8256#usize)
    (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (bytes : Fin 18 → Array U8 32#usize) (i : Fin 17) : Slice U8 :=
  if i = 4 then Array.to_slice (zeroBytes3 208#usize)
  else if i = 11 then Array.to_slice MintImage14
  else if i = 12 then (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 1#u8).copied_data.deref
  else if i = 13 then (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 0#u8).copied_data.deref
  else if i = 14 then Slice.from [] (by simp)
  else LayoutImages20 background m c l p i

def PrefixReadSites21 : List (Fin 17) := [0,1,2,2,3,4,11,12,13,4]

def PrefixCreateSeeds21 (inputs : pair_forest.TerminalInputsV1) (bytes : Fin 18 → Array U8 32#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (i : Fin 6) : Slice (Slice U8) :=
  if h : i.val < 4 then LayoutCreateSeeds20 inputs (bytes 2) hints.current_page ⟨i.val,h⟩
  else if i = 4 then VaultSeeds18 (bytes 0) hints.vault_token_account
  else AuthoritySeeds18 (bytes 0) hints.vault_authority

def PrefixCreateRole21 (i : Fin 6) : Fin 17 := if i.val < 4 then ⟨i.val,by omega⟩ else if i = 4 then 12 else 14

theorem prefix_create_injective21 (inputs : pair_forest.TerminalInputsV1)
    (bytes : Fin 18 → Array U8 32#usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) :
    Function.Injective (PrefixCreateSeeds21 inputs bytes hints) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [PrefixCreateSeeds21,LayoutCreateSeeds20,LoadCreateSeeds19,
    MasterSeeds12,CheckpointSeeds19,LaneSeeds13,PageSeeds20,VaultSeeds18,AuthoritySeeds18,
    pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
    pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,vault.POOL_V1_VAULT_AUTHORITY_SEED,Array.to_slice,Array.make_val] at heads

/-- Finite load/layout/marker/Token-plan check. The UTF8 result is literally
the same byte slice; the FIND's implied CREATE is the authority entry. -/
def ObsPrefixConsistent21 (pool token loader system nativeLoader zero : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash)
    (rent : solana_rent.Rent) (lamports : U64) (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  ObsLayoutConsistent20 pool a bytes zero images inputs hints.current_page g r ∧
  Functional13 (Assignments14 PrefixReadSites21 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 PrefixReadSites21 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 PrefixReadSites21 (fun i => (a i).data) images) ∧
  (∀ i, Cells18 a images (a i).data = images i) ∧
  Functional13 (Assignments14 (List.finRange 18) (Key19 pool a) (fun i => Result.ok (bytes i))) ∧
  Functional13 (Assignments14 (List.finRange 18) bytes (fun i => Result.ok (Key19 pool a i)) ++
    [(ZeroKeyBytes20,Result.ok zero)]) ∧
  Functional13 (Assignments14 [0,0,2,0,0] (Key19 pool a) (fun i => Result.ok (Array.to_slice (bytes i)))) ∧
  Functional13 (Assignments14 ([0,1,2,2,3,4,5] : List (Fin 6))
    (fun i => (PrefixCreateSeeds21 inputs bytes hints i,pool))
    (fun i => Result.ok (core.result.Result.Ok (a (PrefixCreateRole21 i)).key :
      core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))) ∧
  Functional13 [((VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0),pool),
    Result.ok ((a 14).key,hints.vault_authority))] ∧
  (PrefixCreateSeeds21 inputs bytes hints 5).val =
    (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0)).val ++
      [Array.to_slice (Array.make 1#usize [hints.vault_authority])] ∧
  PrefixCreateRole21 5 = 14 ∧
  Functional13 [(MarkerHashInput21 (bytes 0) (digestEncoderBytes ZeroDigest11),Result.ok hash)] ∧
  Functional13 [(hash,Result.ok digest)] ∧
  Functional13 [(Array.to_slice seed,Result.ok (core.result.Result.Ok (Array.to_slice seed : Str) :
    core.result.Result Str core.str.error.Utf8Error))] ∧
  Functional13 [(((a 0).key,(Array.to_slice seed : Str),pool),
    Result.ok (core.result.Result.Ok (a 4).key : core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))] ∧
  Functional13 [((rent,lamports,208#usize),Result.ok true)] ∧
  Functional13 [(a 14,Result.ok true)] ∧ Functional13 [(a 4,Result.ok lamports)] ∧
  Functional13 [((),Result.ok token)] ∧ Functional13 [((),Result.ok loader)] ∧
  Functional13 [((),Result.ok system),((),Result.ok system)] ∧ Functional13 [((),Result.ok nativeLoader)]

theorem prefix_consistent21 (fixed : Fixed10)
    (pool token loader system nativeLoader zero : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash)
    (rent : solana_rent.Rent) (lamports : U64) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i))
    (zeroCtor : solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero)
    (master : inputs.master.identity.pool = bytes 0) (mint : inputs.master.identity.asset_mint = bytes 11)
    (checkpoint : inputs.checkpoint.master = bytes 0) (lane : inputs.lane.master = bytes 0) :
    ObsPrefixConsistent21 pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent lamports g r := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  have old := layout_observations_consistent20 pool a bytes zero images inputs hints.current_page g r
    fixed.2.1 returned zeroCtor unique guards handles master mint checkpoint lane
  have byteSame : ∀ i j, Key19 pool a i = Key19 pool a j → bytes i = bytes j := by
    intro i j equal
    exact Result.ok_injective ((returned i).symm.trans (equal ▸ returned j))
  have keySame : ∀ i j, bytes i = bytes j → Key19 pool a i = Key19 pool a j := old.2.2.2.2.2.2.2.1
  have zeroSame : ∀ i, bytes i = ZeroKeyBytes20 → Key19 pool a i = zero := old.2.2.2.2.2.2.2.2.1
  refine ⟨old,assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,cells_at18 a images handles,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (byteSame i j h)),?_,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg (fun b => Result.ok (Array.to_slice b)) (byteSame i j h)),
    assignments_functional14 _ _ _ ?_,functional_singleton14 _ _,?_,rfl,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,?_,functional_singleton14 _ _⟩
  · intro x y hx hy equal
    simp only [List.mem_append,List.mem_singleton] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact congrArg Result.ok (keySame i j equal)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact congrArg Result.ok (zeroSame i equal)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact congrArg Result.ok (zeroSame j equal.symm).symm
    · rfl
  · intro i j equal
    exact prefix_create_injective21 inputs bytes hints (congrArg Prod.fst equal)
  · simp [PrefixCreateSeeds21,AuthoritySeeds18,VaultSeeds14,Array.to_slice,Array.make_val]
  · intro x y hx hy _
    simp only [List.mem_cons,List.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl

#print axioms prefix_create_injective21
#print axioms prefix_consistent21
end AspisRefine.BorrowFix21
end
