import AspisDepositConsistency14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable

def PageCreate14 (lane : Array U8 32#usize) (bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    Array.to_slice lane,Array.to_slice (core.num.U64.to_le_bytes (0#u64)),
    Array.to_slice (Array.make 1#usize [bump])])

def VaultCreate14 (seed : Slice U8) (poolBytes : Array U8 32#usize) (bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize [seed,Array.to_slice poolBytes,Array.to_slice (Array.make 1#usize [bump])])

def CreateSeeds14 (mint laneMaster poolBytes laneBytes : Array U8 32#usize) (lane : U8)
    (m l p v a : U8) (i : Fin 5) : Slice (Slice U8) :=
  if i = 0 then MasterSeeds12 mint m
  else if i = 1 then LaneSeeds13 laneMaster lane l
  else if i = 2 then PageCreate14 laneBytes p
  else if i = 3 then VaultCreate14 vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED poolBytes v
  else VaultCreate14 vault.POOL_V1_VAULT_AUTHORITY_SEED poolBytes a

def FindSeeds14 (poolBytes laneBytes : Array U8 32#usize) (i : Fin 3) : Slice (Slice U8) :=
  if i = 0 then PageSeeds13 laneBytes
  else if i = 1 then VaultSeeds14 vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED poolBytes
  else VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED poolBytes

def FindBump14 (p v a : U8) (i : Fin 3) : U8 := if i = 0 then p else if i = 1 then v else a

def FindKey14 (accounts : Fin 8 → solana_account_info.AccountInfo) (authority : solana_pubkey.Pubkey)
    (i : Fin 3) : solana_pubkey.Pubkey := if i = 0 then (accounts 2).key else if i = 1 then (accounts 6).key else authority

def CreateKey14 (accounts : Fin 8 → solana_account_info.AccountInfo) (authority : solana_pubkey.Pubkey)
    (i : Fin 5) : solana_pubkey.Pubkey :=
  if i = 0 then (accounts 0).key else if i = 1 then (accounts 1).key
  else if i = 2 then (accounts 2).key else if i = 3 then (accounts 6).key else authority

def FindCreateIndex14 (i : Fin 3) : Fin 5 := ⟨i.val + 2,by omega⟩

/-- Every CREATE family has a different literal first seed. In particular
lane/vault seeds of equal length are distinguished by their byte contents. -/
theorem create_seeds_injective14 (mint laneMaster poolBytes laneBytes : Array U8 32#usize) (lane : U8)
    (m l p v a : U8) : Function.Injective (CreateSeeds14 mint laneMaster poolBytes laneBytes lane m l p v a) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [CreateSeeds14,MasterSeeds12,LaneSeeds13,PageCreate14,VaultCreate14,
    pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,vault.POOL_V1_VAULT_AUTHORITY_SEED,
    Array.to_slice,Array.make_val] at heads

theorem find_seeds_injective14 (poolBytes laneBytes : Array U8 32#usize) :
    Function.Injective (FindSeeds14 poolBytes laneBytes) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [FindSeeds14,PageSeeds13,VaultSeeds14,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,vault.POOL_V1_VAULT_AUTHORITY_SEED,
    Array.to_slice,Array.make_val] at heads

/-- The three row-implied CREATE assignments have the exact extended seed
lists and the same required key as the FIND observations that require them. -/
theorem find_create_alignment14 (accounts : Fin 8 → solana_account_info.AccountInfo)
    (authority : solana_pubkey.Pubkey) (mint laneMaster poolBytes laneBytes : Array U8 32#usize)
    (lane m l p v a : U8) (i : Fin 3) :
    (CreateSeeds14 mint laneMaster poolBytes laneBytes lane m l p v a (FindCreateIndex14 i)).val =
      (FindSeeds14 poolBytes laneBytes i).val ++
        [Array.to_slice (Array.make 1#usize [FindBump14 p v a i])] ∧
    CreateKey14 accounts authority (FindCreateIndex14 i) = FindKey14 accounts authority i := by
  fin_cases i <;> simp [CreateSeeds14,FindSeeds14,FindCreateIndex14,FindBump14,CreateKey14,FindKey14,
    PageCreate14,PageSeeds13,VaultCreate14,VaultSeeds14,Array.to_slice,Array.make_val]

def PdaAssignments14 (pool authority : solana_pubkey.Pubkey) (accounts : Fin 8 → solana_account_info.AccountInfo)
    (mint laneMaster poolBytes laneBytes : Array U8 32#usize) (lane m l p v a : U8) : Prop :=
  Functional13 (Assignments14 [0,1,2] (fun i => (FindSeeds14 poolBytes laneBytes i,pool))
    (fun i => Result.ok (FindKey14 accounts authority i,FindBump14 p v a i))) ∧
  Functional13 (Assignments14 [0,1,2,3,4] (fun i => (CreateSeeds14 mint laneMaster poolBytes laneBytes lane m l p v a i,pool))
    (fun i => Result.ok (core.result.Result.Ok (CreateKey14 accounts authority i) :
      core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))) ∧
  ∀ i : Fin 3,
    (CreateSeeds14 mint laneMaster poolBytes laneBytes lane m l p v a (FindCreateIndex14 i)).val =
      (FindSeeds14 poolBytes laneBytes i).val ++ [Array.to_slice (Array.make 1#usize [FindBump14 p v a i])] ∧
    CreateKey14 accounts authority (FindCreateIndex14 i) = FindKey14 accounts authority i

theorem pda_assignments14 (pool authority : solana_pubkey.Pubkey) (accounts : Fin 8 → solana_account_info.AccountInfo)
    (mint laneMaster poolBytes laneBytes : Array U8 32#usize) (lane m l p v a : U8) :
    PdaAssignments14 pool authority accounts mint laneMaster poolBytes laneBytes lane m l p v a := by
  refine ⟨assignments_functional14 _ _ _ ?_,assignments_functional14 _ _ _ ?_,find_create_alignment14 accounts authority mint laneMaster poolBytes laneBytes lane m l p v a⟩
  · intro i j equal
    exact find_seeds_injective14 poolBytes laneBytes (congrArg Prod.fst equal)
  · intro i j equal
    exact create_seeds_injective14 mint laneMaster poolBytes laneBytes lane m l p v a (congrArg Prod.fst equal)

#print axioms create_seeds_injective14
#print axioms find_seeds_injective14
#print axioms find_create_alignment14
#print axioms pda_assignments14
end AspisRefine.BorrowFix14
end
