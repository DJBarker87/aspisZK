import AspisRolloverSatisfier30
import AspisDepositPdaConsistency14

/-! Round 30. The finite check of the address-derivation observations of the
rollover: the four FIND calls (current page 0, vault, vault authority, next
page 1) and the six CREATE assignments implied by the adopted find row (master,
lane, page 0, vault, authority, page 1). Seeds are pairwise distinct, so the
function-of-arguments check holds; the two page seeds differ in the page
number bytes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash30
attribute [local instance] Classical.propDecidable

def FindSeeds30 (poolBytes laneBytes : Array U8 32#usize) (i : Fin 4) : Slice (Slice U8) :=
  if i = 0 then PageSeedsAt30 laneBytes 0#u64
  else if i = 1 then VaultSeeds14 vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED poolBytes
  else if i = 2 then VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED poolBytes
  else PageSeedsAt30 laneBytes 1#u64

def FindBump30 (p v a q : U8) (i : Fin 4) : U8 := if i = 0 then p else if i = 1 then v else if i = 2 then a else q

def FindKey30 (V : Fin 8 → solana_account_info.AccountInfo) (a : Nat → solana_account_info.AccountInfo)
    (authority : solana_pubkey.Pubkey) (i : Fin 4) : solana_pubkey.Pubkey :=
  if i = 0 then (a 2).key else if i = 1 then (V 6).key else if i = 2 then authority else (a 3).key

def CreateSeeds30 (mint laneMaster poolBytes laneBytes : Array U8 32#usize) (lane : U8)
    (m l p v ab q : U8) (i : Fin 6) : Slice (Slice U8) :=
  if i = 0 then MasterSeeds12 mint m
  else if i = 1 then LaneSeeds13 laneMaster lane l
  else if i = 2 then PageCreate14 laneBytes p
  else if i = 3 then VaultCreate14 vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED poolBytes v
  else if i = 4 then VaultCreate14 vault.POOL_V1_VAULT_AUTHORITY_SEED poolBytes ab
  else SeedsBump30 laneBytes 1#u64 q

def CreateKey30 (V : Fin 8 → solana_account_info.AccountInfo) (a : Nat → solana_account_info.AccountInfo)
    (authority : solana_pubkey.Pubkey) (i : Fin 6) : solana_pubkey.Pubkey :=
  if i = 0 then (a 0).key else if i = 1 then (a 1).key else if i = 2 then (a 2).key
  else if i = 3 then (V 6).key else if i = 4 then authority else (a 3).key

def FindCreateIndex30 (i : Fin 4) : Fin 6 := ⟨i.val + 2,by omega⟩

theorem page_numbers_differ30 (laneBytes : Array U8 32#usize) :
    (core.num.U64.to_le_bytes (0#u64)).val ≠ (core.num.U64.to_le_bytes (1#u64)).val := by
  simp [core.num.U64.to_le_bytes,BitVec.toLEBytes]

theorem find_seeds_injective30 (poolBytes laneBytes : Array U8 32#usize) :
    Function.Injective (FindSeeds30 poolBytes laneBytes) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  have thirds := congrArg (fun s : Slice (Slice U8) => (s.val[2]?).map (fun t => t.val)) equal
  have differ := page_numbers_differ30 laneBytes
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (exfalso
       simp [FindSeeds30,PageSeedsAt30,VaultSeeds14,
         aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
         vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,vault.POOL_V1_VAULT_AUTHORITY_SEED,
         Array.to_slice,Array.make_val] at heads thirds <;>
       first | exact differ thirds | exact differ thirds.symm)

theorem create_seeds_injective30 (mint laneMaster poolBytes laneBytes : Array U8 32#usize) (lane : U8)
    (m l p v ab q : U8) : Function.Injective (CreateSeeds30 mint laneMaster poolBytes laneBytes lane m l p v ab q) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  have thirds := congrArg (fun s : Slice (Slice U8) => (s.val[2]?).map (fun t => t.val)) equal
  have differ := page_numbers_differ30 laneBytes
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (exfalso
       simp [CreateSeeds30,MasterSeeds12,LaneSeeds13,PageCreate14,VaultCreate14,SeedsBump30,
         pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
         aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
         vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,vault.POOL_V1_VAULT_AUTHORITY_SEED,
         Array.to_slice,Array.make_val] at heads thirds <;>
       first | exact differ thirds | exact differ thirds.symm)

theorem find_create_alignment30 (V : Fin 8 → solana_account_info.AccountInfo)
    (a : Nat → solana_account_info.AccountInfo)
    (authority : solana_pubkey.Pubkey) (mint laneMaster poolBytes laneBytes : Array U8 32#usize)
    (lane m l p v ab q : U8) (i : Fin 4) :
    (CreateSeeds30 mint laneMaster poolBytes laneBytes lane m l p v ab q (FindCreateIndex30 i)).val =
      (FindSeeds30 poolBytes laneBytes i).val ++
        [Array.to_slice (Array.make 1#usize [FindBump30 p v ab q i])] ∧
    CreateKey30 V a authority (FindCreateIndex30 i) = FindKey30 V a authority i := by
  fin_cases i <;> simp [CreateSeeds30,FindSeeds30,FindCreateIndex30,FindBump30,CreateKey30,FindKey30,
    PageCreate14,PageSeedsAt30,SeedsBump30,VaultCreate14,VaultSeeds14,Array.to_slice,Array.make_val]

def PdaAssignments30 (pool authority : solana_pubkey.Pubkey) (V : Fin 8 → solana_account_info.AccountInfo)
    (a : Nat → solana_account_info.AccountInfo)
    (mint laneMaster poolBytes laneBytes : Array U8 32#usize) (lane m l p v ab q : U8) : Prop :=
  Functional13 (Assignments14 [0,1,2,3] (fun i => (FindSeeds30 poolBytes laneBytes i,pool))
    (fun i => Result.ok (FindKey30 V a authority i,FindBump30 p v ab q i))) ∧
  Functional13 (Assignments14 [0,1,2,3,4,5]
    (fun i => (CreateSeeds30 mint laneMaster poolBytes laneBytes lane m l p v ab q i,pool))
    (fun i => Result.ok (core.result.Result.Ok (CreateKey30 V a authority i) :
      core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))) ∧
  ∀ i : Fin 4,
    (CreateSeeds30 mint laneMaster poolBytes laneBytes lane m l p v ab q (FindCreateIndex30 i)).val =
      (FindSeeds30 poolBytes laneBytes i).val ++ [Array.to_slice (Array.make 1#usize [FindBump30 p v ab q i])] ∧
    CreateKey30 V a authority (FindCreateIndex30 i) = FindKey30 V a authority i

theorem pda_assignments30 (pool authority : solana_pubkey.Pubkey) (V : Fin 8 → solana_account_info.AccountInfo)
    (a : Nat → solana_account_info.AccountInfo)
    (mint laneMaster poolBytes laneBytes : Array U8 32#usize) (lane m l p v ab q : U8) :
    PdaAssignments30 pool authority V a mint laneMaster poolBytes laneBytes lane m l p v ab q := by
  refine ⟨assignments_functional14 _ _ _ ?_,assignments_functional14 _ _ _ ?_,
    find_create_alignment30 V a authority mint laneMaster poolBytes laneBytes lane m l p v ab q⟩
  · intro i j equal
    exact find_seeds_injective30 poolBytes laneBytes (congrArg Prod.fst equal)
  · intro i j equal
    exact create_seeds_injective30 mint laneMaster poolBytes laneBytes lane m l p v ab q (congrArg Prod.fst equal)

#print axioms find_seeds_injective30
#print axioms create_seeds_injective30
#print axioms pda_assignments30
end AspisRefine.BorrowFix30
end
