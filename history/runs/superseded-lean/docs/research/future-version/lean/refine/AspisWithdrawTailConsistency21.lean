import AspisWithdrawRegistry21
import AspisWithdrawNextBoundary21
import AspisWithdrawVerifierPrechecks21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def FullReadSites21 : List (Fin 17) := [0,1,2,2,3,4,11,12,13,4,7,8,2,3,4]
def FullCloneSites21 : List (Fin 17) := [10,0,1,2,7,8,16,9,12,11,13,14,15]

def FullCreateSeeds21 (inputs : pair_forest.TerminalInputsV1) (bytes : Fin 18 → Array U8 32#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize)
    (rb eb : U8) (i : Fin 8) : Slice (Slice U8) :=
  if h : i.val < 6 then PrefixCreateSeeds21 inputs bytes hints ⟨i.val,h⟩
  else if i = 6 then Array.to_slice (Array.make 3#usize [AspisX2.registry.POOL_V1_VERIFIER_REGISTRY_SEED,
    Array.to_slice (bytes 0),Array.to_slice (Array.make 1#usize [rb])])
  else Array.to_slice (Array.make 5#usize [AspisX2.registry.POOL_V1_VERIFIER_ENTRY_SEED,
    Array.to_slice (bytes 0),Array.to_slice profile,Array.to_slice release,Array.to_slice (Array.make 1#usize [eb])])

def FullCreateRole21 (i : Fin 8) : Fin 17 :=
  if h : i.val < 6 then PrefixCreateRole21 ⟨i.val,h⟩ else if i = 6 then 7 else 8

def FullFindSeeds21 (bytes : Fin 18 → Array U8 32#usize) (profile release : Array U8 32#usize) (i : Fin 3) : Slice (Slice U8) :=
  if i = 0 then VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0)
  else if i = 1 then RegistrySeeds21 (bytes 0) else EntrySeeds21 (bytes 0) profile release

def FullFindRole21 (i : Fin 3) : Fin 17 := if i = 0 then 14 else if i = 1 then 7 else 8

def FullFindBump21 (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (rb eb : U8) (i : Fin 3) : U8 :=
  if i = 0 then hints.vault_authority else if i = 1 then rb else eb

theorem full_create_injective21 (inputs : pair_forest.TerminalInputsV1) (bytes : Fin 18 → Array U8 32#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8) :
    Function.Injective (FullCreateSeeds21 inputs bytes hints profile release rb eb) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [FullCreateSeeds21,PrefixCreateSeeds21,LayoutCreateSeeds20,LoadCreateSeeds19,
    MasterSeeds12,CheckpointSeeds19,LaneSeeds13,PageSeeds20,VaultSeeds18,AuthoritySeeds18,
    pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
    pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,vault.POOL_V1_VAULT_AUTHORITY_SEED,
    AspisX2.registry.POOL_V1_VERIFIER_REGISTRY_SEED,AspisX2.registry.POOL_V1_VERIFIER_ENTRY_SEED,
    Array.to_slice,Array.make_val] at heads

theorem full_find_injective21 (bytes : Fin 18 → Array U8 32#usize) (profile release : Array U8 32#usize) :
    Function.Injective (FullFindSeeds21 bytes profile release) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [FullFindSeeds21,VaultSeeds14,RegistrySeeds21,EntrySeeds21,
    vault.POOL_V1_VAULT_AUTHORITY_SEED,AspisX2.registry.POOL_V1_VERIFIER_REGISTRY_SEED,
    AspisX2.registry.POOL_V1_VERIFIER_ENTRY_SEED,Array.to_slice,Array.make_val] at heads

/-- Supplement to the common preparation table: every later borrow, clone,
FIND/CREATE pair, signed copy, verifier return, write, metadata and final
return-data observation. C is a proposed comparison, not an adopted row. -/
def ObsTailConsistent21 (pool registryKey : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (markerImage : Array U8 208#usize) : Prop :=
  Functional13 (Assignments14 FullReadSites21 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 FullReadSites21 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 FullReadSites21 (fun i => (a i).data) images) ∧
  (∀ i, Cells18 a images (a i).data = images i) ∧
  Functional13 (Assignments14 FullCloneSites21 a (fun i => Result.ok (a i,back i))) ∧
  (∀ i ∈ FullCloneSites21, (a i,back i).1 = a i) ∧
  Functional13 (Assignments14 (List.finRange 8)
    (fun i => (FullCreateSeeds21 inputs bytes hints profile release rb eb i,if i.val < 6 then pool else registryKey))
    (fun i => Result.ok (core.result.Result.Ok (a (FullCreateRole21 i)).key :
      core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))) ∧
  Functional13 (Assignments14 (List.finRange 3)
    (fun i => (FullFindSeeds21 bytes profile release i,if i = 0 then pool else registryKey))
    (fun i => Result.ok ((a (FullFindRole21 i)).key,FullFindBump21 hints rb eb i))) ∧
  (∀ i : Fin 3,
    (FullCreateSeeds21 inputs bytes hints profile release rb eb ⟨i.val+5,by omega⟩).val =
      (FullFindSeeds21 bytes profile release i).val ++
        [Array.to_slice (Array.make 1#usize [FullFindBump21 hints rb eb i])] ∧
    FullCreateRole21 ⟨i.val+5,by omega⟩ = FullFindRole21 i) ∧
  Functional13 [(((Plan21 token a hints.vault_authority).instruction,Settlement18 a,
      SignedSeeds18 (bytes 0) hints.vault_authority,0#usize,2#usize),
    Result.ok (core.result.Result.Ok (v,d) : core.result.Result
      (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError))] ∧
  Functional13 [((VerifierInstruction18 a dispatch,VerifierInfos18 a),
    Result.ok (core.result.Result.Ok (some ((a 9).key,(⟨Array.to_slice verified.result_bytes⟩ : alloc.vec.Vec U8))) :
      core.result.Result (Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)) solana_program_error.ProgramError))] ∧
  Functional13 (Assignments14 (List.finRange 4)
    (fun i : Fin 4 => if i = 0 then (a 2,0#usize,768#usize,Array.to_slice verified.next_lane_image)
      else if i = 1 then (a 3,128#usize,160#usize,Array.to_slice (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root))
      else if i = 2 then (a 3,56#usize,58#usize,Array.to_slice (core.num.U16.to_le_bytes (U16.wrapping_add 2#u16 1#u16)))
      else (a 4,0#usize,208#usize,Array.to_slice markerImage))
    (fun _ => Result.ok (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError))) ∧
  Functional13 (Assignments14 (List.finRange 17) a (fun i => Result.ok (Slice.len (images i)))) ∧
  Functional13 (Assignments14 (List.finRange 17) a (fun i => Result.ok (decide ((images i).val = [])))) ∧
  Functional13 (Assignments14 (List.finRange 17) a (fun i => Result.ok (lamports (a i).lamports))) ∧
  Functional13 [(Array.to_slice verified.result_bytes,Result.ok ())] ∧
  Functional13 [((),Result.ok 1#usize)] ∧ Functional13 [((),Result.ok 1#usize)] ∧
  Functional13 [(((some 2#u64 : Option U64),some verified.authenticated.value.verified_afterstate.next_pair_index),Result.ok true),
    (((some 2#u64 : Option U64),some verified.authenticated.value.verified_afterstate.next_pair_index),Result.ok true)]

theorem tail_consistent21 (pool registryKey : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (markerImage : Array U8 208#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data)) :
    ObsTailConsistent21 pool registryKey a bytes images inputs hints profile release rb eb g r back lamports dispatch verified v d token markerImage := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  refine ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,cells_at18 a images handles,
    assignments_functional14 _ _ _ infos,fun _ _ => rfl,
    assignments_functional14 _ _ _ ?_,assignments_functional14 _ _ _ ?_,?_,
    functional_singleton14 _ _,functional_singleton14 _ _,
    assignments_of_implication14 _ _ _ (fun _ _ _ => rfl),
    assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,?_⟩
  · intro i j equal
    exact full_create_injective21 inputs bytes hints profile release rb eb (congrArg Prod.fst equal)
  · intro i j equal
    exact full_find_injective21 bytes profile release (congrArg Prod.fst equal)
  · intro i
    fin_cases i <;> simp [FullCreateSeeds21,FullFindSeeds21,FullCreateRole21,FullFindRole21,FullFindBump21,
      PrefixCreateSeeds21,PrefixCreateRole21,AuthoritySeeds18,VaultSeeds14,RegistrySeeds21,EntrySeeds21,Array.to_slice,Array.make_val]
  · intro x y hx hy _
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hx hy
    subst x; subst y; rfl

#print axioms full_create_injective21
#print axioms full_find_injective21
#print axioms tail_consistent21
end AspisRefine.BorrowFix21
end
