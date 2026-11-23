import AspisWithdrawTailConsistency21
import AspisWithdrawPageThree52
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix52
open AspisRefine.BorrowFix21 AspisRefine.PoolHash52
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Supplement to the common preparation table: every later borrow, clone,
FIND/CREATE pair, signed copy, verifier return, write, metadata and final
return-data observation. C is a proposed comparison, not an adopted row. -/
def ObsTailConsistent52 (pool registryKey : solana_pubkey.Pubkey)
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
      else if i = 1 then (a 3,160#usize,192#usize,Array.to_slice (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root))
      else if i = 2 then (a 3,56#usize,58#usize,Array.to_slice (core.num.U16.to_le_bytes (U16.wrapping_add 3#u16 1#u16)))
      else (a 4,0#usize,208#usize,Array.to_slice markerImage))
    (fun _ => Result.ok (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError))) ∧
  Functional13 (Assignments14 (List.finRange 17) a (fun i => Result.ok (Slice.len (images i)))) ∧
  Functional13 (Assignments14 (List.finRange 17) a (fun i => Result.ok (decide ((images i).val = [])))) ∧
  Functional13 (Assignments14 (List.finRange 17) a (fun i => Result.ok (lamports (a i).lamports))) ∧
  Functional13 [(Array.to_slice verified.result_bytes,Result.ok ())] ∧
  Functional13 [((),Result.ok 1#usize)] ∧ Functional13 [((),Result.ok 1#usize)] ∧
  Functional13 [(((some 3#u64 : Option U64),some verified.authenticated.value.verified_afterstate.next_pair_index),Result.ok true),
    (((some 3#u64 : Option U64),some verified.authenticated.value.verified_afterstate.next_pair_index),Result.ok true)]

theorem tail_consistent52 (pool registryKey : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (markerImage : Array U8 208#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data)) :
    ObsTailConsistent52 pool registryKey a bytes images inputs hints profile release rb eb g r back lamports dispatch verified v d token markerImage := by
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

#print axioms tail_consistent52
end AspisRefine.BorrowFix52
end
