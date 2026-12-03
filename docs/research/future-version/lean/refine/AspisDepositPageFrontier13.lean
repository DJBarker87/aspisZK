import AspisDepositLoadRelative13

/-! Exact next composition frontier. The positive selection adapter below
has local decoder precursors; the page-image goal is not assumed by the
relative load theorem and is not an adopted external row. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix13
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
attribute [local instance] Classical.propDecidable

def PageSeeds13 (laneBytes : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    Array.to_slice laneBytes,Array.to_slice (core.num.U64.to_le_bytes (0#u64))])

/-- Only the digest encoders' returned bytes occur in this image. -/
def PageImage13 (laneBytes first second : Array U8 32#usize) : Array U8 8256#usize :=
  Array.make 8256#usize
    ([65#u8,83#u8,80#u8,82#u8,1#u8,8#u8,1#u8,0#u8] ++ laneBytes.val ++
      List.replicate 16 (0#u8) ++ [2#u8,0#u8] ++ List.replicate 6 (0#u8) ++
      first.val ++ second.val ++ List.replicate 8128 (0#u8)) (by
        simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,
          Array.length_eq,UScalar.ofNatCore_val_eq])

/-- The one missing positive codec lemma at the selection frontier. This is
an open proposition, not a hypothesis added to Closed or to Obs. Inverse
SDK observations are explicit; no page-helper success is assumed. -/
def PageImageDecodesGoal13 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  AspisContracts.CoreOptionResultCombinators.poolDeposit10 →
  AspisContracts.SdkTypeModels.poolPubkeyEq →
  ∀ (laneKey : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (first second : Digest12) (firstBytes secondBytes : Array U8 32#usize),
    CanonicalWords11 first → CanonicalWords11 second →
    solana_pubkey.Pubkey.new_from_array laneBytes = .ok laneKey →
    aspis_statement.atomic_statement.encode_digest_canonical first = .ok firstBytes →
    aspis_statement.atomic_statement.encode_digest_canonical second = .ok secondBytes →
    history.validate_root_page_bytes (Array.to_slice (PageImage13 laneBytes firstBytes secondBytes)) laneKey (0#u64) =
      .ok (.Ok ⟨laneKey,0#u64,0#u64,2#u16⟩) ∧
    history.read_retained_root (Array.to_slice (PageImage13 laneBytes firstBytes secondBytes))
      ⟨laneKey,0#u64,0#u64,2#u16⟩ (1#u64) = .ok (.Ok second)

theorem word_zip_self13 (xs : List U32) :
    List.allM (fun x : U32 × U32 => Result.ok (decide (x.1 = x.2))) (xs.zip xs) = .ok true := by
  have diagonal : ∀ ys : List U32,
      List.allM (fun x : U32 × U32 => Result.ok (decide (x.1 = x.2)))
        (ys.map (fun x => (x,x))) = .ok true := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x ys ih => simp [List.allM,ih]
  simpa [List.zip] using diagonal xs

/-- Selection's positive SDK boundary. Decoder equations are local pure
precursors whose joint derivation from PageImageDecodesGoal13 remains open. -/
theorem select_from_page13
    (pool token loader : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (lane : Lane12) (laneBytes : Array U8 32#usize) (pageBytes : Array U8 8256#usize)
    (bump : U8) (fixed : Fixed10)
    (pubkeyEqTotality13 : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (asRefTotality13 : AspisContracts.SdkTypeModels.poolAsRef10) (locationTarget : RootLocationGoal12)
    (indexOne : lane.tree.next_leaf_index = 1#u64)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (Accounts13 pool token loader raw 2) = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice pageBytes))
    (keyBytes : solana_pubkey.Pubkey.to_bytes (raw 1).key = .ok laneBytes)
    (find : solana_pubkey.Pubkey.find_program_address (PageSeeds13 laneBytes) pool = .ok ((raw 2).key,bump))
    (decode : history.validate_root_page_bytes (Array.to_slice pageBytes) (raw 1).key (0#u64) =
      .ok (.Ok ⟨(raw 1).key,0#u64,0#u64,2#u16⟩))
    (retained : history.read_retained_root (Array.to_slice pageBytes)
      ⟨(raw 1).key,0#u64,0#u64,2#u16⟩ (1#u64) = .ok (.Ok lane.tree.root)) :
    let a := Accounts13 pool token loader raw
    pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2) lane (2#u64) false =
      .ok (.Ok (.ExistingSamePage ⟨(raw 1).key,0#u64,0#u64,2#u16⟩,3#usize,8#usize)) := by
  dsimp only
  obtain ⟨loc1,loc1Ok,page1,slot1⟩ := locationTarget (1#u64)
  obtain ⟨loc2,loc2Ok,page2,slot2⟩ := locationTarget (2#u64)
  have page1Eq : loc1.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using page1
  have page2Eq : loc2.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using page2
  have slot1Eq : loc1.slot = 1#u16 := by apply UScalar.eq_of_val_eq; simpa using slot1
  have asRef := asRefTotality13 (raw 1).key laneBytes keyBytes
  have eqRow := pubkeyEqTotality13
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have findOk : history.pool_v1_root_page_address pool (raw 1).key (0#u64) = .ok ((raw 2).key,bump) := by
    simpa [history.pool_v1_root_page_address,asRef,PageSeeds13,lift,bind_tc_eq] using find
  simp [Accounts13] at borrow
  have add : U16.wrapping_add (1#u16) (1#u16) = 2#u16 := by rfl
  simp [pair_forest.select_deposit_page_mode_v1,pair_forest.deposit_expected_accounts_v1,indexOne,loc1Ok,loc2Ok,page1Eq,page2Eq,
    pair_forest.FOREST_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT,pair_forest.validate_lane_current_page,
    history.require_program_account,history.require_root_page_address,findOk,borrow,read,decode,retained,
    Accounts13,eqRow,slot1Eq,add,U16.size,U16.numBits,core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default,core.result.Result.Insts.CoreOpsTry.branch,
    core.array.equality.PartialEqArray.ne,core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq,aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,word_zip_self13,lift,bind_tc_eq]

#print axioms PageImageDecodesGoal13
#print axioms word_zip_self13
#print axioms select_from_page13
end AspisRefine.BorrowFix13
end
