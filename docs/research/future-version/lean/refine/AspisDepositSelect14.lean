import AspisDepositLoad14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13

def ObsSelect14 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (laneBytes : Array U8 32#usize) (pageBytes : Array U8 8256#usize) (bump : U8)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok guard,release) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice pageBytes) ∧
  solana_pubkey.Pubkey.to_bytes (a 1).key = .ok laneBytes ∧
  solana_pubkey.Pubkey.find_program_address (PageSeeds13 laneBytes) pool = .ok ((a 2).key,bump)

/-- The page image uses the codec targets' returned bytes. No decoder
success is an observation: it is derived from the named page target. -/
theorem select_relative14
    (pool token loader : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (lane : Lane12) (laneBytes : Array U8 32#usize) (fixed : Fixed10)
    (digestTarget : DigestEncodingGoal12) (pageTarget : PageImageDecodesGoal13)
    (locationTarget : RootLocationGoal12)
    (indexOne : lane.tree.next_leaf_index = 1#u64)
    (canonical : CanonicalWords11 lane.tree.root) :
    ∃ pageImage : Array U8 8256#usize,
      ∀ (bump : U8) (guard : core.cell.Ref (Slice U8))
        (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit),
      ObsSelect14 pool (Accounts13 pool token loader raw) laneBytes pageImage bump guard release →
      pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 (Accounts13 pool token loader raw))
        (Accounts13 pool token loader raw 1) (Accounts13 pool token loader raw 2) lane (2#u64) false =
        .ok (.Ok (.ExistingSamePage ⟨(raw 1).key,0#u64,0#u64,2#u16⟩,3#usize,8#usize)) := by
  obtain ⟨neRow,eqRow,_,optionRow,asRefRow⟩ := five_premises_from_fixed14 fixed
  obtain ⟨firstBytes,firstEncode⟩ := digestTarget ZeroDigest11 zero_canonical11
  obtain ⟨secondBytes,secondEncode⟩ := digestTarget lane.tree.root canonical
  refine ⟨PageImage13 laneBytes firstBytes secondBytes,?_⟩
  intro bump guard release obs
  obtain ⟨borrow,read,keyBytes,find⟩ := obs
  have keyBytes' : solana_pubkey.Pubkey.to_bytes (raw 1).key = .ok laneBytes := by
    simpa only [Accounts13] using keyBytes
  have constructed := fixed.2.1.1 (raw 1).key laneBytes keyBytes'
  obtain ⟨decode,retained⟩ := pageTarget neRow optionRow eqRow (raw 1).key laneBytes
    ZeroDigest11 lane.tree.root firstBytes secondBytes zero_canonical11 canonical
    constructed firstEncode secondEncode
  exact select_from_page13 pool token loader raw lane laneBytes _ bump fixed eqRow asRefRow
    locationTarget indexOne guard release borrow read keyBytes' find decode retained

#print axioms select_relative14
end AspisRefine.BorrowFix14
end
