import AspisDepositSelect14
import AspisWithdrawPageThree52
import AspisPoolDigestRoundtrip

/-! Round 54, part 1a. The page of the ExistingSamePage deposit with its first retained root a parameter, and what the deposit's two
page splices make of it.

`select_relative54` is `select_relative14` (AspisDepositSelect14.lean:20) with the first retained root `z` (canonical) in place of
`ZeroDigest11`, and with the page image written as a definite value, `PageImage13 laneBytes (digestEncoderBytes z)
(digestEncoderBytes lane.tree.root)`, instead of an existentially returned image: the encoders' returned bytes are `digestEncoderBytes`
(`digest_encoder_returns`, AspisPoolDigestRoundtrip.lean:39). At `z = ZeroDigest11` it is the round 14 selection.

`page_splices54` is the page after the deposit's two writes (root bytes over [128,160), then the two filled bytes `3, 0` over [56,58)):
it is exactly `PageImage52` (the page of the withdrawal at the two-leaf lane, AspisWithdrawPageThree52.lean:20) with the deposit's new root
as third root. A statement about byte lists only; no digest is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix54
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash52

theorem select_relative54
    (z : Digest12) (zc : CanonicalWords11 z)
    (pool token loader : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (lane : Lane12) (laneBytes : Array U8 32#usize) (fixed : Fixed10)
    (pageTarget : PageImageDecodesGoal13) (locationTarget : RootLocationGoal12)
    (indexOne : lane.tree.next_leaf_index = 1#u64)
    (canonical : CanonicalWords11 lane.tree.root) :
    ∀ (bump : U8) (guard : core.cell.Ref (Slice U8))
      (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit),
    ObsSelect14 pool (Accounts13 pool token loader raw) laneBytes
      (PageImage13 laneBytes (digestEncoderBytes z) (digestEncoderBytes lane.tree.root)) bump guard release →
    pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 (Accounts13 pool token loader raw))
      (Accounts13 pool token loader raw 1) (Accounts13 pool token loader raw 2) lane (2#u64) =
      .ok (.Ok (.ExistingSamePage ⟨(raw 1).key,0#u64,0#u64,2#u16⟩,3#usize,8#usize)) := by
  obtain ⟨neRow,eqRow,_,optionRow,asRefRow⟩ := five_premises_from_fixed14 fixed
  intro bump guard release obs
  obtain ⟨borrow,read,keyBytes,find⟩ := obs
  have keyBytes' : solana_pubkey.Pubkey.to_bytes (raw 1).key = .ok laneBytes := by
    simpa only [Accounts13] using keyBytes
  have constructed := fixed.2.1.1 (raw 1).key laneBytes keyBytes'
  obtain ⟨decode,retained⟩ := pageTarget neRow optionRow eqRow (raw 1).key laneBytes
    z lane.tree.root (digestEncoderBytes z) (digestEncoderBytes lane.tree.root) zc canonical
    constructed (digest_encoder_returns z) (digest_encoder_returns lane.tree.root)
  exact select_from_page13 pool token loader raw lane laneBytes _ bump fixed eqRow asRefRow
    locationTarget indexOne guard release borrow read keyBytes' find decode retained

theorem page_splices54 (lane first second root : Array U8 32#usize) :
    let p := (PageImage13 lane first second).val
    let p1 := p.take 128 ++ root.val ++ p.drop 160
    p1.take 56 ++ [3#u8,0#u8] ++ p1.drop 58 = (PageImage52 lane first second root).val := by
  have ll := lane.length_eq
  have fl := first.length_eq
  have sl := second.length_eq
  have rl := root.length_eq
  simp only [UScalar.ofNatCore_val_eq] at ll fl sl rl
  simp [-List.reduceReplicate,PageImage13,PageImage52,Array.make,List.take_append,List.drop_append,ll,fl,sl,rl,
    List.drop_replicate,List.take_of_length_le]

#print axioms select_relative54
#print axioms page_splices54
end AspisRefine.BorrowFix54
end
