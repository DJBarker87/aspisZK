import AspisGenesisWorld28

/-! Round 28, item (h), part 2. The source-supplied occurrence
AtSuccessfulSites26 for the genesis root with the program-owned zeroed page:
one Token call (copy-two row and amount-effect row), the lane write and the
page-prefix write. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix28
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable

theorem genesis_sites28 (pool token system : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo) (d : Distinct28 a)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (next : Array U8 768#usize) (prefixBytes : Array U8 128#usize)
    (inputs : pair_forest.DepositInputsV1) (bump : U8)
    (ours : SourceSites26 pool .genesis a OneData10 inputs .ProgramOwnedZeroed bump
      (Plan14 token (View8 a)) (Array.to_slice prefixBytes))
    (nextSame : inputs.next_lane_image = next)
    (beforeSource : vaultAmount1 (EntryWorld28 a cells lamports rest (a 4).key) = some 1)
    (beforeVault : vaultAmount1 (EntryWorld28 a cells lamports rest (a 6).key) = some 0)
    (copySdk : account_write.invoke_copy_two_v1 (Plan14 token (View8 a)).instruction
      (Settle26 (layout26 .genesis) a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 token (View8 a) cells lamports base sourceHead,
         VaultCopy10 token (View8 a) cells lamports base vaultHead))) :
    AtSuccessfulSites26 pool token system .genesis a OneData10
      (GenesisRoot28 pool token a cells lamports base rest sourceHead vaultHead next prefixBytes) := by
  let b := EntryWorld28 a cells lamports rest
  let c := CpiAfter28 token a cells lamports base rest sourceHead vaultHead
  let w1 := LaneAfter28 token a cells lamports base rest sourceHead vaultHead next
  let w2 := PageAfter28 token a cells lamports base rest sourceHead vaultHead next prefixBytes
  let ix := (Plan14 token (View8 a)).instruction
  have different : (a 4).key ≠ (a 6).key := by
    intro h; have wrong := d 4 6 (by omega) (by omega) h; omega
  have sourceAt : c (a 4).key = SourceCopy10 token (View8 a) cells lamports base sourceHead := by
    simp [c,CpiAfter28,CopiesPost10,View8]
  have vaultAt : c (a 6).key = VaultCopy10 token (View8 a) cells lamports base vaultHead := by
    simp [c,CpiAfter28,CopiesPost10,View8,Ne.symm different]
  have afterSource : vaultAmount1 (c (a 4).key) = some 0 := by
    rw [sourceAt]
    exact amount_from_data10 _ base token sourceHead 0#u8 (by
      simp [SourceCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have afterVault : vaultAmount1 (c (a 6).key) = some 1 := by
    rw [vaultAt]
    exact amount_from_data10 _ base token vaultHead 1#u8 (by
      simp [VaultCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have raw := transfer_one_observations10 token (a 4).key (a 6).key different b c
    beforeSource beforeVault afterSource afterVault (by
      intro key hs hd; simp [c,CpiAfter28,CopiesPost10,View8,hs,hd,b])
  have hs : Settle26 (layout26 .genesis) a = SettlementSlice10 (View8 a) := settle28_eq a
  have copyRow := (copy_joint10 (View8 a) ix [(a 5).key] b c (.atom b c)
    (SourceCopy10 token (View8 a) cells lamports base sourceHead) (VaultCopy10 token (View8 a) cells lamports base vaultHead)
    (by rw [← hs]; exact copySdk) (congrArg (fun x => x.copied_data.deref) sourceAt.symm)
    (congrArg (fun x => x.copied_data.deref) vaultAt.symm)).2
  intro inputs' prep' bump' plan' prefix' source'
  obtain ⟨ii,pp,uu,xx,ss⟩ := source_sites_unique28 pool a OneData10 _ _ _ _ _ _ _ _ _ _ ours source'
  subst ii; subst pp; subst uu; subst xx; subst ss
  refine ⟨b,b,c,w1,w2,[],.atom b c,[(a 5).key],EntryInstruction28 pool a,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · rw [hs]
    refine ⟨copyRow,?_⟩
    intro _ _ key domain
    exact ⟨.transfer (a 4).key (a 6).key 1,
      transfer_one_decodes2 token (a 4).key (a 3).key (a 6).key (a 5).key,raw key domain⟩
  · rw [nextSame]
    exact write_joint10 _ _ _ _ _
  · exact write_joint10 _ _ _ _ _

#print axioms genesis_sites28
end AspisRefine.BorrowFix28
end
