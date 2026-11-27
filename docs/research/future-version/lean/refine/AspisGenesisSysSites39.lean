import AspisGenesisSysWorld39

/-! Round 38. The source-supplied occurrence `AtSuccessfulSites26` for the
genesis root: one System create call (builder `create_account`, addressing
the new page, paid by the payer), one Token call (copy-two row and
amount-effect row), the lane write and the page-prefix write. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix39
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30
open AspisRefine.BorrowFix38
attribute [local instance] Classical.propDecidable

theorem sites39 (system : solana_pubkey.Pubkey) (c : Ctx39) (d : Distinct28 c.a) (window : Window38 c.a c.V)
    (inputs : pair_forest.DepositInputsV1) (bump : U8)
    (ours : SourceSites26 c.pool .genesis c.a OneData10 inputs .CreateOrAllocateSystemOwned bump
      (Plan14 c.token c.V) (Array.to_slice c.prefixBytes))
    (nextSame : inputs.next_lane_image = c.next)
    (legf : LegFacts39 system c.pool c.a c.lam (b39 c) (c.leg (b39 c)))
    (beforeSource : vaultAmount1 (b39 c (c.V 4).key) = some 1)
    (beforeVault : vaultAmount1 (b39 c (c.V 6).key) = some 0)
    (copySdk : account_write.invoke_copy_two_v1 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .genesis) c.a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead,
         VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead))) :
    AtSuccessfulSites26 c.pool c.token system .genesis c.a OneData10 (GenesisRoot39 c) := by
  obtain ⟨w3,w4,w5,w6,w7⟩ := window
  have kSource : (c.V 4).key = (c.a 4).key := by rw [w4]
  have kVault : (c.V 6).key = (c.a 6).key := by rw [w6]
  have kMint : (c.V 3).key = (c.a 3).key := by rw [w3]
  have kAuth : (c.V 5).key = (c.a 5).key := by rw [w5]
  have different : (c.V 4).key ≠ (c.V 6).key := by
    rw [kSource,kVault]; exact ne38 c.a d 4 6 (by omega) (by omega) (by omega)
  have sourcePage : (c.V 4).key ≠ (c.a 2).key := by
    rw [kSource]; exact ne38 c.a d 4 2 (by omega) (by omega) (by omega)
  have vaultPage : (c.V 6).key ≠ (c.a 2).key := by
    rw [kVault]; exact ne38 c.a d 6 2 (by omega) (by omega) (by omega)
  have sourcePayer : (c.V 4).key ≠ (c.a 8).key := by
    rw [kSource]; exact ne38 c.a d 4 8 (by omega) (by omega) (by omega)
  have vaultPayer : (c.V 6).key ≠ (c.a 8).key := by
    rw [kVault]; exact ne38 c.a d 6 8 (by omega) (by omega) (by omega)
  have sourceB' : fin39 c (c.V 4).key = b39 c (c.V 4).key := by
    exact legf.keys _ sourcePage sourcePayer
  have vaultB' : fin39 c (c.V 6).key = b39 c (c.V 6).key := by
    exact legf.keys _ vaultPage vaultPayer
  have sourceAt : c39 c (c.V 4).key = SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead := by
    simp [c39,CopiesPost10]
  have vaultAt : c39 c (c.V 6).key = VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead := by
    simp [c39,CopiesPost10,Ne.symm different]
  have afterSource : vaultAmount1 (c39 c (c.V 4).key) = some 0 := by
    rw [sourceAt]
    exact amount_from_data10 _ c.base c.token c.sourceHead 0#u8 (by
      simp [SourceCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have afterVault : vaultAmount1 (c39 c (c.V 6).key) = some 1 := by
    rw [vaultAt]
    exact amount_from_data10 _ c.base c.token c.vaultHead 1#u8 (by
      simp [VaultCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have raw := transfer_one_observations10 c.token (c.V 4).key (c.V 6).key different (fin39 c) (c39 c)
    (by rw [sourceB']; exact beforeSource) (by rw [vaultB']; exact beforeVault) afterSource afterVault (by
      intro key hs hd; simp [c39,CopiesPost10,hs,hd])
  have hs : Settle26 (layout26 .genesis) c.a = SettlementSlice10 c.V := by
    apply Slice.ext
    rw [settle26_genesis]
    simp only [SettlementSlice10,Slice.from_val]
    rw [← w3,← w4,← w5,← w6,← w7]
  have copyRow := (copy_joint10 c.V (Plan14 c.token c.V).instruction [(c.a 5).key] (fin39 c) (c39 c)
    (.atom (fin39 c) (c39 c))
    (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead)
    (VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)
    (by rw [← hs]; exact copySdk) (congrArg (fun x => x.copied_data.deref) sourceAt.symm)
    (congrArg (fun x => x.copied_data.deref) vaultAt.symm)).2
  intro inputs' prep' bump' plan' prefix' source'
  obtain ⟨ii,pp,uu,xx,ss⟩ := source_sites_unique28 c.pool c.a OneData10 _ _ _ _ _ _ _ _ _ _ ours source'
  subst ii; subst pp; subst uu; subst xx; subst ss
  refine ⟨b39 c,fin39 c,c39 c,w1_39 c,w2_39 c,sys39 c,.atom (fin39 c) (c39 c),[(c.a 5).key],
    EntryInstruction28 c.pool c.a,rfl,legf.shape,legf.chain,rfl,?_,?_,?_⟩
  · rw [hs]
    refine ⟨copyRow,?_⟩
    intro _ _ key domain
    exact ⟨.transfer (c.V 4).key (c.V 6).key 1,
      transfer_one_decodes2 c.token (c.V 4).key (c.V 3).key (c.V 6).key (c.V 5).key,raw key domain⟩
  · rw [nextSame]
    exact write_joint10 _ _ _ _ _
  · exact write_joint10 _ _ _ _ _

#print axioms sites39
end AspisRefine.BorrowFix39
end
