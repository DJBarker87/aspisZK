import AspisRolloverWorld40
import AspisRolloverSites30

/-! Round 40. The source-supplied occurrence `AtSuccessfulSites26` for the rollover tree
`RolloverRoot40 c` whose System leg is any list of one to three System calls (`LegFacts40R`):
`sites30` with the single `create_account` call replaced by the leg. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40R
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix39
attribute [local instance] Classical.propDecidable

theorem sites40r (system : solana_pubkey.Pubkey) (c : Ctx40R) (d : Distinct30 c.a) (window : Window30 c.a c.V)
    (inputs : pair_forest.DepositInputsV1) (bump : U8)
    (ours : SourceSites26 c.pool .rollover c.a OneData10 inputs .CreateOrAllocateSystemOwned bump
      (Plan14 c.token c.V) (Array.to_slice c.prefixBytes))
    (nextSame : inputs.next_lane_image = c.next)
    (legf : LegFacts40R system c.pool c.a c.lam (b40r c) (c.leg (b40r c)))
    (beforeSource : vaultAmount1 (b40r c (c.V 4).key) = some 1)
    (beforeVault : vaultAmount1 (b40r c (c.V 6).key) = some 0)
    (copySdk : account_write.invoke_copy_two_v1 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .rollover) c.a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead,
         VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead))) :
    AtSuccessfulSites26 c.pool c.token system .rollover c.a OneData10 (RolloverRoot40 c) := by
  obtain ⟨w3,w4,w5,w6,w7⟩ := window
  have kSource : (c.V 4).key = (c.a 5).key := by rw [w4]
  have kVault : (c.V 6).key = (c.a 7).key := by rw [w6]
  have kMint : (c.V 3).key = (c.a 4).key := by rw [w3]
  have kAuth : (c.V 5).key = (c.a 6).key := by rw [w5]
  have different : (c.V 4).key ≠ (c.V 6).key := by
    rw [kSource,kVault]; exact ne30 c.a d 5 7 (by omega) (by omega) (by omega)
  have sourcePage : (c.V 4).key ≠ (c.a 3).key := by
    rw [kSource]; exact ne30 c.a d 5 3 (by omega) (by omega) (by omega)
  have vaultPage : (c.V 6).key ≠ (c.a 3).key := by
    rw [kVault]; exact ne30 c.a d 7 3 (by omega) (by omega) (by omega)
  have sourcePayer : (c.V 4).key ≠ (c.a 9).key := by
    rw [kSource]; exact ne30 c.a d 5 9 (by omega) (by omega) (by omega)
  have vaultPayer : (c.V 6).key ≠ (c.a 9).key := by
    rw [kVault]; exact ne30 c.a d 7 9 (by omega) (by omega) (by omega)
  have sourceB' : fin40r c (c.V 4).key = b40r c (c.V 4).key := by
    exact legf.keys _ sourcePage sourcePayer
  have vaultB' : fin40r c (c.V 6).key = b40r c (c.V 6).key := by
    exact legf.keys _ vaultPage vaultPayer
  have sourceAt : c40r c (c.V 4).key = SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead := by
    simp [c40r,CopiesPost10]
  have vaultAt : c40r c (c.V 6).key = VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead := by
    simp [c40r,CopiesPost10,Ne.symm different]
  have afterSource : vaultAmount1 (c40r c (c.V 4).key) = some 0 := by
    rw [sourceAt]
    exact amount_from_data10 _ c.base c.token c.sourceHead 0#u8 (by
      simp [SourceCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have afterVault : vaultAmount1 (c40r c (c.V 6).key) = some 1 := by
    rw [vaultAt]
    exact amount_from_data10 _ c.base c.token c.vaultHead 1#u8 (by
      simp [VaultCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have raw := transfer_one_observations10 c.token (c.V 4).key (c.V 6).key different (fin40r c) (c40r c)
    (by rw [sourceB']; exact beforeSource) (by rw [vaultB']; exact beforeVault) afterSource afterVault (by
      intro key hs hd; simp [c40r,CopiesPost10,hs,hd])
  have hs : Settle26 (layout26 .rollover) c.a = SettlementSlice10 c.V := by
    apply Slice.ext
    simp only [settle30_val,SettlementSlice10,Slice.from_val]
    rw [← w3,← w4,← w5,← w6,← w7]
  have copyRow := (copy_joint10 c.V (Plan14 c.token c.V).instruction [(c.a 6).key] (fin40r c) (c40r c)
    (.atom (fin40r c) (c40r c))
    (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead)
    (VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)
    (by rw [← hs]; exact copySdk) (congrArg (fun x => x.copied_data.deref) sourceAt.symm)
    (congrArg (fun x => x.copied_data.deref) vaultAt.symm)).2
  intro inputs' prep' bump' plan' prefix' source'
  obtain ⟨ii,pp,uu,xx,ss⟩ := source_sites_unique30 c.pool c.a OneData10 _ _ _ _ _ _ _ _ _ _ ours source'
  subst ii; subst pp; subst uu; subst xx; subst ss
  refine ⟨b40r c,fin40r c,c40r c,w1_40r c,w2_40r c,sys40r c,.atom (fin40r c) (c40r c),[(c.a 6).key],
    EntryInstruction30 c.pool c.a,rfl,legf.shape,legf.chain,rfl,?_,?_,?_⟩
  · rw [hs]
    refine ⟨copyRow,?_⟩
    intro _ _ key domain
    exact ⟨.transfer (c.V 4).key (c.V 6).key 1,
      transfer_one_decodes2 c.token (c.V 4).key (c.V 3).key (c.V 6).key (c.V 5).key,raw key domain⟩
  · rw [nextSame]
    exact write_joint10 _ _ _ _ _
  · exact write_joint10 _ _ _ _ _

#print axioms sites40r
end AspisRefine.BorrowFix40R
end
