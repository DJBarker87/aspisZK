import AspisRolloverOwnedWorld34
import AspisRolloverSites30
import AspisRolloverSatisfier30

/-! Round 34. The source-supplied occurrence `AtSuccessfulSites26` for the witness root
with the program-owned next page: the System prefix is empty, the chain is trivial,
the Token call is the child, and the two writes follow. Then the whole of
`Antecedent26 .rollover` for that root, with `PageProgramOwned34`, and the adopted
METAS-form frame at the Token call (`CpiFrames26`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix34
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable

theorem sites34 (system : solana_pubkey.Pubkey) (c : Ctx30) (d : Distinct30 c.a) (window : Window30 c.a c.V)
    (inputs : pair_forest.DepositInputsV1) (bump : U8)
    (ours : SourceSites26 c.pool .rollover c.a OneData10 inputs .ProgramOwnedZeroed bump
      (Plan14 c.token c.V) (Array.to_slice c.prefixBytes))
    (nextSame : inputs.next_lane_image = c.next)
    (beforeSource : vaultAmount1 (b30 c (c.V 4).key) = some 1)
    (beforeVault : vaultAmount1 (b30 c (c.V 6).key) = some 0)
    (copySdk : account_write.invoke_copy_two_v1 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .rollover) c.a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead,
         VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead))) :
    AtSuccessfulSites26 c.pool c.token system .rollover c.a OneData10 (OwnedRoot34 c) := by
  obtain ⟨w3,w4,w5,w6,w7⟩ := window
  have kSource : (c.V 4).key = (c.a 5).key := by rw [w4]
  have kVault : (c.V 6).key = (c.a 7).key := by rw [w6]
  have different : (c.V 4).key ≠ (c.V 6).key := by
    rw [kSource,kVault]; exact ne30 c.a d 5 7 (by omega) (by omega) (by omega)
  have sourceAt : c34 c (c.V 4).key = SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead := by
    simp [c34,CopiesPost10]
  have vaultAt : c34 c (c.V 6).key = VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead := by
    simp [c34,CopiesPost10,Ne.symm different]
  have afterSource : vaultAmount1 (c34 c (c.V 4).key) = some 0 := by
    rw [sourceAt]
    exact amount_from_data10 _ c.base c.token c.sourceHead 0#u8 (by
      simp [SourceCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have afterVault : vaultAmount1 (c34 c (c.V 6).key) = some 1 := by
    rw [vaultAt]
    exact amount_from_data10 _ c.base c.token c.vaultHead 1#u8 (by
      simp [VaultCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have raw := transfer_one_observations10 c.token (c.V 4).key (c.V 6).key different (b30 c) (c34 c)
    beforeSource beforeVault afterSource afterVault (by
      intro key hs hd; simp [c34,CopiesPost10,hs,hd])
  have hs : Settle26 (layout26 .rollover) c.a = SettlementSlice10 c.V := by
    apply Slice.ext
    simp only [settle30_val,SettlementSlice10,Slice.from_val]
    rw [← w3,← w4,← w5,← w6,← w7]
  have copyRow := (copy_joint10 c.V (Plan14 c.token c.V).instruction [(c.a 6).key] (b30 c) (c34 c)
    (.atom (b30 c) (c34 c))
    (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead)
    (VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)
    (by rw [← hs]; exact copySdk) (congrArg (fun x => x.copied_data.deref) sourceAt.symm)
    (congrArg (fun x => x.copied_data.deref) vaultAt.symm)).2
  intro inputs' prep' bump' plan' prefix' source'
  obtain ⟨ii,pp,uu,xx,ss⟩ := source_sites_unique30 c.pool c.a OneData10 _ _ _ _ _ _ _ _ _ _ ours source'
  subst ii; subst pp; subst uu; subst xx; subst ss
  refine ⟨b30 c,b30 c,c34 c,w1_34 c,w2_34 c,[],.atom (b30 c) (c34 c),[(c.a 6).key],
    EntryInstruction30 c.pool c.a,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · rw [hs]
    refine ⟨copyRow,?_⟩
    intro _ _ key domain
    exact ⟨.transfer (c.V 4).key (c.V 6).key 1,
      transfer_one_decodes2 c.token (c.V 4).key (c.V 3).key (c.V 6).key (c.V 5).key,raw key domain⟩
  · rw [nextSame]
    exact write_joint10 _ _ _ _ _
  · exact write_joint10 _ _ _ _ _

theorem token_frame34 (c : Ctx30) :
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [tokenCall34 c] 0 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .rollover) c.a) (tokenCall34 c) := by
  intro reached key unpassed
  have metas : (Plan14 c.token c.V).instruction.accounts.val =
      [⟨(c.V 4).key,false,true⟩,⟨(c.V 3).key,false,false⟩,⟨(c.V 6).key,false,true⟩,⟨(c.V 5).key,true,false⟩] := rfl
  rw [metas] at unpassed
  have sourceDifferent : key ≠ (c.V 4).key :=
    Ne.symm (unpassed ⟨(c.V 4).key,false,true⟩ (by simp))
  have vaultDifferent : key ≠ (c.V 6).key :=
    Ne.symm (unpassed ⟨(c.V 6).key,false,true⟩ (by simp))
  change c34 c key = b30 c key
  simp [c34,CopiesPost10,sourceDifferent,vaultDifferent]

theorem owned_cpi_frames34 (c : Ctx30) : CpiFrames26 (OwnedRoot34 c) := by
  show ChildFrames26 _
  refine ⟨?_,trivial,trivial⟩
  exact token_frame34 c

#print axioms sites34
#print axioms token_frame34
#print axioms owned_cpi_frames34
end AspisRefine.BorrowFix34
end
