import AspisRolloverExtras40
import AspisRolloverSatisfier30

/-! Round 40. `Antecedent26 .rollover` for `RolloverRoot40 c`, the rollover tree whose System leg
is any list of one to three System calls (`LegFacts40R`), from supplied primitive observations,
the stage results and the handler equation: `rollover_antecedent30` with the single
`create_account` call replaced by the leg (the premises `builderRow`, `builder` and `metas` of
that theorem are replaced by `LegFacts40R` of the leg, and the occurrence is `sites40r`). -/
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
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix39
open AspisRefine.BorrowFix40 AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable

theorem atoms_succeeded40r (ix : solana_instruction.Instruction) :
    ∀ body : Execution21, AtomsFrame26 ix body → AllCallsSucceeded body
  | .atom _ _, _ => trivial
  | .seq x y, h => ⟨atoms_succeeded40r ix x h.1,atoms_succeeded40r ix y h.2.1⟩
  | .call .., h => h.elim

theorem allSucceeded_root40r (system : solana_pubkey.Pubkey) (c : Ctx40R)
    (legf : LegFacts40R system c.pool c.a c.lam (b40r c) (c.leg (b40r c))) :
    AllCallsSucceeded (RolloverRoot40 c) := by
  have split := foldr_pred30 AllCallsSucceeded (fun _ _ => Iff.rfl) (sys40r c)
    (.seq (tokenCall40r c) (.seq (.atom (c40r c) (w1_40r c)) (.atom (w1_40r c) (w2_40r c))))
  refine ⟨rfl,?_⟩
  refine split.2 ⟨?_,?_,trivial,trivial⟩
  · intro p hp
    obtain ⟨ix,signers,b,c',body,rfl,program,-⟩ := legf.shape.2 p hp
    refine ⟨rfl,?_⟩
    obtain ⟨-,-,frame⟩ := legf.bodies _ hp program rfl
    exact atoms_succeeded40r ix body frame
  · exact ⟨rfl,trivial⟩

theorem rollover_antecedent40r
    (system : solana_pubkey.Pubkey) (c : Ctx40R) (d : Distinct30 c.a) (window : Window30 c.a c.V)
    (rest : PhysicalAccountState) (hrest : c.rest = rest)
    (fixed : Fixed10) (programsDifferent : c.pool ≠ c.token)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (laneOwner : (c.a 1).owner = c.pool) (pageOwner : (c.a 2).owner = c.pool)
    (nextOwner : (c.a 3).owner = system) (vaultOwner : (c.a 7).owner = c.token)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried c.cells)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (legf : LegFacts40R system c.pool c.a c.lam (b40r c) (c.leg (b40r c)))
    (sourceGuard vaultGuard laneGuard : core.cell.Ref (Slice U8))
    (sourceRelease vaultRelease laneRelease :
      core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (sourceBorrow : solana_account_info.AccountInfo.try_borrow_data (c.a 5) = .ok (.Ok sourceGuard,sourceRelease))
    (sourceRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref sourceGuard =
      .ok (AspisRefine.BorrowFix10.TokenImage10 c.base c.token c.sourceHead 1#u8).copied_data.deref)
    (vaultBorrow : solana_account_info.AccountInfo.try_borrow_data (c.a 7) = .ok (.Ok vaultGuard,vaultRelease))
    (vaultRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref vaultGuard =
      .ok (AspisRefine.BorrowFix10.TokenImage10 c.base c.token c.vaultHead 0#u8).copied_data.deref)
    (laneImage : Array U8 768#usize)
    (laneBorrow : solana_account_info.AccountInfo.try_borrow_data (c.a 1) = .ok (.Ok laneGuard,laneRelease))
    (laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref laneGuard = .ok (Array.to_slice laneImage))
    (laneCounter : littleEndian1 ((laneImage.val.drop 88).take 8) = 255)
    (nextEmpty : (c.cells (c.a 3).data).val = [])
    (lengths : ∀ j, j < 11 → solana_account_info.AccountInfo.data_len (c.a j) =
      .ok (Slice.len (c.cells (c.a j).data)))
    (empty : ∀ j, j < 11 → solana_account_info.AccountInfo.data_is_empty (c.a j) =
      .ok (decide ((c.cells (c.a j).data).val = [])))
    (balances : ∀ j, j < 11 → solana_account_info.AccountInfo.impl.lamports (c.a j) =
      .ok (c.lamports (c.a j).lamports))
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok c.token)
    (heightSdk : processor.runtime_stack_height_v1 = .ok (1#usize))
    (topSdk : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize))
    (inputs : pair_forest.DepositInputsV1) (bump : U8)
    (ours : SourceSites26 c.pool .rollover c.a OneData10 inputs .CreateOrAllocateSystemOwned bump
      (Plan14 c.token c.V) (Array.to_slice c.prefixBytes))
    (nextSame : inputs.next_lane_image = c.next)
    (copySdk : account_write.invoke_copy_two_v1 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .rollover) c.a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead,
         VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)))
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (handler : pair_forest.process_pair_forest_deposit_with_runtime_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 c.pool (Entry30 c.a) OneData10
      rent runtime = .ok (.Ok (),runtimeOut)) :
    let root := RolloverRoot40 c
    Antecedent26 .rollover c.pool c.token system c.a OneData10 rent runtime runtimeOut c.cells c.lamports root
      (EntryInstruction30 c.pool c.a) 1#usize 1#usize ∧
    CpiFrames26 root ∧ SystemBodies26 system root := by
  dsimp only
  obtain ⟨w3,w4,w5,w6,w7⟩ := window
  have window' : Window30 c.a c.V := ⟨w3,w4,w5,w6,w7⟩
  have sourceData := entry_read30 c.a d c.cells c.lamports rest carried 5 (by omega) _ _ _ sourceBorrow sourceRead
  have vaultData := entry_read30 c.a d c.cells c.lamports rest carried 7 (by omega) _ _ _ vaultBorrow vaultRead
  have laneData := entry_read30 c.a d c.cells c.lamports rest carried 1 (by omega) _ _ _ laneBorrow laneRead
  subst hrest
  have kSource : (c.V 4).key = (c.a 5).key := by rw [w4]
  have kVault : (c.V 6).key = (c.a 7).key := by rw [w6]
  have sourceAmount : vaultAmount1 (b40r c (c.V 4).key) = some 1 := by
    rw [kSource]
    exact amount_from_data10 _ c.base c.token c.sourceHead 1#u8 sourceData
  have vaultAmount : vaultAmount1 (b40r c (c.V 6).key) = some 0 := by
    rw [kVault]
    exact amount_from_data10 _ c.base c.token c.vaultHead 0#u8 vaultData
  have mode : ModeEntry26 c.pool system .rollover c.a (RolloverRoot40 c).pre := by
    change (c.a 1).owner = c.pool ∧ (c.a 2).owner = c.pool ∧
      ∃ n : Nat, LaneNext26 (b40r c) (c.a 1).key n ∧ 0 < n ∧ n + 1 < 2^64 ∧ n / 256 ≠ (n + 1) / 256 ∧
        PageFresh26 c.pool system (b40r c) (c.a 3).key
    refine ⟨laneOwner,pageOwner,255,?_,by norm_num,by norm_num,by norm_num,Or.inl ?_⟩
    · unfold LaneNext26
      have laneEq : (b40r c (c.a 1).key).copied_data.deref = Array.to_slice laneImage := laneData
      rw [laneEq]
      refine ⟨by simp,?_⟩
      simpa [Array.to_slice] using laneCounter
    · have atPage := entry_world_at30 c.a d c.cells c.lamports c.rest 3 (by omega)
      refine ⟨?_,?_⟩
      · change (EntryWorld30 c.a c.cells c.lamports c.rest (c.a 3).key).copied_owner = system
        rw [atPage]; exact nextOwner
      · change (EntryWorld30 c.a c.cells c.lamports c.rest (c.a 3).key).copied_data.deref.val = []
        rw [atPage]
        simpa [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val] using nextEmpty
  have domain : NonNative3 c.token ((RolloverRoot40 c).pre (c.a (4 + 3)).key) := by
    change NonNative3 c.token (b40r c (c.a 7).key)
    have imageDomain := (token_image_amount10 c.base c.token c.vaultHead 0#u8).1
    refine ⟨?_,?_,?_,?_⟩
    · unfold b40r; rw [entry_world_at30 c.a d c.cells c.lamports c.rest 7 (by omega)]; exact vaultOwner
    · simpa only [b40r,vaultData] using imageDomain.2.1
    · simpa only [b40r,vaultData] using imageDomain.2.2.1
    · simpa only [b40r,vaultData] using imageDomain.2.2.2
  have entryRows : AspisContracts.EntryData c.cells (Entry30 c.a) (RolloverRoot40 c) ∧
      AspisContracts.EntryLamports c.lamports (Entry30 c.a) (RolloverRoot40 c) ∧
      AspisContracts.EntryOwner (Entry30 c.a) (RolloverRoot40 c) :=
    entry_world_rows30 c.a d c.cells c.lamports c.rest (EntryInstruction30 c.pool c.a) (w2_40r c)
      (Body26 (sys40r c) (tokenCall40r c) (.seq (.atom (c40r c) (w1_40r c)) (.atom (w1_40r c) (w2_40r c))))
  have sites := sites40r system c d window' inputs bump ours nextSame legf
    sourceAmount vaultAmount copySdk
  refine ⟨⟨fixed,rfl,programsDifferent,systemId,fun i j hi hj h => d i j hi hj h,mode,domain,carried,
    entryRows.1,entryRows.2.1,entryRows.2.2,cloneRow,
    metadata30 c.a c.cells c.lamports lengths empty balances,sites,tokenId,⟨rfl,[],_,_,true,_,rfl⟩,?_,topSdk,rfl,rfl,?_,handler⟩,
    rollover_cpi_frames40r system c legf,
    rollover_bodies40r system c ?_ legf⟩
  · intro _; exact heightSdk
  · exact allSucceeded_root40r system c legf
  · exact systemTokenRow system c.token systemId tokenId

#print axioms atoms_succeeded40r
#print axioms allSucceeded_root40r
#print axioms rollover_antecedent40r
end AspisRefine.BorrowFix40R
end
