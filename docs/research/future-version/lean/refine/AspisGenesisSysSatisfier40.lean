import AspisGenesisSysExtras40

/-! Round 40. `Antecedent26 .genesis` for `GenesisRoot39 c`, the genesis tree whose System leg is
any list of one to three System calls (`LegFacts39`), from supplied primitive observations,
the stage results and the handler equation. It is `genesis_sys_antecedent38` with the single
`create_account` call replaced by the leg: the premises `builderRow`, `builder` and `metas` of
that theorem are replaced by `LegFacts39` of the leg (program ids, builder provenance, metas
and frames of every call), and the occurrence is `sites39`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40G
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix38
open AspisRefine.BorrowFix39 AspisRefine.BorrowFix40 AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable

theorem atoms_succeeded40 (ix : solana_instruction.Instruction) :
    ∀ body : Execution21, AtomsFrame26 ix body → AllCallsSucceeded body
  | .atom _ _, _ => trivial
  | .seq x y, h => ⟨atoms_succeeded40 ix x h.1,atoms_succeeded40 ix y h.2.1⟩
  | .call .., h => h.elim

theorem allSucceeded_root40 (system : solana_pubkey.Pubkey) (c : Ctx39)
    (legf : LegFacts39 system c.pool c.a c.lam (b39 c) (c.leg (b39 c))) :
    AllCallsSucceeded (GenesisRoot39 c) := by
  have split := foldr_pred30 AllCallsSucceeded (fun _ _ => Iff.rfl) (sys39 c)
    (.seq (tokenCall39 c) (.seq (.atom (c39 c) (w1_39 c)) (.atom (w1_39 c) (w2_39 c))))
  refine ⟨rfl,?_⟩
  refine split.2 ⟨?_,?_,trivial,trivial⟩
  · intro p hp
    obtain ⟨ix,signers,b,c',body,rfl,program,-⟩ := legf.shape.2 p hp
    refine ⟨rfl,?_⟩
    obtain ⟨-,-,frame⟩ := legf.bodies _ hp program rfl
    exact atoms_succeeded40 ix body frame
  · exact ⟨rfl,trivial⟩

theorem genesis_antecedent40
    (system : solana_pubkey.Pubkey) (c : Ctx39) (d : Distinct28 c.a) (window : Window38 c.a c.V)
    (rest : PhysicalAccountState) (hrest : c.rest = rest)
    (fixed : Fixed10) (programsDifferent : c.pool ≠ c.token)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (laneOwner : (c.a 1).owner = c.pool)
    (nextOwner : (c.a 2).owner = system) (vaultOwner : (c.a 6).owner = c.token)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried c.cells)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (legf : LegFacts39 system c.pool c.a c.lam (b39 c) (c.leg (b39 c)))
    (sourceGuard vaultGuard laneGuard : core.cell.Ref (Slice U8))
    (sourceRelease vaultRelease laneRelease :
      core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (sourceBorrow : solana_account_info.AccountInfo.try_borrow_data (c.a 4) = .ok (.Ok sourceGuard,sourceRelease))
    (sourceRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref sourceGuard =
      .ok (AspisRefine.BorrowFix10.TokenImage10 c.base c.token c.sourceHead 1#u8).copied_data.deref)
    (vaultBorrow : solana_account_info.AccountInfo.try_borrow_data (c.a 6) = .ok (.Ok vaultGuard,vaultRelease))
    (vaultRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref vaultGuard =
      .ok (AspisRefine.BorrowFix10.TokenImage10 c.base c.token c.vaultHead 0#u8).copied_data.deref)
    (laneImage : Array U8 768#usize)
    (laneBorrow : solana_account_info.AccountInfo.try_borrow_data (c.a 1) = .ok (.Ok laneGuard,laneRelease))
    (laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref laneGuard = .ok (Array.to_slice laneImage))
    (laneCounter : ((laneImage.val.drop 88).take 8) = List.replicate 8 (0#u8))
    (nextEmpty : (c.cells (c.a 2).data).val = [])
    (lengths : ∀ j, j < 10 → solana_account_info.AccountInfo.data_len (c.a j) =
      .ok (Slice.len (c.cells (c.a j).data)))
    (empty : ∀ j, j < 10 → solana_account_info.AccountInfo.data_is_empty (c.a j) =
      .ok (decide ((c.cells (c.a j).data).val = [])))
    (balances : ∀ j, j < 10 → solana_account_info.AccountInfo.impl.lamports (c.a j) =
      .ok (c.lamports (c.a j).lamports))
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok c.token)
    (heightSdk : processor.runtime_stack_height_v1 = .ok (1#usize))
    (topSdk : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize))
    (inputs : pair_forest.DepositInputsV1) (bump : U8)
    (ours : SourceSites26 c.pool .genesis c.a OneData10 inputs .CreateOrAllocateSystemOwned bump
      (Plan14 c.token c.V) (Array.to_slice c.prefixBytes))
    (nextSame : inputs.next_lane_image = c.next)
    (copySdk : account_write.invoke_copy_two_v1 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .genesis) c.a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead,
         VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)))
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (handler : pair_forest.process_pair_forest_deposit_with_runtime_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 c.pool (Entry28 c.a) OneData10
      rent runtime = .ok (.Ok (),runtimeOut)) :
    let root := GenesisRoot39 c
    Antecedent26 .genesis c.pool c.token system c.a OneData10 rent runtime runtimeOut c.cells c.lamports root
      (EntryInstruction28 c.pool c.a) 1#usize 1#usize ∧
    CpiFrames26 root ∧ SystemBodies26 system root := by
  dsimp only
  obtain ⟨w3,w4,w5,w6,w7⟩ := window
  have window' : Window38 c.a c.V := ⟨w3,w4,w5,w6,w7⟩
  have sourceData := entry_read28 c.a d c.cells c.lamports rest carried 4 (by omega) _ _ _ sourceBorrow sourceRead
  have vaultData := entry_read28 c.a d c.cells c.lamports rest carried 6 (by omega) _ _ _ vaultBorrow vaultRead
  have laneData := entry_read28 c.a d c.cells c.lamports rest carried 1 (by omega) _ _ _ laneBorrow laneRead
  subst hrest
  have kSource : (c.V 4).key = (c.a 4).key := by rw [w4]
  have kVault : (c.V 6).key = (c.a 6).key := by rw [w6]
  have sourceAmount : vaultAmount1 (b39 c (c.V 4).key) = some 1 := by
    rw [kSource]
    exact amount_from_data10 _ c.base c.token c.sourceHead 1#u8 sourceData
  have vaultAmount : vaultAmount1 (b39 c (c.V 6).key) = some 0 := by
    rw [kVault]
    exact amount_from_data10 _ c.base c.token c.vaultHead 0#u8 vaultData
  have mode : ModeEntry26 c.pool system .genesis c.a (GenesisRoot39 c).pre := by
    change (c.a 1).owner = c.pool ∧ LaneNext26 (b39 c) (c.a 1).key 0 ∧
      PageFresh26 c.pool system (b39 c) (c.a 2).key
    refine ⟨laneOwner,?_,Or.inl ?_⟩
    · unfold LaneNext26
      have laneEq : (b39 c (c.a 1).key).copied_data.deref = Array.to_slice laneImage := laneData
      rw [laneEq]
      refine ⟨by simp,?_⟩
      have bytes : (((Array.to_slice laneImage).val.drop 88).take 8) = List.replicate 8 (0#u8) := by
        simpa [Array.to_slice] using laneCounter
      rw [bytes]
      exact little_endian_zero28 8
    · have atPage := entry_world_at28 c.a d c.cells c.lamports c.rest 2 (by omega)
      refine ⟨?_,?_⟩
      · change (EntryWorld28 c.a c.cells c.lamports c.rest (c.a 2).key).copied_owner = system
        rw [atPage]; exact nextOwner
      · change (EntryWorld28 c.a c.cells c.lamports c.rest (c.a 2).key).copied_data.deref.val = []
        rw [atPage]
        simpa [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val] using nextEmpty
  have domain : NonNative3 c.token ((GenesisRoot39 c).pre (c.a (3 + 3)).key) := by
    change NonNative3 c.token (b39 c (c.a 6).key)
    have imageDomain := (token_image_amount10 c.base c.token c.vaultHead 0#u8).1
    refine ⟨?_,?_,?_,?_⟩
    · unfold b39; rw [entry_world_at28 c.a d c.cells c.lamports c.rest 6 (by omega)]; exact vaultOwner
    · simpa only [b39,vaultData] using imageDomain.2.1
    · simpa only [b39,vaultData] using imageDomain.2.2.1
    · simpa only [b39,vaultData] using imageDomain.2.2.2
  have entryRows : AspisContracts.EntryData c.cells (Entry28 c.a) (GenesisRoot39 c) ∧
      AspisContracts.EntryLamports c.lamports (Entry28 c.a) (GenesisRoot39 c) ∧
      AspisContracts.EntryOwner (Entry28 c.a) (GenesisRoot39 c) :=
    entry_world_rows28 c.a d c.cells c.lamports c.rest (EntryInstruction28 c.pool c.a) (w2_39 c)
      (Body26 (sys39 c) (tokenCall39 c) (.seq (.atom (c39 c) (w1_39 c)) (.atom (w1_39 c) (w2_39 c))))
  have sites := sites39 system c d window' inputs bump ours nextSame legf
    sourceAmount vaultAmount copySdk
  refine ⟨⟨fixed,rfl,programsDifferent,systemId,fun i j hi hj h => d i j hi hj h,mode,domain,carried,
    entryRows.1,entryRows.2.1,entryRows.2.2,cloneRow,
    metadata28 c.a c.cells c.lamports lengths empty balances,sites,tokenId,⟨rfl,[],_,_,true,_,rfl⟩,?_,topSdk,rfl,rfl,?_,handler⟩,
    genesis_cpi_frames39 system c legf,
    genesis_bodies39 system c ?_ legf⟩
  · intro _; exact heightSdk
  · exact allSucceeded_root40 system c legf
  · exact systemTokenRow system c.token systemId tokenId

#print axioms atoms_succeeded40
#print axioms allSucceeded_root40
#print axioms genesis_antecedent40
end AspisRefine.BorrowFix40G
end
