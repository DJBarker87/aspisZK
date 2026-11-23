import AspisRolloverBad31

/-! Round 31. The round 30 finding, compiled: after a System call, the trace
`RolloverRoot31` (the round 30 witness trace with the page left by the System
call replaced by an empty page and the vault data emptied in the final state)
satisfies `Antecedent26 .rollover`, `CpiFrames26`, candidate row S, the
System-owned next page and `SysMetas30`, and the copy the helper returned is
not the page the System call left (`ReadBack30` fails), and `Frames4` fails at
the vault. So `ReadBack30`, or a premise that implies it, cannot be dropped from
the statement: `Antecedent26` does not link the physical post-state of the
System call to the helper's copy. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix31
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28
open AspisRefine.PoolHash3 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem readback_finding31
    (system : solana_pubkey.Pubkey) (c : Ctx30) (d : Distinct30 c.a) (window : Window30 c.a c.V)
    (rest : PhysicalAccountState) (hrest : c.rest = rest)
    (fixed : Fixed10) (programsDifferent : c.pool ≠ c.token)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (builderRow : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
    (laneOwner : (c.a 1).owner = c.pool) (pageOwner : (c.a 2).owner = c.pool)
    (nextOwner : (c.a 3).owner = system) (vaultOwner : (c.a 7).owner = c.token)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried c.cells)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : SystemMetas30 c.ix (c.a 9).key (c.a 3).key)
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
    (builder : solana_system_interface.instruction.create_account (c.a 9).key (c.a 3).key c.required 8256#u64
      c.pool = .ok c.ix)
    (copySdk : account_write.invoke_copy_two_v1 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .rollover) c.a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead,
         VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)))
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (handler : pair_forest.process_pair_forest_deposit_with_runtime_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 c.pool (Entry30 c.a) OneData10
      rent runtime = .ok (.Ok (),runtimeOut)) 
    (laneSlice : Slice U8)
    (selectOk : pair_forest.select_deposit_page_mode_v1 c.pool (Entry30 c.a) (c.a 1) (c.a 2)
      inputs.lane inputs.append.root_sequence =
      .ok (.Ok (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 bump,4#usize,11#usize)))
    (loadOk : pair_forest.load_deposit_inputs_v1 c.pool (Entry30 c.a) OneData10 = .ok (.Ok inputs))
    (asRef : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (c.a 1).key = .ok laneSlice)
    (createOk : processor.create_or_allocate_pda_copy_v1 solana () (c.a 9) (c.a 3) (c.a 10) 8256#usize c.pool
      (PageSeeds30 laneSlice 1#u64 bump) = .ok (.Ok (CreatedPage30 c.pool c.lam),())) :
    let root := RolloverRoot31 c
    (Antecedent26 .rollover c.pool c.token system c.a OneData10 rent runtime runtimeOut c.cells c.lamports root
      (EntryInstruction30 c.pool c.a) 1#usize 1#usize ∧
     CpiFrames26 root ∧ SystemBodies26 system root) ∧
    PageSystemOwned30 system c.a root ∧ SysMetas30 system c.a root ∧
    ¬ ReadBack30 c.pool system c.a OneData10 root ∧
    ¬ Frames4 c.pool c.token (c.a 7).key [] root := by
  intro root
  have main := rollover_antecedent31 system c d window rest hrest fixed programsDifferent systemTokenRow systemId builderRow laneOwner pageOwner nextOwner vaultOwner carried cloneRow metas sourceGuard vaultGuard laneGuard sourceRelease vaultRelease laneRelease sourceBorrow sourceRead vaultBorrow vaultRead laneImage laneBorrow laneRead laneCounter nextEmpty lengths empty balances tokenId heightSdk topSdk inputs bump ours nextSame builder copySdk rent runtime runtimeOut handler
  have systemToken : system ≠ c.token := systemTokenRow system c.token systemId tokenId
  refine ⟨main,?_,?_,?_,?_⟩
  · change (b30 c (c.a 3).key).copied_owner = system
    unfold b30
    rw [entry_world_at30 c.a d c.cells c.lamports c.rest 3 (by omega)]
    exact nextOwner
  · intro entryIx b w2 sys tok rest hroot hshape p mem ix infos signers b' c' success body hp m hm
    have sysEq := sys_eq31 system c systemToken entryIx b w2 sys tok rest hroot hshape
    subst sysEq
    have pEq : p = sysCall31 c := by simpa using mem
    subst pEq
    simp only [sysCall31,Execution21.call.injEq] at hp
    obtain ⟨hix,-⟩ := hp
    subst hix
    exact metas.2.2 m hm
  · intro hRB
    have shape : PrefixShape26 system (c.a 9) (c.a 3) (SystemInfos26 (layout26 .rollover) c.a)
        .CreateOrAllocateSystemOwned [sysCall31 c] := by
      obtain ⟨system',systemId',programId⟩ := builderRow _ _ _ _ _ _ builder
      have sysEq : system' = system := Result.ok_injective (systemId'.symm.trans systemId)
      subst sysEq
      refine ⟨Or.inl rfl,?_⟩
      intro p member
      rw [List.mem_singleton] at member
      subst p
      exact ⟨c.ix,[(c.a 9).key,(c.a 3).key],b30 c,b'31 c,.atom (b30 c) (b'31 c),rfl,programId,
        (c.a 9).key,(c.a 3).key,true,true,.create (c.a 9).key (c.a 3).key c.pool c.required 8256#u64 builder,rfl,
        Or.inl rfl⟩
    obtain ⟨q,hq,hpost⟩ := hRB (EntryInstruction30 c.pool c.a) (b30 c) (w2_31 c) [sysCall31 c] (tokenCall31 c)
      (.seq (.atom (c31 c) (w1_31 c)) (.atom (w1_31 c) (w2_31 c))) () () rfl shape inputs 1#u64 bump laneSlice
      loadOk selectOk asRef (CreatedPage30 c.pool c.lam) createOk
    have qEq : q = sysCall31 c := by simpa using hq.symm
    subst qEq
    have atPage : (sysCall31 c).post (c.a 3).key = ShortPage31 c := by
      simp [sysCall31,Execution21.post,b'31]
    rw [atPage] at hpost
    have created := createdPage_len30 c.pool c.lam
    rw [← hpost] at created
    have lengths := congrArg (fun u : Usize => u.val) created
    simp [ShortPage31,alloc.vec.Vec.len,alloc.vec.Vec.val,zeroBytes3,Array.repeat,Array.to_slice,
      -List.reduceReplicate] at lengths
  · intro hF
    obtain ⟨w3,w4,w5,w6,w7⟩ := window
    have kVault : (c.V 6).key = (c.a 7).key := by rw [w6]
    have kSource : (c.V 4).key = (c.a 5).key := by rw [w4]
    have vaultLane : (c.a 7).key ≠ (c.a 1).key := ne30 c.a d 7 1 (by omega) (by omega) (by omega)
    have vaultSource : (c.a 7).key ≠ (c.V 4).key := by
      rw [kSource]; exact ne30 c.a d 7 5 (by omega) (by omega) (by omega)
    have amount : vaultAmount1 (VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead) = some 1 :=
      amount_from_data10 _ c.base c.token c.vaultHead 1#u8 (by
        simp [VaultCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
    have len165 : (VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead).copied_data.deref.val.length
        = 165 := by
      unfold vaultAmount1 at amount
      by_contra hne
      simp [hne] at amount
    have hVL : (c.V 6).key ≠ (c.a 1).key := by rw [kVault]; exact vaultLane
    have hVS : (c.V 6).key ≠ (c.V 4).key := by rw [kVault]; exact vaultSource
    have atVault : w1_31 c (c.a 7).key = VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead := by
      rw [← kVault]
      simp [w1_31,Splice10,c31,CopiesPost10,hVL,hVS]
    have step := hF rfl programsDifferent (fun _ => rfl)
    have atom : Frames4 c.pool c.token (c.a 7).key [c.pool] (.atom (w1_31 c) (w2_31 c)) := by
      have step' : Frames4 c.pool c.token (c.a 7).key [c.pool] (Body26 [sysCall31 c] (tokenCall31 c)
        (.seq (.atom (c31 c) (w1_31 c)) (.atom (w1_31 c) (w2_31 c)))) := step
      exact step'.2.2.2
    change (w2_31 c (c.a 7).key).copied_data = (w1_31 c (c.a 7).key).copied_data at atom
    have w2At : w2_31 c (c.a 7).key = {w1_31 c (c.a 7).key with copied_data := EmptyData31} := by
      simp [w2_31]
    rw [w2At,atVault] at atom
    have lengths := congrArg (fun x : alloc.vec.Vec U8 => x.deref.val.length) atom
    have hE : EmptyData31.deref.val.length = 0 := by
      simp [EmptyData31,alloc.vec.Vec.deref,alloc.vec.Vec.val,zeroBytes3,Array.repeat,Array.to_slice]
    simp only [] at lengths
    rw [hE] at lengths
    omega

#print axioms readback_finding31
end AspisRefine.BorrowFix31
end
