import AspisWeakFresh49
import AspisRolloverOwnedStatement34

/-! Round 49, part 2d. FreshRollover with a program-owned next page; as `AspisWeak29_49.lean` with `Antecedent34`, `stages34`
(AspisRolloverOwnedStages34.lean:131) and `shape34` (AspisRolloverOwnedShape34.lean:31). -/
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
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
open AspisRefine.BorrowFix29 AspisRefine.BorrowFix30
open AspisRefine.BorrowFix26Plug AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix16Plug
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine.BorrowFix49 AspisRefine.BorrowFix48 AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Split11

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

def Antecedent34w
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  Antecedent26w .rollover pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧
  PageProgramOwned34 pool a root

theorem stages34w
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h : Antecedent34w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 96#usize) (laneLen pageLen : Usize),
      pair_forest.load_deposit_inputs_v1 pool (Entry30 a) data = .ok (.Ok inputs) ∧
      pair_forest.select_deposit_page_mode_v1 pool (Entry30 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshRollover .ProgramOwnedZeroed next bump,4#usize,11#usize)) ∧
      (∃ r, pair_forest.plan_deposit_transfer_v1 pool (Entry30 a) inputs 4#usize 11#usize false r = .ok (.Ok (.Spl plan))) ∧
      history.new_root_page_prefix_one_v1 (a 1).key next inputs.append.root_sequence inputs.append.root =
        .ok prefixBytes ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 3) = .ok (.Ok pageLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (96#usize).val ∧
        (96#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (96#usize).val ≤ pageLen.val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 3) 0#usize 96#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) := by
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have handler' : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry30 a) data rent runtime =
      .ok (.Ok (),runtimeOut) := handler
  have ownerInfo : (a 3).owner = pool := by
    have member := entry_index30 a 3 (by decide)
    have := entryOwner _ _ member
    rw [← this]
    exact pageOwned
  obtain ⟨inputs,is_native,mode,start,count,plan,plan1,idx,len,upd,runtime1,loaded,notNative,selected,planned,prepared,settled,written⟩ :=
    handler_decompose30 pool a data rent runtime runtimeOut handler'
  have countEq := plan_count30 pool a inputs start count is_native rent plan planned
  subst count
  obtain ⟨next,bump,hm,hs,hn⟩ := select_eleven34 fixed.1 pool a ownerInfo inputs.lane
    inputs.append.root_sequence is_native mode start selected
  subst hm hs hn
  obtain ⟨p,hp⟩ := plan_spl30 pool a inputs rent plan planned
  subst hp
  obtain ⟨hi,hl,-⟩ := prepare_zeroed_inv34 solana pool a next bump false 4#usize rent runtime runtime1 idx len upd prepared
  subst hi hl
  obtain ⟨prefixBytes,laneLen,pageLen,prefixOk,laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite⟩ :=
    write_zeroed_inv34 a inputs next bump written
  exact ⟨inputs,next,bump,p,prefixBytes,laneLen,pageLen,loaded,selected,⟨rent,planned⟩,prefixOk,laneRead,pageRead,
    laneFit,pageFit,laneWrite,pageWrite⟩

theorem shape34w
    (h : Antecedent34w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 96#usize) (laneLen pageLen : Usize) (b c w1 w2 : PhysicalAccountState)
      (tokenBody : Execution21) (signers : List solana_pubkey.Pubkey) (ix : solana_instruction.Instruction),
      SourceSites26 pool .rollover a data inputs .ProgramOwnedZeroed bump plan (Array.to_slice prefixBytes) ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 3) = .ok (.Ok pageLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (96#usize).val ∧
        (96#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (96#usize).val ≤ pageLen.val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 3) 0#usize 96#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) ∧
      ix.program_id = pool ∧
      root = .call ix (Entry26 (layout26 .rollover) a) [] b w2 true
        (.seq (.call plan.instruction (Settle26 (layout26 .rollover) a) signers b c true tokenBody)
          (.seq (.atom c w1) (.atom w1 w2))) ∧
      (let child := Execution21.call plan.instruction (Settle26 (layout26 .rollover) a) signers b c true tokenBody
       let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
         account_write.invoke_copy_two_v1 ix infos first second
       AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
         plan.instruction (Settle26 (layout26 .rollover) a) EmptySeeds10 0#usize 2#usize child ∧
       AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
         plan.instruction (Settle26 (layout26 .rollover) a) child) ∧
      WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
      WriteAt10 (a 3) 0#usize 96#usize (Array.to_slice prefixBytes) w1 w2 := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,pageLen,loaded,selected,planned,prefixOk,laneRead,pageRead,
    laneFit,pageFit,laneWrite,pageWrite⟩ := stages34w pool token system a data rent runtime runtimeOut cells lamports
      root entryIx depth top h
  have source : SourceSites26 pool .rollover a data inputs .ProgramOwnedZeroed bump plan
      (Array.to_slice prefixBytes) := ⟨loaded,next,selected,planned,prefixBytes,prefixOk,rfl⟩
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,b',c,w1,w2,sys,tokenBody,signers,ix,ixProgram,shapeSys,chain,shape,rows,wl,wr⟩ :=
    sites inputs .ProgramOwnedZeroed bump plan (Array.to_slice prefixBytes) source
  have sysNil : sys = [] := shapeSys
  subst sysNil
  have bEq : b = b' := chain
  subst bEq
  exact ⟨inputs,next,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,laneRead,pageRead,
    laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩

theorem full_of_weak34 {exec : Exec6} {writes : Writes6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (trace : Raw6 writes exec root)
    (h : Antecedent34w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape34w h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,⟨shapeV,live⟩,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts30 pool token a fixed distinct tokenId inputs plan (plan_of_source30 source)
  obtain ⟨n,decoded⟩ := transfer_class16 token (a 5).key (a 4).key (a 7).key (a 6).key
    plan.amount plan.decimals plan.instruction [] wire
  have hpre : root.pre = b := by rw [shape]; rfl
  have ran : exec plan.instruction b = some c := by
    have v := trace
    rw [shape] at v
    unfold Raw6 at v
    simp only [Execution21.Valid] at v
    obtain ⟨-, ⟨⟨hex, -⟩, -⟩, -⟩ := v
    simpa [Invoke6] using hex
  have shapeV' : NonNativeShape48 token (b (a 7).key) := by rw [← hpre]; exact shapeV
  have live' : Live11 (b (a 7).key) := by rw [← hpre]; exact live
  have nn : NonNative3 token (b (a 7).key) :=
    nonNative_of_touch49 rowF (plan.instruction, []) b c _ program ran decoded
      (Or.inr (Or.inl ⟨(a 5).key, n, rfl⟩)) live' shapeV'
  refine ⟨⟨fixed,dataEq,different,systemId,distinct,modeEntry,?_,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩, pageOwned⟩
  rw [hpre]; exact nn

#print axioms stages34w
#print axioms shape34w
#print axioms full_of_weak34
end AspisRefine.BorrowFix34
end
