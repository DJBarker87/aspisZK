import AspisWeakFresh49
import AspisGenesisPhysical29

/-! Round 49, part 2c. FreshGenesis with a program-owned page: `Antecedent29w` is `Antecedent29` over `Antecedent26w .genesis`;
`stages29w` and `shape29w` are `stages29` and `shape29` (AspisGenesisSites29.lean:61, AspisGenesisShape29.lean:28) with the
hypothesis type replaced, statements and proofs otherwise unchanged (neither proof uses the state clause); `full_of_weak29` is
the congruence `Antecedent29w` + row F + raw validity of the root gives `Antecedent29`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix29
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine.BorrowFix49 AspisRefine.BorrowFix48 AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Split11

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

def Antecedent29w
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  Antecedent26w .genesis pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧
  PageProgramOwned29 pool a root

theorem stages29w
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h : Antecedent29w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 128#usize) (laneLen pageLen : Usize),
      pair_forest.load_deposit_inputs_v1 pool (Entry28 a) data = .ok (.Ok inputs) ∧
      pair_forest.select_deposit_page_mode_v1 pool (Entry28 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshGenesis .ProgramOwnedZeroed bump,3#usize,10#usize)) ∧
      (∃ r, pair_forest.plan_deposit_transfer_v1 pool (Entry28 a) inputs 3#usize 10#usize false r = .ok (.Ok (.Spl plan))) ∧
      history.new_root_page_prefix_two_v1 (a 1).key 0#u64 0#u64 inputs.lane.tree.root
        inputs.append.root = .ok prefixBytes ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 2) = .ok (.Ok pageLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (128#usize).val ∧
        (128#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (128#usize).val ≤ pageLen.val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 2) 0#usize 128#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) := by
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have handler' : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry28 a) data rent runtime =
      .ok (.Ok (),runtimeOut) := handler
  have ownerInfo : (a 2).owner = pool := by
    have member := entry_index29 a 2 (by decide)
    have := entryOwner _ _ member
    rw [← this]
    exact pageOwned
  obtain ⟨inputs,is_native,mode,start,count,plan,idx,len,upd,runtime1,loaded,notNative,selected,planned,prepared,written⟩ :=
    handler_decompose29 pool a data rent runtime runtimeOut handler'
  have countEq := plan_count29 pool a inputs start count is_native rent plan planned
  subst count
  obtain ⟨bump,hm,hs,hn⟩ := select_ten29 fixed.1 pool (Entry28 a) (a 1) (a 2) ownerInfo inputs.lane
    inputs.append.root_sequence is_native mode start selected
  subst hm hs hn
  obtain ⟨p,hp⟩ := plan_spl29 pool a inputs rent plan planned
  subst hp
  obtain ⟨hi,hl⟩ := prepare_zeroed_inv29 solana pool (Entry28 a) (a 1) (a 2) bump false 3#usize rent runtime runtime1 idx len upd prepared
  subst hi hl
  obtain ⟨prefixBytes,laneLen,pageLen,prefixOk,laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite⟩ :=
    write_genesis_inv29 a inputs bump written
  exact ⟨inputs,bump,p,prefixBytes,laneLen,pageLen,loaded,selected,⟨rent,planned⟩,prefixOk,laneRead,pageRead,
    laneFit,pageFit,laneWrite,pageWrite⟩

theorem shape29w
    (h : Antecedent29w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 128#usize) (laneLen pageLen : Usize) (b c w1 w2 : PhysicalAccountState)
      (tokenBody : Execution21) (signers : List solana_pubkey.Pubkey) (ix : solana_instruction.Instruction),
      SourceSites26 pool .genesis a data inputs .ProgramOwnedZeroed bump plan (Array.to_slice prefixBytes) ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 2) = .ok (.Ok pageLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (128#usize).val ∧
        (128#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (128#usize).val ≤ pageLen.val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 2) 0#usize 128#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) ∧
      ix.program_id = pool ∧
      root = .call ix (Entry26 (layout26 .genesis) a) [] b w2 true
        (.seq (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b c true tokenBody)
          (.seq (.atom c w1) (.atom w1 w2))) ∧
      (let child := Execution21.call plan.instruction (Settle26 (layout26 .genesis) a) signers b c true tokenBody
       let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
         account_write.invoke_copy_two_v1 ix infos first second
       AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
         plan.instruction (Settle26 (layout26 .genesis) a) EmptySeeds10 0#usize 2#usize child ∧
       AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
         plan.instruction (Settle26 (layout26 .genesis) a) child) ∧
      WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
      WriteAt10 (a 2) 0#usize 128#usize (Array.to_slice prefixBytes) w1 w2 := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,pageLen,loaded,selected,planned,prefixOk,laneRead,pageRead,
    laneFit,pageFit,laneWrite,pageWrite⟩ := stages29w pool token system a data rent runtime runtimeOut cells lamports
      root entryIx depth top h
  have source : SourceSites26 pool .genesis a data inputs .ProgramOwnedZeroed bump plan (Array.to_slice prefixBytes) :=
    ⟨loaded,selected,planned,prefixBytes,prefixOk,rfl⟩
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
  exact ⟨inputs,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,laneRead,pageRead,
    laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩

theorem full_of_weak29 {exec : Exec6} {writes : Writes6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (trace : Raw6 writes exec root)
    (h : Antecedent29w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape29w h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,⟨shapeV,live⟩,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts29 pool token a fixed distinct tokenId inputs plan source.2.2.1
  obtain ⟨n,decoded⟩ := transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
    plan.amount plan.decimals plan.instruction [] wire
  have hpre : root.pre = b := by rw [shape]; rfl
  have ran : exec plan.instruction b = some c := by
    have v := trace
    rw [shape] at v
    unfold Raw6 at v
    simp only [Execution21.Valid] at v
    obtain ⟨-, ⟨⟨hex, -⟩, -⟩, -⟩ := v
    simpa [Invoke6] using hex
  have shapeV' : NonNativeShape48 token (b (a 6).key) := by rw [← hpre]; exact shapeV
  have live' : Live11 (b (a 6).key) := by rw [← hpre]; exact live
  have nn : NonNative3 token (b (a 6).key) :=
    nonNative_of_touch49 rowF (plan.instruction, []) b c _ program ran decoded
      (Or.inr (Or.inl ⟨(a 4).key, n, rfl⟩)) live' shapeV'
  refine ⟨⟨fixed,dataEq,different,systemId,distinct,modeEntry,?_,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩, pageOwned⟩
  rw [hpre]; exact nn

#print axioms stages29w
#print axioms shape29w
#print axioms full_of_weak29
end AspisRefine.BorrowFix29
end
