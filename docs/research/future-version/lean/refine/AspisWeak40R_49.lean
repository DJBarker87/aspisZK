import AspisWeakFresh49
import AspisWeakSysTree49
import AspisRolloverFrames40

/-! Round 49, part 2r. System-created page, mode `rollover`: `Antecedent40w` and `AntecedentB40w` are `Antecedent40` and
`AntecedentB40` over `Antecedent26w .rollover`; `helper_run31w`, `antecedentB40_of40w`, `stages40w`, `shape40w` and
`sys_package40w` are the unchanged-proof copies of the lemmas of the same names with the hypothesis type replaced (none of the
proofs uses the state clause); `full_of_weak40` is the congruence: the weak antecedent, the adopted rows used by the old
chain (`poolSystemTokenDistinct`, `systemMetas33`, row S), row F and the raw validity of the root give `Antecedent40`. -/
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
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
open AspisRefine.BorrowFix30 AspisRefine.BorrowFix40
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix30
open AspisRefine.BorrowFix31 AspisRefine.BorrowFix40
open AspisRefine.BorrowFix26Plug AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix16Plug
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine.BorrowFix31
open AspisRefine.BorrowFix49 AspisRefine.BorrowFix48 AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Split11

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

def Antecedent40w
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  Antecedent26w .rollover pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧
  pool ≠ system ∧ PageSystemOwned30 system a root ∧ HelperLink40 pool system a root ∧
  LastSystemCopyRow40 pool system a data root

def AntecedentB40w
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  Antecedent26w .rollover pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧
  pool ≠ system ∧ PageSystemOwned30 system a root ∧ ReadBack40 pool system a data root ∧
  SysMetas40 system a root ∧ token ≠ system

theorem helper_run31w
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h26 : Antecedent26w .rollover pool token system a data rent runtime runtimeOut cells lamports root entryIx
      depth top)
    (different : pool ≠ system) (pageOwned : PageSystemOwned30 system a root) :
    ∃ (rt0 rt1 : processor.SolanaPoolCpiRuntimeV1) (seeds : Slice (Slice U8)) (copy : account_write.AccountCopyV1),
      processor.create_or_allocate_pda_copy_v1 solana rt0 (a 9) (a 3) (a 10) 8256#usize pool seeds =
        .ok (.Ok copy,rt1) := by
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have handler' : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry30 a) data rent runtime =
      .ok (.Ok (),runtimeOut) := handler
  have ownerInfo : (a 3).owner = system := by
    have member := entry_index30 a 3 (by decide)
    have := entryOwner _ _ member
    rw [← this]
    exact pageOwned
  obtain ⟨inputs,is_native,mode,start,count,plan,plan1,idx,len,upd,runtime1,loaded,notNative,selected,planned,prepared,settled,written⟩ :=
    handler_decompose30 pool a data rent runtime runtimeOut handler'
  have countEq := plan_count30 pool a inputs start count is_native rent plan planned
  subst count
  obtain ⟨next,bump,hm,hs,hn⟩ := select_eleven30 fixed.1 pool system a systemId ownerInfo different inputs.lane
    inputs.append.root_sequence is_native mode start selected
  subst hm hs hn
  obtain ⟨hi,copy,s,hs,hl,created,required,payer⟩ := prepare_create_inv30 pool a next bump 4#usize rent runtime runtime1
    idx len upd prepared
  exact ⟨runtime,runtime1,_,copy,created⟩

theorem antecedentB40_of40w (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (row : AspisContracts.SdkInstructionBuilders.systemMetas33)
    {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize}
    (h : Antecedent40w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    AntecedentB40w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top := by
  obtain ⟨h26,different,pageOwned,link,copyRow⟩ := h
  have cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,clones,-⟩ := h26
    exact clones
  have tokenDifferent : token ≠ system := by
    obtain ⟨-,-,-,systemId,-,-,-,-,-,-,-,-,-,-,tokenId,-⟩ := h26
    exact (systemTokenRow system token systemId tokenId).symm
  exact ⟨h26,different,pageOwned,readback_of40 cloneRow link copyRow,
    sysmetas_of40 (systemBuilderBound_of_contract33 row) link cloneRow
      (helper_run31w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top h26
        different pageOwned),tokenDifferent⟩

theorem stages40w
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h : AntecedentB40w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 96#usize) (laneLen : Usize) (copy : account_write.AccountCopyV1)
      (s : Slice U8) (runtime1 : processor.SolanaPoolCpiRuntimeV1),
      pair_forest.load_deposit_inputs_v1 pool (Entry30 a) data = .ok (.Ok inputs) ∧
      pair_forest.select_deposit_page_mode_v1 pool (Entry30 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshRollover .CreateOrAllocateSystemOwned next bump,4#usize,11#usize)) ∧
      (∃ r, pair_forest.plan_deposit_transfer_v1 pool (Entry30 a) inputs 4#usize 11#usize false r = .ok (.Ok (.Spl plan))) ∧
      history.new_root_page_prefix_one_v1 (a 1).key next inputs.append.root_sequence inputs.append.root =
        .ok prefixBytes ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (96#usize).val ∧
        (96#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (96#usize).val ≤ (alloc.vec.Vec.len copy.copied_data).val) ∧
      solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key = .ok s ∧
      processor.create_or_allocate_pda_copy_v1 solana runtime (a 9) (a 3) (a 10) 8256#usize pool
        (PageSeeds30 s next bump) = .ok (.Ok copy,runtime1) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 3) 0#usize 96#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) := by
  obtain ⟨h26,different,pageOwned,readBack,metasBound,tokenDifferent⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have handler' : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry30 a) data rent runtime =
      .ok (.Ok (),runtimeOut) := handler
  have ownerInfo : (a 3).owner = system := by
    have member := entry_index30 a 3 (by decide)
    have := entryOwner _ _ member
    rw [← this]
    exact pageOwned
  obtain ⟨inputs,is_native,mode,start,count,plan,plan1,idx,len,upd,runtime1,loaded,notNative,selected,planned,prepared,settled,written⟩ :=
    handler_decompose30 pool a data rent runtime runtimeOut handler'
  have countEq := plan_count30 pool a inputs start count is_native rent plan planned
  subst count
  obtain ⟨next,bump,hm,hs,hn⟩ := select_eleven30 fixed.1 pool system a systemId ownerInfo different inputs.lane
    inputs.append.root_sequence is_native mode start selected
  subst hm hs hn
  obtain ⟨hi,copy,s,hs,hl,created,required,payer⟩ := prepare_create_inv30 pool a next bump 4#usize rent runtime runtime1
    idx len upd prepared
  subst hi hl
  obtain ⟨p,hp⟩ := plan_spl30 pool a inputs rent plan planned
  subst hp
  obtain ⟨prefixBytes,laneLen,prefixOk,laneRead,laneFit,pageFit,laneWrite,pageWrite⟩ :=
    write_rollover_inv30 a inputs next bump _ written
  exact ⟨inputs,next,bump,p,prefixBytes,laneLen,copy,s,runtime1,loaded,selected,⟨rent,planned⟩,prefixOk,laneRead,
    laneFit,pageFit,hs,created,laneWrite,pageWrite⟩

theorem shape40w
    (h : AntecedentB40w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 96#usize) (laneLen : Usize) (copy : account_write.AccountCopyV1)
      (b b' c w1 w2 : PhysicalAccountState) (sys : List Execution21) (tokenBody : Execution21)
      (signers : List solana_pubkey.Pubkey) (ix : solana_instruction.Instruction) (q : Execution21),
      SourceSites26 pool .rollover a data inputs .CreateOrAllocateSystemOwned bump plan (Array.to_slice prefixBytes) ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (96#usize).val ∧
        (96#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (96#usize).val ≤ (alloc.vec.Vec.len copy.copied_data).val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 3) 0#usize 96#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) ∧
      ix.program_id = pool ∧
      PrefixShape26 system (a 9) (a 3) (SystemInfos26 (layout26 .rollover) a) .CreateOrAllocateSystemOwned sys ∧
      Chain26 b b' sys ∧
      root = .call ix (Entry26 (layout26 .rollover) a) [] b w2 true
        (Body26 sys (.call plan.instruction (Settle26 (layout26 .rollover) a) signers b' c true tokenBody)
          (.seq (.atom c w1) (.atom w1 w2))) ∧
      (let child := Execution21.call plan.instruction (Settle26 (layout26 .rollover) a) signers b' c true tokenBody
       let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
         account_write.invoke_copy_two_v1 ix infos first second
       AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
         plan.instruction (Settle26 (layout26 .rollover) a) EmptySeeds10 0#usize 2#usize child ∧
       AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
         plan.instruction (Settle26 (layout26 .rollover) a) child) ∧
      WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
      WriteAt10 (a 3) 0#usize 96#usize (Array.to_slice prefixBytes) w1 w2 ∧
      sys.getLast? = some q ∧ q.post (a 3).key = copy ∧ b' = q.post ∧
      (∀ p ∈ sys, ∀ (ix : solana_instruction.Instruction) infos signers b'' c'' success body,
        p = Execution21.call ix infos signers b'' c'' success body →
        ∀ m ∈ ix.accounts.val, m.pubkey = (a 9).key ∨ m.pubkey = (a 3).key) := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,copy,s,runtime1,loaded,selected,planned,prefixOk,laneRead,
    laneFit,pageFit,hs,created,laneWrite,pageWrite⟩ := stages40w pool token system a data rent runtime runtimeOut cells
      lamports root entryIx depth top h
  have source : SourceSites26 pool .rollover a data inputs .CreateOrAllocateSystemOwned bump plan
      (Array.to_slice prefixBytes) := ⟨loaded,next,selected,planned,prefixBytes,prefixOk,rfl⟩
  obtain ⟨h26,different,pageOwned,readBack,metasBound,tokenDifferent⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,b',c,w1,w2,sys,tokenBody,signers,ix,ixProgram,shapeSys,chain,shape,rows,wl,wr⟩ :=
    sites inputs .CreateOrAllocateSystemOwned bump plan (Array.to_slice prefixBytes) source
  obtain ⟨program,-⟩ := plan_facts30 pool token a fixed distinct tokenId inputs plan planned
  have tokNot : ¬ IsSystemCall40 system
      (.call plan.instruction (Settle26 (layout26 .rollover) a) signers b' c true tokenBody) :=
    notSystem_call40 tokenDifferent _ _ _ _ _ _ _ program
  obtain ⟨q,qlast,qpost⟩ := readBack ix b w2 sys _ _ runtime runtime1 shape tokNot shapeSys inputs next bump s loaded
    selected hs copy created
  exact ⟨inputs,next,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,laneRead,
    laneFit,pageFit,laneWrite,pageWrite,ixProgram,shapeSys,chain,shape,rows,wl,wr,qlast,qpost,
    (chain_last30 sys b b' q chain qlast).symm,metasBound ix b w2 sys _ _ shape tokNot shapeSys⟩

theorem sys_package40w
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (rowS : SystemBodies26 system root)
    (h : AntecedentB40w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 96#usize) (laneLen : Usize) (copy : account_write.AccountCopyV1)
      (b b' c w1 w2 : PhysicalAccountState) (sys : List Execution21) (tokenBody : Execution21)
      (signers : List solana_pubkey.Pubkey) (ix : solana_instruction.Instruction) (q : Execution21),
      SourceSites26 pool .rollover a data inputs .CreateOrAllocateSystemOwned bump plan (Array.to_slice prefixBytes) ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (96#usize).val ∧
        (96#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (96#usize).val ≤ (alloc.vec.Vec.len copy.copied_data).val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 3) 0#usize 96#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) ∧
      ix.program_id = pool ∧ Chain26 b b' sys ∧
      root = .call ix (Entry26 (layout26 .rollover) a) [] b w2 true
        (Body26 sys (.call plan.instruction (Settle26 (layout26 .rollover) a) signers b' c true tokenBody)
          (.seq (.atom c w1) (.atom w1 w2))) ∧
      (let child := Execution21.call plan.instruction (Settle26 (layout26 .rollover) a) signers b' c true tokenBody
       let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
         account_write.invoke_copy_two_v1 ix infos first second
       AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
         plan.instruction (Settle26 (layout26 .rollover) a) EmptySeeds10 0#usize 2#usize child ∧
       AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
         plan.instruction (Settle26 (layout26 .rollover) a) child) ∧
      WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
      WriteAt10 (a 3) 0#usize 96#usize (Array.to_slice prefixBytes) w1 w2 ∧
      q.post (a 3).key = copy ∧ b' = q.post ∧
      (∀ p ∈ sys, ∃ (ix' : solana_instruction.Instruction) (signers' : List solana_pubkey.Pubkey)
        (b0 c0 : PhysicalAccountState) (body0 : Execution21),
        p = Execution21.call ix' (SystemInfos26 (layout26 .rollover) a) signers' b0 c0 true body0 ∧
        ix'.program_id = system ∧ body0.pre = b0 ∧ body0.post = c0 ∧ AtomsFrame26 ix' body0 ∧
        ∀ m ∈ ix'.accounts.val, m.pubkey = (a 9).key ∨ m.pubkey = (a 3).key) := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,laneRead,
    laneFit,pageFit,laneWrite,pageWrite,ixProgram,shapeSys,chain,shape,rows,wl,wr,qlast,qpost,b'eq,metasBound⟩ :=
    shape40w h
  have rowBody : SysBodies26 system (Body26 sys (.call plan.instruction (Settle26 (layout26 .rollover) a) signers b'
      c true tokenBody) (.seq (.atom c w1) (.atom w1 w2))) := by
    have := rowS
    rw [shape] at this
    exact this
  obtain ⟨rowSys,-⟩ := sysBodies_foldr30 system sys _ rowBody
  have info := sys_info30 system (a 9) (a 3) _ sys shapeSys rowSys
  refine ⟨inputs,next,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,laneRead,
    laneFit,pageFit,laneWrite,pageWrite,ixProgram,chain,shape,rows,wl,wr,qpost,b'eq,?_⟩
  intro p member
  obtain ⟨ix',signers',b0,c0,body0,hp,program,bpre,bpost,frame⟩ := info p member
  exact ⟨ix',signers',b0,c0,body0,hp,program,bpre,bpost,frame,metasBound p member ix' _ _ _ _ _ _ hp⟩

theorem full_of_weak40 {exec : Exec6} {writes : Writes6}
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (row33 : AspisContracts.SdkInstructionBuilders.systemMetas33)
    (rowS : SystemBodies26 system root)
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (trace : Raw6 writes exec root)
    (h : Antecedent40w pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Antecedent40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top := by
  have hB := antecedentB40_of40w systemTokenRow row33 h
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,
    laneRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,chain,shape,rows,wl,wr,qpost,b'eq,info⟩ :=
    sys_package40w systemTokenRow rowS hB
  obtain ⟨h26,different,pageOwned,link,copyRow⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,⟨shapeV,live⟩,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts30 pool token a fixed distinct tokenId inputs plan (plan_of_source40 source)
  obtain ⟨n,decoded⟩ := transfer_class16 token (a 5).key (a 4).key (a 7).key (a 6).key
    plan.amount plan.decimals plan.instruction [] wire
  have hpre : root.pre = b := by rw [shape]; rfl
  have vaultB : b' (a 7).key = b (a 7).key :=
    sys_untouched40 distinct sys b b' chain 7 (by omega) (by omega) (by omega) info
  have ran : exec plan.instruction b' = some c := by
    have t := trace
    rw [shape] at t
    unfold Raw6 at t
    simp only [Execution21.Valid] at t
    exact exec_of_body26_49 sys plan.instruction _ signers b' c tokenBody _ t.2.1
  have shapeV' : NonNativeShape48 token (b' (a 7).key) := by rw [vaultB, ← hpre]; exact shapeV
  have live' : Live11 (b' (a 7).key) := by rw [vaultB, ← hpre]; exact live
  have nn : NonNative3 token (b' (a 7).key) :=
    nonNative_of_touch49 rowF (plan.instruction, []) b' c _ program ran decoded
      (Or.inr (Or.inl ⟨(a 5).key, n, rfl⟩)) live' shapeV'
  refine ⟨⟨fixed,dataEq,programs,systemId,distinct,modeEntry,?_,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩, different, pageOwned, link, copyRow⟩
  show NonNative3 token (root.pre (a 7).key)
  rw [hpre, ← vaultB]; exact nn

#print axioms antecedentB40_of40w
#print axioms sys_package40w
#print axioms full_of_weak40
end AspisRefine.BorrowFix40R
end
