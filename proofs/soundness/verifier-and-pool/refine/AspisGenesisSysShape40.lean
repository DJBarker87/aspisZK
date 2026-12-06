import AspisGenesisSysShape38
import AspisCanonDecomp40

/-! Round 40. The genesis antecedent with a System-created page, restated on the canonical
decomposition (`AspisCanonDecomp40`): `ReadBack40` and `SysMetas40` are `ReadBack38` and
`SysMetas38` with the added premise that the Token node `tok` is not a call to the System
program. `AntecedentB40` adds the adopted distinctness `token ≠ system` as a derived conjunct
(it follows from the adopted row `poolSystemTokenDistinct`, supplied in
`antecedentB40_of40`). `stages40` and `shape40` are `stages38` and `shape38` for it; in
`shape40` the read-back and the metas bound are applied at the occurrence's own decomposition,
whose Token node is a call to `token`, hence not a System call. -/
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
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix29
open AspisRefine.BorrowFix30 AspisRefine.BorrowFix38 AspisRefine.BorrowFix40
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Read-back of the created page on the canonical decomposition: `ReadBack38` with the
premise that `tok` is not a System call. -/
def ReadBack40 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (root : Execution21) : Prop :=
  ∀ (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21) (runtime0 runtime1 : processor.SolanaPoolCpiRuntimeV1),
    root = .call entryIx (Entry26 (layout26 .genesis) a) [] b w2 true (Body26 sys tok rest) →
    ¬ IsSystemCall40 system tok →
    PrefixShape26 system (a 8) (a 2) (SystemInfos26 (layout26 .genesis) a) .CreateOrAllocateSystemOwned sys →
    ∀ (inputs : pair_forest.DepositInputsV1) (bump : U8) (s : Slice U8),
      pair_forest.load_deposit_inputs_v1 pool (Entry26 (layout26 .genesis) a) data = .ok (.Ok inputs) →
      pair_forest.select_deposit_page_mode_v1 pool (Entry26 (layout26 .genesis) a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshGenesis .CreateOrAllocateSystemOwned bump,3#usize,10#usize)) →
      solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key = .ok s →
      ∀ (copy : account_write.AccountCopyV1),
      processor.create_or_allocate_pda_copy_v1 solana runtime0 (a 8) (a 2) (a 9) 8256#usize pool
        (PageSeeds30 s 0#u64 bump) = .ok (.Ok copy,runtime1) →
      ∃ q, sys.getLast? = some q ∧ q.post (a 2).key = copy

/-- Metas of the System calls of the canonical decomposition. -/
def SysMetas40 (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  ∀ (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21),
    root = .call entryIx (Entry26 (layout26 .genesis) a) [] b w2 true (Body26 sys tok rest) →
    ¬ IsSystemCall40 system tok →
    PrefixShape26 system (a 8) (a 2) (SystemInfos26 (layout26 .genesis) a) .CreateOrAllocateSystemOwned sys →
    ∀ p ∈ sys, ∀ (ix : solana_instruction.Instruction) infos signers b' c' success body,
      p = Execution21.call ix infos signers b' c' success body →
      ∀ m ∈ ix.accounts.val, m.pubkey = (a 8).key ∨ m.pubkey = (a 2).key

/-- `Antecedent26 .genesis` with the added conjuncts; the last is the adopted `token ≠ system`
(derived, not a premise of `Antecedent40`). -/
def AntecedentB40
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  Antecedent26 .genesis pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧
  pool ≠ system ∧ PageSystemOwned38 system a root ∧ ReadBack40 pool system a data root ∧
  SysMetas40 system a root ∧ token ≠ system

/-- The source stages and write facts, all from the one handler success. -/
theorem stages40
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h : AntecedentB40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 128#usize) (laneLen : Usize) (copy : account_write.AccountCopyV1)
      (s : Slice U8) (runtime1 : processor.SolanaPoolCpiRuntimeV1),
      pair_forest.load_deposit_inputs_v1 pool (Entry28 a) data = .ok (.Ok inputs) ∧
      pair_forest.select_deposit_page_mode_v1 pool (Entry28 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshGenesis .CreateOrAllocateSystemOwned bump,3#usize,10#usize)) ∧
      (∃ r, pair_forest.plan_deposit_transfer_v1 pool (Entry28 a) inputs 3#usize 10#usize false r = .ok (.Ok (.Spl plan))) ∧
      history.new_root_page_prefix_two_v1 (a 1).key 0#u64 0#u64 inputs.lane.tree.root
        inputs.append.root = .ok prefixBytes ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (128#usize).val ∧
        (128#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (128#usize).val ≤ (alloc.vec.Vec.len copy.copied_data).val) ∧
      solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key = .ok s ∧
      processor.create_or_allocate_pda_copy_v1 solana runtime (a 8) (a 2) (a 9) 8256#usize pool
        (PageSeeds30 s 0#u64 bump) = .ok (.Ok copy,runtime1) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 2) 0#usize 128#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) := by
  obtain ⟨h26,different,pageOwned,readBack,metasBound,tokenDifferent⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have handler' : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry28 a) data rent runtime =
      .ok (.Ok (),runtimeOut) := handler
  have ownerInfo : (a 2).owner = system := by
    have member := entry_index29 a 2 (by decide)
    have := entryOwner _ _ member
    rw [← this]
    exact pageOwned
  obtain ⟨inputs,is_native,mode,start,count,plan,idx,len,upd,runtime1,loaded,hnat,selected,planned,prepared,written⟩ :=
    handler_decompose29 pool a data rent runtime runtimeOut handler'
  have countEq := plan_count29 pool a inputs start count is_native rent plan planned
  subst count
  obtain ⟨bump,hm,hs,hn⟩ := select_ten38 fixed.1 pool system (Entry28 a) (a 1) (a 2) systemId ownerInfo different
    inputs.lane inputs.append.root_sequence is_native mode start selected
  subst hm hs hn
  obtain ⟨p,rfl⟩ := plan_spl29 pool a inputs rent plan planned
  obtain ⟨hi,copy,s,hs,hl,created,required,payer⟩ := prepare_create_inv38 pool a bump 3#usize rent runtime runtime1
    idx len upd prepared
  subst hi hl
  obtain ⟨prefixBytes,laneLen,prefixOk,laneRead,laneFit,pageFit,laneWrite,pageWrite⟩ :=
    write_genesis_create_inv38 a inputs bump _ written
  exact ⟨inputs,bump,p,prefixBytes,laneLen,copy,s,runtime1,loaded,selected,⟨rent,planned⟩,prefixOk,laneRead,
    laneFit,pageFit,hs,created,laneWrite,pageWrite⟩

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

/-- The shape of the execution tree, from the SAME antecedent: the source-supplied
occurrence applied to the source stages derived from the handler success. The body is
the System calls, the Token call, the lane write and the page-prefix write; the last
System call's post-state at the new page is the created copy. -/
theorem shape40
    (h : AntecedentB40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 128#usize) (laneLen : Usize) (copy : account_write.AccountCopyV1)
      (b b' c w1 w2 : PhysicalAccountState) (sys : List Execution21) (tokenBody : Execution21)
      (signers : List solana_pubkey.Pubkey) (ix : solana_instruction.Instruction) (q : Execution21),
      SourceSites26 pool .genesis a data inputs .CreateOrAllocateSystemOwned bump plan (Array.to_slice prefixBytes) ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (128#usize).val ∧
        (128#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (128#usize).val ≤ (alloc.vec.Vec.len copy.copied_data).val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 2) 0#usize 128#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) ∧
      ix.program_id = pool ∧
      PrefixShape26 system (a 8) (a 2) (SystemInfos26 (layout26 .genesis) a) .CreateOrAllocateSystemOwned sys ∧
      Chain26 b b' sys ∧
      root = .call ix (Entry26 (layout26 .genesis) a) [] b w2 true
        (Body26 sys (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b' c true tokenBody)
          (.seq (.atom c w1) (.atom w1 w2))) ∧
      (let child := Execution21.call plan.instruction (Settle26 (layout26 .genesis) a) signers b' c true tokenBody
       let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
         account_write.invoke_copy_two_v1 ix infos first second
       AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
         plan.instruction (Settle26 (layout26 .genesis) a) EmptySeeds10 0#usize 2#usize child ∧
       AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
         plan.instruction (Settle26 (layout26 .genesis) a) child) ∧
      WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
      WriteAt10 (a 2) 0#usize 128#usize (Array.to_slice prefixBytes) w1 w2 ∧
      sys.getLast? = some q ∧ q.post (a 2).key = copy ∧ b' = q.post ∧
      (∀ p ∈ sys, ∀ (ix : solana_instruction.Instruction) infos signers b'' c'' success body,
        p = Execution21.call ix infos signers b'' c'' success body →
        ∀ m ∈ ix.accounts.val, m.pubkey = (a 8).key ∨ m.pubkey = (a 2).key) := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,copy,s,runtime1,loaded,selected,planned,prefixOk,laneRead,
    laneFit,pageFit,hs,created,laneWrite,pageWrite⟩ := stages40 pool token system a data rent runtime runtimeOut
      cells lamports root entryIx depth top h
  have source : SourceSites26 pool .genesis a data inputs .CreateOrAllocateSystemOwned bump plan
      (Array.to_slice prefixBytes) := ⟨loaded,selected,planned,prefixBytes,prefixOk,rfl⟩
  obtain ⟨h26,different,pageOwned,readBack,metasBound,tokenDifferent⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,b',c,w1,w2,sys,tokenBody,signers,ix,ixProgram,shapeSys,chain,shape,rows,wl,wr⟩ :=
    sites inputs .CreateOrAllocateSystemOwned bump plan (Array.to_slice prefixBytes) source
  obtain ⟨program,-⟩ := plan_facts29 pool token a fixed distinct tokenId inputs plan planned
  have tokNot : ¬ IsSystemCall40 system
      (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b' c true tokenBody) :=
    notSystem_call40 tokenDifferent _ _ _ _ _ _ _ program
  obtain ⟨q,qlast,qpost⟩ := readBack ix b w2 sys _ _ runtime runtime1 shape tokNot shapeSys inputs bump s loaded
    selected hs copy created
  exact ⟨inputs,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,laneRead,
    laneFit,pageFit,laneWrite,pageWrite,ixProgram,shapeSys,chain,shape,rows,wl,wr,qlast,qpost,
    (chain_last30 sys b b' q chain qlast).symm,metasBound ix b w2 sys _ _ shape tokNot shapeSys⟩

#print axioms stages40
#print axioms shape40
end AspisRefine.BorrowFix40G
end
