import AspisRolloverStages30
import AspisGenesisSites29
import AspisDepositScope16

/-! Round 30. The antecedent of the rollover clauses (System-created next page),
the source stages derived from it, the transfer-plan facts on the eight-account
view of an arbitrary table, and the shape of the execution tree. The antecedent
is `Antecedent26 .rollover` unchanged, with three added conjuncts, all named
here: `pool ≠ system`; the next page is System-owned at the entry state
(`PageSystemOwned30`); and `ReadBack30`, the read-back of the page created by
the helper: the copy returned by `create_or_allocate_pda_copy_v1` is the
post-state, at the new page, of the last System call of the tree. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The next page is System-owned at the entry state. -/
def PageSystemOwned30 (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  (root.pre (a 3).key).copied_owner = system

/-- NOT an adopted row. Read-back of the created page: the copy returned by the
helper `create_or_allocate_pda_copy_v1` is the post-state, at the new page, of
the last System call of the entry body (the call whose `invoke_signed_copy_v1`
returns it). This is the occurrence form of the adopted copy row
(`copyOneStateAt`) lifted over the helper; the lift is a source obligation. -/
def ReadBack30 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (root : Execution21) : Prop :=
  ∀ (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21) (runtime0 runtime1 : processor.SolanaPoolCpiRuntimeV1),
    root = .call entryIx (Entry26 (layout26 .rollover) a) [] b w2 true (Body26 sys tok rest) →
    PrefixShape26 system (a 9) (a 3) (SystemInfos26 (layout26 .rollover) a) .CreateOrAllocateSystemOwned sys →
    ∀ (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8) (s : Slice U8),
      pair_forest.load_deposit_inputs_v1 pool (Entry26 (layout26 .rollover) a) data = .ok (.Ok inputs) →
      pair_forest.select_deposit_page_mode_v1 pool (Entry26 (layout26 .rollover) a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshRollover .CreateOrAllocateSystemOwned next bump,4#usize,11#usize)) →
      solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key = .ok s →
      ∀ (copy : account_write.AccountCopyV1),
      processor.create_or_allocate_pda_copy_v1 solana runtime0 (a 9) (a 3) (a 10) 8256#usize pool
        (PageSeeds30 s next bump) = .ok (.Ok copy,runtime1) →
      ∃ q, sys.getLast? = some q ∧ q.post (a 3).key = copy

/-- NOT an adopted row. Metas of the System calls of the entry body: every meta of
every direct System child addresses the payer or the new page (the metas of the
unseeded System builders `create_account`, `transfer`, `allocate`, `assign` are
exactly the addressed accounts; the adopted builder row bounds only the writable
ones). -/
def SysMetas30 (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  ∀ (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21),
    root = .call entryIx (Entry26 (layout26 .rollover) a) [] b w2 true (Body26 sys tok rest) →
    PrefixShape26 system (a 9) (a 3) (SystemInfos26 (layout26 .rollover) a) .CreateOrAllocateSystemOwned sys →
    ∀ p ∈ sys, ∀ (ix : solana_instruction.Instruction) infos signers b' c' success body,
      p = Execution21.call ix infos signers b' c' success body →
      ∀ m ∈ ix.accounts.val, m.pubkey = (a 9).key ∨ m.pubkey = (a 3).key

/-- `Antecedent26 .rollover` with the four added conjuncts. -/
def Antecedent30
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  Antecedent26 .rollover pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧
  pool ≠ system ∧ PageSystemOwned30 system a root ∧ ReadBack30 pool system a data root ∧ SysMetas30 system a root

theorem entry_index30 (a : Nat → solana_account_info.AccountInfo) (i : Nat) (h : i < 11) :
    Slice.index_usize (Entry26 (layout26 .rollover) a) (Usize.ofNatCore i (by scalar_tac)) = .ok (a i) := by
  rw [entry26_defeq30]
  interval_cases i <;> simp [Slice.index_usize,Entry30]

/-- The eight-account view of an arbitrary eleven-account table. -/
def Va30 (a : Nat → solana_account_info.AccountInfo) (i : Fin 8) : solana_account_info.AccountInfo :=
  a (Map8_30 i)

theorem va30_injective (a : Nat → solana_account_info.AccountInfo) (d : Distinct30 a) :
    Function.Injective (fun i : Fin 8 => (Va30 a i).key) := by
  have map : ∀ i : Fin 8, Map8_30 i < 11 := by intro i; have := i.isLt; simp only [Map8_30]; split <;> omega
  intro i j h
  apply Fin.ext
  have := d (Map8_30 i) (Map8_30 j) (map i) (map j) h
  simp only [Map8_30] at this
  split at this <;> split at this <;> omega

theorem token_window_generic30 (a : Nat → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry30 a) {start := 4#usize, «end» := 9#usize} = .ok (TokenSlice10 (Va30 a)) := by
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index,Entry30,TokenSlice10,List.slice,Slice.eq_iff,Va30,Map8_30]

theorem plan_identity30 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (fixed : Fixed10) (distinct : Distinct30 a)
    (inputs : pair_forest.DepositInputsV1) (plan : vault.LegacyDepositTransferPlanV1)
    (success : ∃ r, pair_forest.plan_deposit_transfer_v1 pool (Entry30 a) inputs 4#usize 11#usize false r = .ok (.Ok (.Spl plan))) :
    vault.plan_legacy_deposit_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
      (TokenSlice10 (Va30 a)) inputs.amount = .ok (.Ok plan) := by
  obtain ⟨r, success⟩ := success
  have scan := unique_eleven30 a distinct fixed.1 fixed.2.1
  have scan8 := AspisRefine.BorrowFix14.unique_eight14 (Va30 a) (va30_injective a distinct) fixed.1 fixed.2.1
  have count11 : pair_forest.require_exact_account_count (Entry30 a) 11#usize = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,Entry30,Slice.len]
  have count8 : pair_forest.require_exact_account_count (EntrySlice10 (Va30 a)) 8#usize = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,EntrySlice10,Slice.len]
  have masterAt8 : Slice.index_usize (EntrySlice10 (Va30 a)) pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX =
      .ok (a 0) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX,Va30,Map8_30]
  have reduce : pair_forest.plan_deposit_transfer_v1 pool (Entry30 a) inputs 4#usize 11#usize false r =
      pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 (Va30 a)) inputs 3#usize 8#usize false r := by
    unfold pair_forest.plan_deposit_transfer_v1
    simp only [Bool.false_eq_true,ite_false,count11,count8,scan,scan8,try_ok10,bind_ok,uncurry_apply_pair,lift,token_end10,token_end30,
      token_window_generic30,token_suffix10,entry30_master,masterAt8]
  rw [reduce] at success
  exact plan_identity16 pool (Va30 a) inputs plan ⟨r, success⟩

theorem plan_facts30 (pool token : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (fixed : Fixed10) (distinct : Distinct30 a)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inputs : pair_forest.DepositInputsV1) (plan : vault.LegacyDepositTransferPlanV1)
    (success : ∃ r, pair_forest.plan_deposit_transfer_v1 pool (Entry30 a) inputs 4#usize 11#usize false r = .ok (.Ok (.Spl plan))) :
    plan.instruction.program_id = token ∧
    plan.source = (a 5).key ∧ plan.mint = (a 4).key ∧ plan.vault = (a 7).key ∧
    plan.authority = (a 6).key ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
    TransferChecked10 token (a 5).key (a 4).key (a 7).key (a 6).key plan.amount plan.decimals = .ok plan.instruction ∧
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 7).key,bump) := by
  have inner := plan_identity30 pool a fixed distinct inputs plan success
  have view := va30_injective a distinct
  obtain ⟨program,src,mint,dst,auth,amount,wire⟩ :=
    identity_token16 pool token (Va30 a) inputs.master.identity inputs.amount plan view fixed tokenId inner
  exact ⟨program,src,mint,dst,auth,amount,wire,
    identity_vault16 pool (Va30 a) inputs.master.identity inputs.amount plan view fixed.1 inner⟩

/-- The last element of a chain has the target as post-state. -/
theorem chain_last30 : ∀ (xs : List Execution21) (s t : PhysicalAccountState) (q : Execution21),
    Chain26 s t xs → xs.getLast? = some q → q.post = t
  | [], s, t, q, _, h => by simp at h
  | [p], s, t, q, h, hq => by
    have : p = q := by simpa using hq
    subst this
    exact h.2
  | p :: p' :: ps, s, t, q, h, hq =>
    chain_last30 (p' :: ps) p.post t q h.2 (by simpa using hq)

/-- The source stages and write facts, all from the one handler success. -/
theorem stages30
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h : Antecedent30 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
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
  obtain ⟨h26,different,pageOwned,readBack,metasBound⟩ := h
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
  obtain ⟨inputs,is_native,mode,start,count,plan,plan1,idx,len,upd,runtime1,loaded,hnat,selected,planned,prepared,settled,written⟩ :=
    handler_decompose30 pool a data rent runtime runtimeOut handler'
  have countEq := plan_count30 pool a inputs start count is_native rent plan planned
  subst count
  obtain ⟨next,bump,hm,hs,hn⟩ := select_eleven30 fixed.1 pool system a systemId ownerInfo different inputs.lane
    inputs.append.root_sequence is_native mode start selected
  subst hm hs hn
  obtain ⟨p,rfl⟩ := plan_spl30 pool a inputs rent plan planned
  obtain ⟨hi,copy,s,hs,hl,created,required,payer⟩ := prepare_create_inv30 pool a next bump 4#usize rent runtime runtime1
    idx len upd prepared
  subst hi hl
  obtain ⟨prefixBytes,laneLen,prefixOk,laneRead,laneFit,pageFit,laneWrite,pageWrite⟩ :=
    write_rollover_inv30 a inputs next bump _ written
  exact ⟨inputs,next,bump,p,prefixBytes,laneLen,copy,s,runtime1,loaded,selected,⟨rent,planned⟩,prefixOk,laneRead,
    laneFit,pageFit,hs,created,laneWrite,pageWrite⟩

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

/-- The shape of the execution tree, from the SAME antecedent: the
source-supplied occurrence applied to the source stages derived from the handler
success. The body is the System calls, the Token call, the lane write and the
page-prefix write; the last System call's post-state at the new page is the
created copy. -/
theorem shape30
    (h : Antecedent30 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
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
    laneFit,pageFit,hs,created,laneWrite,pageWrite⟩ := stages30 pool token system a data rent runtime runtimeOut cells
      lamports root entryIx depth top h
  have source : SourceSites26 pool .rollover a data inputs .CreateOrAllocateSystemOwned bump plan
      (Array.to_slice prefixBytes) := ⟨loaded,next,selected,planned,prefixBytes,prefixOk,rfl⟩
  obtain ⟨h26,different,pageOwned,readBack,metasBound⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,b',c,w1,w2,sys,tokenBody,signers,ix,ixProgram,shapeSys,chain,shape,rows,wl,wr⟩ :=
    sites inputs .CreateOrAllocateSystemOwned bump plan (Array.to_slice prefixBytes) source
  obtain ⟨q,qlast,qpost⟩ := readBack ix b w2 sys _ _ runtime runtime1 shape shapeSys inputs next bump s loaded selected hs copy created
  exact ⟨inputs,next,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,laneRead,
    laneFit,pageFit,laneWrite,pageWrite,ixProgram,shapeSys,chain,shape,rows,wl,wr,qlast,qpost,
    (chain_last30 sys b b' q chain qlast).symm,metasBound ix b w2 sys _ _ shape shapeSys⟩

#print axioms shape30

#print axioms plan_facts30
#print axioms chain_last30
#print axioms stages30
end AspisRefine.BorrowFix30
end
