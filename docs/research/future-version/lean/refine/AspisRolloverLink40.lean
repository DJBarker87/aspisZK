import AspisRolloverStatement33
import AspisRolloverStatement40

/-! Round 40. The rollover helper link, copy-out row, read-back and metas on the canonical
decomposition, and `deposit_layer1_40_rollover`, `deposit_layer2_plug40_rollover`.
`HelperLink40` and `LastSystemCopyRow40` are `HelperLink31` and `LastSystemCopyRow33` with the added
premise that the Token node `tok` is not a call to the System program (so `sys` is the maximal
System prefix; `AspisCanonDecomp40`). `Antecedent40` is `Antecedent26 .rollover` with `pool ≠ system`,
the System-owned next page, and those two. The theorems are `deposit_layer1_33` and
`deposit_layer2_plug33` with the antecedent replaced; the conclusions are unchanged. -/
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
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix30
open AspisRefine.BorrowFix31 AspisRefine.BorrowFix40
open AspisRefine.BorrowFix26Plug AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix16Plug
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Identification 4(c), not a row, on the canonical decomposition: the System calls of the
entry body, in order, carry the instructions the helper builds from its arguments. -/
def HelperLink40 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  ∀ (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21),
    root = .call entryIx (Entry26 (layout26 .rollover) a) [] b w2 true (Body26 sys tok rest) →
    ¬ IsSystemCall40 system tok →
    PrefixShape26 system (a 9) (a 3) (SystemInfos26 (layout26 .rollover) a) .CreateOrAllocateSystemOwned sys →
    ∀ (is : List solana_instruction.Instruction), HelperInstrs31 (a 9) (a 3) (a 10) 8256#usize pool is →
      sys.map CallIx31 = is.map some

/-- Instance of the ADOPTED copy-out row at the last System call of the entry body, at
the arguments of that call: the seeds and index the helper passes
(`SignerSeeds30 (PageSeeds30 s next bump)`, `1`), with `s`, `next`, `bump` the values the
emitted entry code computes. The instruction and the infos are those of the occurrence
(`ReachedCall`). -/
def LastSystemCopyRow40 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (root : Execution21) : Prop :=
  ∀ (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21),
    root = .call entryIx (Entry26 (layout26 .rollover) a) [] b w2 true (Body26 sys tok rest) →
    ¬ IsSystemCall40 system tok →
    PrefixShape26 system (a 9) (a 3) (SystemInfos26 (layout26 .rollover) a) .CreateOrAllocateSystemOwned sys →
    ∀ q, sys.getLast? = some q →
    ∀ (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8) (s : Slice U8),
      pair_forest.load_deposit_inputs_v1 pool (Entry26 (layout26 .rollover) a) data = .ok (.Ok inputs) →
      pair_forest.select_deposit_page_mode_v1 pool (Entry26 (layout26 .rollover) a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshRollover .CreateOrAllocateSystemOwned next bump,4#usize,11#usize)) →
      solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key = .ok s →
      ∀ (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo),
        AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt
          (fun _ => account_write.invoke_signed_copy_v1) [q] 0 ix infos
          (SignerSeeds30 (PageSeeds30 s next bump)) 1#usize q

theorem readback_of40
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {pool system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {root : Execution21}
    (link : HelperLink40 pool system a root) (row : LastSystemCopyRow40 pool system a data root) :
    ReadBack40 pool system a data root := by
  intro entryIx b w2 sys tok rest runtime0 runtime1 hroot hnot hshape inputs next bump s loaded selected asRef
    copy created
  obtain ⟨is,rt,ix,hinstrs,hlast,hinv⟩ := helper_shape31 solana cloneRow runtime0 runtime1 (a 9) (a 3) (a 10)
    8256#usize pool (PageSeeds30 s next bump) copy created
  have hmap := link entryIx b w2 sys tok rest hroot hnot hshape is hinstrs
  obtain ⟨q,hq,hix⟩ := last_call31 sys is ix hmap hlast
  obtain ⟨-,hall⟩ := id hshape
  obtain ⟨ix',signers',b',c',body',hqeq,hinfo,-⟩ := hall q (List.mem_of_getLast? hq)
  have hix' : ix = ix' := by
    rw [hqeq] at hix
    simpa [CallIx31] using hix.symm
  subst hix'
  have hrun : account_write.invoke_signed_copy_v1 ix (SystemInfos26 (layout26 .rollover) a)
      (SignerSeeds30 (PageSeeds30 s next bump)) 1#usize = .ok (.Ok copy) := by
    rw [← sysSlice31_eq]
    obtain ⟨r,hr,hres⟩ := bind_ok_inv _ _ _ (show (do
      let r ← account_write.invoke_signed_copy_v1 ix (SysSlice31 (a 9) (a 3) (a 10))
        (SignerSeeds30 (PageSeeds30 s next bump)) 1#usize
      Result.ok (r,rt)) = _ from hinv)
    have := Prod.mk.inj (Result.ok_injective hres)
    rw [← this.1]
    exact hr
  have index : Slice.index_usize (SystemInfos26 (layout26 .rollover) a) 1#usize = .ok (a 3) := by
    first
    | rfl
    | (simp [Slice.index_usize,SystemInfos26,layout26,Slice.from]; rfl)
  have reached : AspisRefine.BorrowFix1.ReachedCall [q] 0 ix (SystemInfos26 (layout26 .rollover) a) q :=
    ⟨rfl,signers',b',c',body',hqeq⟩
  have := row entryIx b w2 sys tok rest hroot hnot hshape q hq inputs next bump s loaded selected asRef ix
    (SystemInfos26 (layout26 .rollover) a) reached copy (a 3) hrun index
  exact ⟨q,hq,this⟩

theorem sysmetas_of40 (row : SystemBuilderBound32)
    {pool system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {root : Execution21} (link : HelperLink40 pool system a root)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (run : ∃ (rt0 rt1 : processor.SolanaPoolCpiRuntimeV1) (seeds : Slice (Slice U8))
      (copy : account_write.AccountCopyV1),
      processor.create_or_allocate_pda_copy_v1 solana rt0 (a 9) (a 3) (a 10) 8256#usize pool seeds =
        .ok (.Ok copy,rt1)) :
    SysMetas40 system a root := by
  intro entryIx b w2 sys tok rest hroot hnot hshape p mem ix infos signers b' c' success body hp m hm
  obtain ⟨rt0,rt1,seeds,copy,created⟩ := run
  obtain ⟨is,-,-,hinstrs,-,-⟩ := helper_shape31 solana cloneRow rt0 rt1 (a 9) (a 3) (a 10) 8256#usize pool seeds
    copy created
  have hmap := link entryIx b w2 sys tok rest hroot hnot hshape is hinstrs
  have hmem : some ix ∈ sys.map CallIx31 := List.mem_map.mpr ⟨p,mem,by rw [hp]; rfl⟩
  rw [hmap] at hmem
  obtain ⟨ix2,mem2,eq2⟩ := List.mem_map.mp hmem
  have eq3 : ix2 = ix := Option.some.inj eq2
  subst eq3
  exact instr_bound32 row (a 9) (a 3) (a 10) 8256#usize pool is hinstrs ix2 mem2 m hm

/-- `Antecedent26 .rollover` with `pool ≠ system`, the System-owned next page, `HelperLink40` and
the occurrence-argument copy row `LastSystemCopyRow40`, both on the canonical decomposition. -/
def Antecedent40
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  Antecedent26 .rollover pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧
  pool ≠ system ∧ PageSystemOwned30 system a root ∧ HelperLink40 pool system a root ∧
  LastSystemCopyRow40 pool system a data root

/-- `AntecedentB40` from `Antecedent40`, the builder projection `systemMetas33` and the adopted
`poolSystemTokenDistinct`. -/
theorem antecedentB40_of40 (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (row : AspisContracts.SdkInstructionBuilders.systemMetas33)
    {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize}
    (h : Antecedent40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    AntecedentB40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top := by
  obtain ⟨h26,different,pageOwned,link,copyRow⟩ := h
  have cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,clones,-⟩ := h26
    exact clones
  have tokenDifferent : token ≠ system := by
    obtain ⟨-,-,-,systemId,-,-,-,-,-,-,-,-,-,-,tokenId,-⟩ := h26
    exact (systemTokenRow system token systemId tokenId).symm
  exact ⟨h26,different,pageOwned,readback_of40 cloneRow link copyRow,
    sysmetas_of40 (systemBuilderBound_of_contract33 row) link cloneRow
      (helper_run31 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top h26
        different pageOwned),tokenDifferent⟩

def Statement40Rollover : Prop :=
  ∀ (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize),
  AspisContracts.SdkConstant.poolSystemTokenDistinct →
  AspisContracts.SdkInstructionBuilders.systemMetas33 →
  Antecedent40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top →
  CpiFrames26 root →
  SystemBodies26 system root →
  let L := layout26 .rollover
  LocalPhysical10 pool token (a (L.token + 3)).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.DepositInputsV1) (prep : processor.FreshPdaPreparationV1) (bump : U8)
      (plan : vault.LegacyDepositTransferPlanV1) (prefixBytes : Slice U8),
    SourceSites26 pool .rollover a data inputs prep bump plan prefixBytes ∧
    plan.instruction.program_id = token ∧
    plan.source = (a (L.token + 1)).key ∧ plan.mint = (a L.token).key ∧
    plan.vault = (a (L.token + 3)).key ∧ plan.authority = (a (L.token + 2)).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
    TransferChecked10 token (a (L.token + 1)).key (a L.token).key (a (L.token + 3)).key
      (a (L.token + 2)).key plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump', vault.pool_v1_vault_token_account_address pool (a 0).key =
      .ok ((a (L.token + 3)).key,bump')

theorem deposit_layer1_40_rollover : Statement40Rollover := by
  intro pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top systemTokenRow row h
    frame rowS
  exact deposit_layer1_40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top
    systemTokenRow (antecedentB40_of40 systemTokenRow row h) frame rowS

/-- Layer 2 for one rollover deposit with the System-created next page, from the
proved Layer 1 theorem `deposit_layer1_40_rollover`. -/
theorem deposit_layer2_plug40_rollover :
    ∀ (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize),
    AspisContracts.SdkConstant.poolSystemTokenDistinct →
    AspisContracts.SdkInstructionBuilders.systemMetas33 →
    Antecedent40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top →
    CpiFrames26 root → SystemBodies26 system root →
    ∀ (t : ObservedTransaction13) (rss : List (List Receipt1)), system ≠ token →
    AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1 → t.1.committed = true →
    t.1.instructions = t.2.map Prod.fst → t.2.map Prod.fst = [root] →
    Thread21 t.1.instructions t.1.entry t.1.tentative →
    rss = t.2.map (fun r => scopedReceipts16 token [] r.1) → PoolCalls11 pool root = 1 →
    PhysicalTransaction pool token (a 7).key t rss ∧
    SolvencyConclusion4 pool token (a 7).key [rss] t.1.before t.1.after := by
  intro pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top systemTokenRow row h
    frame rowS t rss systemDifferent preprocess committed rootEnumeration soleRoot threading receiptAssembly onlyPool
  have result := deposit_layer1_40_rollover pool token system a data rent runtime runtimeOut cells lamports root
    entryIx depth top systemTokenRow row h frame rowS
  obtain ⟨h26,-⟩ := h
  obtain ⟨-,-,-,-,-,-,nonnative,-,-,-,-,-,-,-,-,-,-,-,-,-,allSuccess,-⟩ := h26
  exact layer2_of_local26 pool token _ system root nonnative allSuccess result.1 t rss systemDifferent
    preprocess committed rootEnumeration soleRoot threading receiptAssembly

#print axioms readback_of40
#print axioms sysmetas_of40
#print axioms antecedentB40_of40
#print axioms deposit_layer1_40_rollover
#print axioms deposit_layer2_plug40_rollover
end AspisRefine.BorrowFix40R
end
