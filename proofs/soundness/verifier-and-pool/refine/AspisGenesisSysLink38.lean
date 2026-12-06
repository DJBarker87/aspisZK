import AspisGenesisSysFrames38
import AspisRolloverCopyRow33

/-! Round 38. For the genesis deposit with a System-created page: the identification
of the System calls of the entry body with the instructions the helper builds
(`HelperLink38`, identification 4(c) of the join statement, as `HelperLink31` for the
rollover page), the copy-out row at the last System call at the occurrence's own
arguments (`LastSystemCopyRow38`, as `LastSystemCopyRow33`), and the derivations of
`ReadBack38` and `SysMetas38` from them, from the adopted clone row and from the
builder projection `systemMetas33`. The helper is the same emitted function as on the
rollover path (`processor.create_or_allocate_pda_copy_v1`); only its arguments differ:
payer 8, page 2, System program 9, and the page number zero in the seeds. The generic
helper decomposition `helper_shape31`, the instruction-list predicate `HelperInstrs31`
and the bound `instr_bound32` are the round 31 and round 32 theorems. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix29
open AspisRefine.BorrowFix30 AspisRefine.BorrowFix31
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem sysSlice38_eq (a : Nat → solana_account_info.AccountInfo) :
    SysSlice31 (a 8) (a 2) (a 9) = SystemInfos26 (layout26 .genesis) a := by
  apply Slice.ext
  simp [-List.reduceReplicate,SysSlice31,SystemInfos26,layout26,Array.to_slice,Array.make]

/-- Identification 4(c), not a row: the System calls of the entry body, in order, carry
the instructions the helper builds from its arguments. -/
def HelperLink38 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  ∀ (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21),
    root = .call entryIx (Entry26 (layout26 .genesis) a) [] b w2 true (Body26 sys tok rest) →
    PrefixShape26 system (a 8) (a 2) (SystemInfos26 (layout26 .genesis) a) .CreateOrAllocateSystemOwned sys →
    ∀ (is : List solana_instruction.Instruction), HelperInstrs31 (a 8) (a 2) (a 9) 8256#usize pool is →
      sys.map CallIx31 = is.map some

/-- Instance of the ADOPTED copy-out row at the last System call of the entry body, at
the arguments of that call: the seeds and index the helper passes
(`SignerSeeds30 (PageSeeds30 s 0#u64 bump)`, `1`), with `s` and `bump` the values the
emitted entry code computes. -/
def LastSystemCopyRow38 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (root : Execution21) : Prop :=
  ∀ (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21),
    root = .call entryIx (Entry26 (layout26 .genesis) a) [] b w2 true (Body26 sys tok rest) →
    PrefixShape26 system (a 8) (a 2) (SystemInfos26 (layout26 .genesis) a) .CreateOrAllocateSystemOwned sys →
    ∀ q, sys.getLast? = some q →
    ∀ (inputs : pair_forest.DepositInputsV1) (bump : U8) (s : Slice U8),
      pair_forest.load_deposit_inputs_v1 pool (Entry26 (layout26 .genesis) a) data = .ok (.Ok inputs) →
      pair_forest.select_deposit_page_mode_v1 pool (Entry26 (layout26 .genesis) a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshGenesis .CreateOrAllocateSystemOwned bump,3#usize,10#usize)) →
      solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key = .ok s →
      ∀ (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo),
        AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt
          (fun _ => account_write.invoke_signed_copy_v1) [q] 0 ix infos
          (SignerSeeds30 (PageSeeds30 s 0#u64 bump)) 1#usize q

theorem readback_of38
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {pool system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {root : Execution21}
    (link : HelperLink38 pool system a root) (row : LastSystemCopyRow38 pool system a data root) :
    ReadBack38 pool system a data root := by
  intro entryIx b w2 sys tok rest runtime0 runtime1 hroot hshape inputs bump s loaded selected asRef
    copy created
  obtain ⟨is,rt,ix,hinstrs,hlast,hinv⟩ := helper_shape31 solana cloneRow runtime0 runtime1 (a 8) (a 2) (a 9)
    8256#usize pool (PageSeeds30 s 0#u64 bump) copy created
  have hmap := link entryIx b w2 sys tok rest hroot hshape is hinstrs
  obtain ⟨q,hq,hix⟩ := last_call31 sys is ix hmap hlast
  obtain ⟨-,hall⟩ := id hshape
  obtain ⟨ix',signers',b',c',body',hqeq,hinfo,-⟩ := hall q (List.mem_of_getLast? hq)
  have hix' : ix = ix' := by
    rw [hqeq] at hix
    simpa [CallIx31] using hix.symm
  subst hix'
  have hrun : account_write.invoke_signed_copy_v1 ix (SystemInfos26 (layout26 .genesis) a)
      (SignerSeeds30 (PageSeeds30 s 0#u64 bump)) 1#usize = .ok (.Ok copy) := by
    rw [← sysSlice38_eq]
    obtain ⟨r,hr,hres⟩ := bind_ok_inv _ _ _ (show (do
      let r ← account_write.invoke_signed_copy_v1 ix (SysSlice31 (a 8) (a 2) (a 9))
        (SignerSeeds30 (PageSeeds30 s 0#u64 bump)) 1#usize
      Result.ok (r,rt)) = _ from hinv)
    have := Prod.mk.inj (Result.ok_injective hres)
    rw [← this.1]
    exact hr
  have index : Slice.index_usize (SystemInfos26 (layout26 .genesis) a) 1#usize = .ok (a 2) := by
    first
    | rfl
    | (simp [Slice.index_usize,SystemInfos26,layout26,Slice.from]; rfl)
  have reached : AspisRefine.BorrowFix1.ReachedCall [q] 0 ix (SystemInfos26 (layout26 .genesis) a) q :=
    ⟨rfl,signers',b',c',body',hqeq⟩
  have := row entryIx b w2 sys tok rest hroot hshape q hq inputs bump s loaded selected asRef ix
    (SystemInfos26 (layout26 .genesis) a) reached copy (a 2) hrun index
  exact ⟨q,hq,this⟩

theorem sysmetas_of38 (row : SystemBuilderBound32)
    {pool system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {root : Execution21} (link : HelperLink38 pool system a root)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (run : ∃ (rt0 rt1 : processor.SolanaPoolCpiRuntimeV1) (seeds : Slice (Slice U8))
      (copy : account_write.AccountCopyV1),
      processor.create_or_allocate_pda_copy_v1 solana rt0 (a 8) (a 2) (a 9) 8256#usize pool seeds =
        .ok (.Ok copy,rt1)) :
    SysMetas38 system a root := by
  intro entryIx b w2 sys tok rest hroot hshape p mem ix infos signers b' c' success body hp m hm
  obtain ⟨rt0,rt1,seeds,copy,created⟩ := run
  obtain ⟨is,-,-,hinstrs,-,-⟩ := helper_shape31 solana cloneRow rt0 rt1 (a 8) (a 2) (a 9) 8256#usize pool seeds
    copy created
  have hmap := link entryIx b w2 sys tok rest hroot hshape is hinstrs
  have hmem : some ix ∈ sys.map CallIx31 := List.mem_map.mpr ⟨p,mem,by rw [hp]; rfl⟩
  rw [hmap] at hmem
  obtain ⟨ix2,mem2,eq2⟩ := List.mem_map.mp hmem
  have eq3 : ix2 = ix := Option.some.inj eq2
  subst eq3
  exact instr_bound32 row (a 8) (a 2) (a 9) 8256#usize pool is hinstrs ix2 mem2 m hm

/-- `Antecedent26 .genesis` with `pool ≠ system`, the System-owned page, `HelperLink38`
and the occurrence-argument copy row. No `ReadBack38`, no `SysMetas38`. -/
def Antecedent38
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  Antecedent26 .genesis pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧
  pool ≠ system ∧ PageSystemOwned38 system a root ∧ HelperLink38 pool system a root ∧
  LastSystemCopyRow38 pool system a data root

/-- A helper run exists, from the handler success. -/
theorem helper_run38
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h26 : Antecedent26 .genesis pool token system a data rent runtime runtimeOut cells lamports root entryIx
      depth top)
    (different : pool ≠ system) (pageOwned : PageSystemOwned38 system a root) :
    ∃ (rt0 rt1 : processor.SolanaPoolCpiRuntimeV1) (seeds : Slice (Slice U8)) (copy : account_write.AccountCopyV1),
      processor.create_or_allocate_pda_copy_v1 solana rt0 (a 8) (a 2) (a 9) 8256#usize pool seeds =
        .ok (.Ok copy,rt1) := by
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
  obtain ⟨inputs,is_native,mode,start,count,plan,idx,len,upd,runtime1,loaded,notNative,selected,planned,prepared,written⟩ :=
    handler_decompose29 pool a data rent runtime runtimeOut handler'
  have countEq := plan_count29 pool a inputs start count is_native rent plan planned
  subst count
  obtain ⟨bump,hm,hs,hn⟩ := select_ten38 fixed.1 pool system (Entry28 a) (a 1) (a 2) systemId ownerInfo different
    inputs.lane inputs.append.root_sequence is_native mode start selected
  subst hm hs hn
  obtain ⟨hi,copy,s,hs,hl,created,required,payer⟩ := prepare_create_inv38 pool a bump 3#usize rent runtime runtime1
    idx len upd prepared
  exact ⟨runtime,runtime1,_,copy,created⟩

/-- `AntecedentB38` from `Antecedent38` and the builder projection `systemMetas33`. -/
theorem antecedentB38_of38 (row : AspisContracts.SdkInstructionBuilders.systemMetas33)
    {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize}
    (h : Antecedent38 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    AntecedentB38 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top := by
  obtain ⟨h26,different,pageOwned,link,copyRow⟩ := h
  have cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,clones,-⟩ := h26
    exact clones
  exact ⟨h26,different,pageOwned,readback_of38 cloneRow link copyRow,
    sysmetas_of38 (systemBuilderBound_of_contract33 row) link cloneRow
      (helper_run38 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top h26
        different pageOwned)⟩

#print axioms readback_of38
#print axioms sysmetas_of38
#print axioms helper_run38
#print axioms antecedentB38_of38
end AspisRefine.BorrowFix38
end
