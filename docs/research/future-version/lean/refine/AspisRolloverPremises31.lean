import AspisRolloverLink31
import AspisRolloverStatement30

/-! Round 31. `SysMetas30` from `HelperLink31` and `SystemBuilderAccounts31`;
`SystemMetas30` on the builder instruction from `SystemBuilderAccounts31`;
`Antecedent31` (the round 30 antecedent without `ReadBack30` and `SysMetas30`,
with `HelperLink31` and `LastSystemCopyRow31`) and the derivation of
`Antecedent30` from it. -/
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
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The metas of the witness builder instruction (item 3 of the round 30 witness). -/
theorem systemMetas_of_builder31 (row : SystemBuilderAccounts31) (payer target : solana_pubkey.Pubkey)
    (amount space : U64) (owner : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (builder : solana_system_interface.instruction.create_account payer target amount space owner = .ok ix) :
    SystemMetas30 ix payer target := row.1 _ _ _ _ _ _ builder

theorem instr_metas31 (row : SystemBuilderAccounts31) (payer account sysacct : solana_account_info.AccountInfo)
    (exact : Usize) (owner : solana_pubkey.Pubkey) (is : List solana_instruction.Instruction)
    (h : HelperInstrs31 payer account sysacct exact owner is) :
    ∀ ix ∈ is, ∀ m ∈ ix.accounts.val, m.pubkey = payer.key ∨ m.pubkey = account.key := by
  obtain ⟨rentVal,req,accl,-,-,cases⟩ := h
  intro ix mem m hm
  rcases cases with ⟨-,i,hb,rfl⟩ | ⟨-,-,i1,i2,i3,hb1,hb2,hb3,rfl⟩ | ⟨-,-,i2,i3,hb2,hb3,rfl⟩
  · have := List.mem_singleton.mp mem
    subst this
    exact (row.1 _ _ _ _ _ _ hb).2.2 m hm
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact (row.2.1 _ _ _ _ hb1).2.2 m hm
    · exact Or.inr (by simpa using (row.2.2.1 _ _ _ hb2).2.2 m hm)
    · exact Or.inr (by simpa using (row.2.2.2 _ _ _ hb3).2.2 m hm)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact Or.inr (by simpa using (row.2.2.1 _ _ _ hb2).2.2 m hm)
    · exact Or.inr (by simpa using (row.2.2.2 _ _ _ hb3).2.2 m hm)

theorem sysmetas_of31 (row : SystemBuilderAccounts31)
    {pool system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {root : Execution21} (link : HelperLink31 pool system a root)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (run : ∃ (rt0 rt1 : processor.SolanaPoolCpiRuntimeV1) (seeds : Slice (Slice U8))
      (copy : account_write.AccountCopyV1),
      processor.create_or_allocate_pda_copy_v1 solana rt0 (a 9) (a 3) (a 10) 8256#usize pool seeds =
        .ok (.Ok copy,rt1)) :
    SysMetas30 system a root := by
  intro entryIx b w2 sys tok rest hroot hshape p mem ix infos signers b' c' success body hp m hm
  obtain ⟨rt0,rt1,seeds,copy,created⟩ := run
  obtain ⟨is,-,-,hinstrs,-,-⟩ := helper_shape31 solana cloneRow rt0 rt1 (a 9) (a 3) (a 10) 8256#usize pool seeds
    copy created
  have hmap := link entryIx b w2 sys tok rest hroot hshape is hinstrs
  have hmem : some ix ∈ sys.map CallIx31 := List.mem_map.mpr ⟨p,mem,by rw [hp]; rfl⟩
  rw [hmap] at hmem
  obtain ⟨ix2,mem2,eq2⟩ := List.mem_map.mp hmem
  have eq3 : ix2 = ix := Option.some.inj eq2
  subst eq3
  exact instr_metas31 row (a 9) (a 3) (a 10) 8256#usize pool is hinstrs ix2 mem2 m hm

/-- `Antecedent26 .rollover` with `pool ≠ system`, the System-owned next page,
`HelperLink31` and the copy-row instance. No `ReadBack30`, no `SysMetas30`. -/
def Antecedent31
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  Antecedent26 .rollover pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧
  pool ≠ system ∧ PageSystemOwned30 system a root ∧ HelperLink31 pool system a root ∧
  LastSystemCopyRow31 a root

/-- A helper run exists, from the handler success. -/
theorem helper_run31
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h26 : Antecedent26 .rollover pool token system a data rent runtime runtimeOut cells lamports root entryIx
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

/-- The two derived premises of round 30 are consequences of `Antecedent31`,
`SystemBuilderAccounts31`. -/
theorem antecedent30_of31 (row : SystemBuilderAccounts31)
    {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize}
    (h : Antecedent31 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Antecedent30 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top := by
  obtain ⟨h26,different,pageOwned,link,copyRow⟩ := h
  have cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,clones,-⟩ := h26
    exact clones
  exact ⟨h26,different,pageOwned,readback_of31 cloneRow link copyRow,
    sysmetas_of31 row link cloneRow (helper_run31 pool token system a data rent runtime runtimeOut cells lamports
      root entryIx depth top h26 different pageOwned)⟩

#print axioms antecedent30_of31
end AspisRefine.BorrowFix31
end
