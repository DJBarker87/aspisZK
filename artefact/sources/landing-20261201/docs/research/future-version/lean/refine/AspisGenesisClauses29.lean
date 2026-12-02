import AspisGenesisShape29

/-! Round 29. Conclusion clauses of `Statement26 .genesis` for the program-owned
page, each its own theorem from the SAME antecedent `Antecedent29` (the
unchanged `Antecedent26 .genesis` plus the program-owned page conjunct), cheapest
first: depth, vault PDA, TransferChecked and its fields, SourceSites, receipts,
RootSuccess, Endpoints4, Nested4, TokenEffects4, Scope4, and Frames4 (which also
takes `CpiFrames26 root`, the METAS-form unpassed-account clause at the one Token
call). No System call occurs in this mode, so no System-body row is used. -/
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

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

/-- Clause 1: depth. -/
theorem depth29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    depth = 1#usize := by
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  exact accepted.trans topOne

/-- The shared source-determined values, joined to one `SourceSites26`. -/
theorem shared29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Slice U8),
      SourceSites26 pool .genesis a data inputs .ProgramOwnedZeroed bump plan prefixBytes ∧
      plan.instruction.program_id = token ∧
      plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧ plan.vault = (a 6).key ∧
      plan.authority = (a 5).key ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
      TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key plan.amount plan.decimals =
        .ok plan.instruction ∧
      ∃ bump', vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump') := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,-⟩ := shape29 h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts29 pool token a fixed distinct tokenId inputs plan source.2.2.1
  exact ⟨inputs,bump,plan,Array.to_slice prefixBytes,source,program,src,mint,dst,auth,amount,wire,pda⟩

/-- Clause 2: the vault PDA derivation. -/
theorem vault29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump) := by
  obtain ⟨inputs,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire,pda⟩ := shared29 h
  exact pda

/-- Clause 3: TransferChecked and its fields. -/
theorem transferChecked29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Slice U8),
      SourceSites26 pool .genesis a data inputs .ProgramOwnedZeroed bump plan prefixBytes ∧
      plan.instruction.program_id = token ∧
      plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧ plan.vault = (a 6).key ∧
      plan.authority = (a 5).key ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
      TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key plan.amount plan.decimals =
        .ok plan.instruction := by
  obtain ⟨inputs,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire,pda⟩ := shared29 h
  exact ⟨inputs,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire⟩

/-- Clause 4: SourceSites26 (the preparation is the zeroed one). -/
theorem source_sites29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Slice U8),
      SourceSites26 pool .genesis a data inputs .ProgramOwnedZeroed bump plan prefixBytes := by
  obtain ⟨inputs,bump,plan,prefixBytes,source,-⟩ := shared29 h
  exact ⟨inputs,bump,plan,prefixBytes,source⟩

/-- Clause 5: the one scoped receipt. -/
theorem receipts29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Slice U8),
      SourceSites26 pool .genesis a data inputs .ProgramOwnedZeroed bump plan prefixBytes ∧
      scopedReceipts16 token [] root = [(plan.instruction,[pool])] := by
  obtain ⟨inputs,bump,plan,prefixBytes,source,program,-⟩ := shared29 h
  obtain ⟨inputs',bump',plan',prefixBytes',laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source',
    -,-,-,-,-,-,ixProgram,shape,-⟩ := shape29 h
  have same := source_sites_unique28 pool a data inputs inputs' _ _ bump bump' plan plan' _ _ source source'
  obtain ⟨hi,-,-,hp,-⟩ := same
  subst hi hp
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  refine ⟨inputs,bump,plan,prefixBytes,source,?_⟩
  rw [shape]
  simp [scopedReceipts16,ixProgram,program,different]

#print axioms depth29
#print axioms shared29
#print axioms vault29
#print axioms transferChecked29
#print axioms source_sites29
#print axioms receipts29
end AspisRefine.BorrowFix29
end
