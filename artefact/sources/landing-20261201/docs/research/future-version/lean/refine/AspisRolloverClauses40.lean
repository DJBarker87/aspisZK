import AspisRolloverShape40
import AspisRolloverSysTree30
/-! Round 40. Copy of AspisRolloverClauses30 for `AntecedentB40` (the rollover antecedent on the canonical decomposition); the statements and proofs are those of round 30 with the names `...30` replaced by `...40`, and the shape lemma `shape40` in place of `shape30`. -/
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
attribute [local instance] Classical.propDecidable

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

/-- Clause 1: depth. -/
theorem depth40
    (h : AntecedentB40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    depth = 1#usize := by
  obtain ⟨h26,-⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  exact accepted.trans topOne

/-- The shared source-determined values, joined to one `SourceSites26`. -/
theorem shared40
    (h : AntecedentB40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Slice U8),
      SourceSites26 pool .rollover a data inputs .CreateOrAllocateSystemOwned bump plan prefixBytes ∧
      plan.instruction.program_id = token ∧
      plan.source = (a 5).key ∧ plan.mint = (a 4).key ∧ plan.vault = (a 7).key ∧
      plan.authority = (a 6).key ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
      TransferChecked10 token (a 5).key (a 4).key (a 7).key (a 6).key plan.amount plan.decimals =
        .ok plan.instruction ∧
      ∃ bump', vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 7).key,bump') := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,-⟩ :=
    shape40 h
  obtain ⟨h26,-⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have sourceCopy := source
  obtain ⟨-,-,-,planOk,-⟩ := sourceCopy
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts30 pool token a fixed distinct tokenId inputs plan planOk
  exact ⟨inputs,bump,plan,Array.to_slice prefixBytes,source,program,src,mint,dst,auth,amount,wire,pda⟩

/-- Clause 2: the vault PDA derivation. -/
theorem vault40
    (h : AntecedentB40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 7).key,bump) := by
  obtain ⟨inputs,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire,pda⟩ := shared40 h
  exact pda

/-- Clause 3: TransferChecked and its fields. -/
theorem transferChecked40
    (h : AntecedentB40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Slice U8),
      SourceSites26 pool .rollover a data inputs .CreateOrAllocateSystemOwned bump plan prefixBytes ∧
      plan.instruction.program_id = token ∧
      plan.source = (a 5).key ∧ plan.mint = (a 4).key ∧ plan.vault = (a 7).key ∧
      plan.authority = (a 6).key ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
      TransferChecked10 token (a 5).key (a 4).key (a 7).key (a 6).key plan.amount plan.decimals =
        .ok plan.instruction := by
  obtain ⟨inputs,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire,pda⟩ := shared40 h
  exact ⟨inputs,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire⟩

/-- Clause 4: SourceSites26 (the preparation is the create-or-allocate one). -/
theorem source_sites40
    (h : AntecedentB40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Slice U8),
      SourceSites26 pool .rollover a data inputs .CreateOrAllocateSystemOwned bump plan prefixBytes := by
  obtain ⟨inputs,bump,plan,prefixBytes,source,-⟩ := shared40 h
  exact ⟨inputs,bump,plan,prefixBytes,source⟩

theorem receipts_foldr40 (token : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey) :
    ∀ (sys : List Execution21) (r : Execution21),
      (∀ p ∈ sys, scopedReceipts16 token anc p = []) →
      scopedReceipts16 token anc (sys.foldr Execution21.seq r) = scopedReceipts16 token anc r
  | [], r, _ => rfl
  | p :: ps, r, h => by
    simp only [List.foldr_cons,scopedReceipts16]
    rw [h p (List.mem_cons_self ..),receipts_foldr40 token anc ps r (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    rfl

/-- Clause 5: the one scoped receipt. -/
theorem receipts40
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (rowS : SystemBodies26 system root)
    (h : AntecedentB40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Slice U8),
      SourceSites26 pool .rollover a data inputs .CreateOrAllocateSystemOwned bump plan prefixBytes ∧
      scopedReceipts16 token [] root = [(plan.instruction,[pool])] := by
  obtain ⟨inputs,bump,plan,prefixBytes,source,program,-⟩ := shared40 h
  obtain ⟨inputs',next,bump',plan',prefixBytes',laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source',
    -,-,-,-,-,ixProgram,shapeSys,chain,shape,rows,wl,wr,-,-,-,-⟩ := shape40 h
  have same := source_sites_unique30 pool a data inputs inputs' _ _ bump bump' plan plan' _ _ source source'
  obtain ⟨hi,-,-,hp,-⟩ := same
  subst hi hp
  obtain ⟨h26,-⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have systemToken := systemTokenRow system token systemId tokenId
  refine ⟨inputs,bump,plan,prefixBytes,source,?_⟩
  rw [shape] at rowS ⊢
  have rowBody : SysBodies26 system (Body26 sys (.call plan.instruction (Settle26 (layout26 .rollover) a) signers b'
      c true tokenBody) (.seq (.atom c w1) (.atom w1 w2))) := rowS
  obtain ⟨rowSys,-⟩ := sysBodies_foldr30 system sys _ rowBody
  have info := sys_info30 system (a 9) (a 3) _ sys shapeSys rowSys
  have noReceipts : ∀ p ∈ sys, scopedReceipts16 token [pool] p = [] := by
    intro p member
    obtain ⟨ix',signers',b0,c0,body0,rfl,program0,-,-,frame0⟩ := info p member
    simp only [scopedReceipts16,ite_true]
    rw [if_neg (by rw [program0]; exact systemToken)]
    exact atoms_receipts30 token ix' _ body0 frame0
  have programPool : ix.program_id ≠ token := by rw [ixProgram]; exact different
  simp only [scopedReceipts16,ite_true,programPool,ite_false,Body26]
  rw [ixProgram]
  simp only [List.nil_append]
  rw [receipts_foldr40 token [pool] sys _ noReceipts]
  simp [scopedReceipts16,program]

#print axioms depth40
#print axioms shared40
#print axioms vault40
#print axioms transferChecked40
#print axioms source_sites40
#print axioms receipts40
end AspisRefine.BorrowFix40R
end
