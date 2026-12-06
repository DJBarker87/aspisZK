import AspisDepositWriteBounds16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem frames16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n)
    (admission : WritePhysicalAdmission16 pool a data root) :
    Frames4 pool token (a 6).key [] root := by
  obtain ⟨inputs,header,plan,append,source⟩ := source_sites16 h
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have inner := plan_identity16 pool a inputs plan source.2.2.1
  have program := (identity_token16 pool token a inputs.master.identity inputs.amount plan unique fixed tokenId inner).1
  obtain ⟨b,c,w1,w2,w3,body,signers,ix,entryProgram,shape,rows,wl,wr,wf⟩ := sites inputs header plan append source
  obtain ⟨bl,br,bf⟩ := admission inputs header plan append source b c w1 w2 w3 body signers ix shape
  have writes := existing_writes16 pool a data rent runtime runtimeOut inputs header plan
    source.1 source.2.1 source.2.2.1 handler
  obtain ⟨ol,orr,ofill⟩ := write_successes16 a inputs header append source.2.2.2 writes
  have laneDifferent : (a 6).key ≠ (a 1).key := by
    intro e; have bad := congrArg Fin.val (unique e); norm_num at bad
  have pageDifferent : (a 6).key ≠ (a 2).key := by
    intro e; have bad := congrArg Fin.val (unique e); norm_num at bad
  have fl := (wl bl.1 bl.2.1 bl.2.2 ol).2.2.2 (a 6).key laneDifferent
  have fr := (wr br.1 br.2.1 br.2.2 orr).2.2.2 (a 6).key pageDifferent
  have ff := (wf bf.1 bf.2.1 bf.2.2 ofill).2.2.2 (a 6).key pageDifferent
  rw [shape]
  simp [Frames4,Body10,entryProgram,program,different,fl,fr,ff]

#print axioms frames16
end AspisRefine.BorrowFix16
end
