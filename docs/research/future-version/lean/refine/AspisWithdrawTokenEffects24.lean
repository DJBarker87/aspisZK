import AspisWithdrawAdmission24
import AspisDepositTokenEffects16
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem token_effects24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    TokenEffects4 pool token (a 12).key [] root := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨b,v,c,w1,w2,w3,w4,tokenBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan verified dispatch append source
  have invoked := invoke_at_source24 (source := source)
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,returnedDecoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  have verifierFrame := verifier_frame24 a dispatch b v readOnly
  have domain : NonNative3 token (v (a 12).key) := by
    rw [verifierFrame]
    simpa only [shape,Execution21.pre] using nonnative
  let child := Execution21.call plan.instruction (Settlement18 a) [(a 14).key] v c true tokenBody
  have reachedChild : ReachedCall [child] 0 plan.instruction (Settlement18 a) child :=
    ⟨rfl,[(a 14).key],v,c,tokenBody,rfl⟩
  obtain ⟨op,observed,raw⟩ := tokenRows.2.2 reachedChild program (a 12).key domain
  have opEq := Option.some.inj (observed.symm.trans operation)
  subst op
  have width := transfer_width16 (a 12).key (a 13).key (a 12).key plan.amount.val (v (a 12).key) (c (a 12).key) raw
  have decodedParent := transfer_operation24 _ _ _ _ _ _ _ _ [pool] built
  rw [shape]
  simpa [TokenEffects4,Body18,entryProgram,program,VerifierInstruction18,selected,different,verifierPool,verifierToken] using
    And.intro domain (And.intro width (show ∃ op, instructionOp3 (plan.instruction,[pool]) = some op ∧
      RawEffect3 op (a 12).key (v (a 12).key) (c (a 12).key) from ⟨_,decodedParent,raw⟩))

#print axioms token_effects24
end AspisRefine.BorrowFix24
end
