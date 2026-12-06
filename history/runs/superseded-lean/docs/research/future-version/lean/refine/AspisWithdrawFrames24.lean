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

theorem frames24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    Frames4 pool token (a 12).key [] root := by
  have admission := write_physical_admission24 h thenRow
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
  obtain ⟨bl,br,bf,bm⟩ := admission inputs header marker plan verified dispatch append source b v c w1 w2 w3 w4 tokenBody ix shape
  have writes := writes_at_source24 (source := source) (handler := handler)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,writeCalls⟩ := source_write_bounds24 (appended := source.2.2.2.2.2.2) (success := writes)
  have laneDifferent : (a 12).key ≠ (a 2).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have pageDifferent : (a 12).key ≠ (a 3).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have markerDifferent : (a 12).key ≠ (a 4).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have fl := (wl bl.1 bl.2.1 bl.2.2 writeCalls.1).2.2.2 (a 12).key laneDifferent
  have fr := (wr br.1 br.2.1 br.2.2 writeCalls.2.1).2.2.2 (a 12).key pageDifferent
  have ff := (wf bf.1 bf.2.1 bf.2.2 writeCalls.2.2.1).2.2.2 (a 12).key pageDifferent
  have fm := (wm bm.1 bm.2.1 bm.2.2 writeCalls.2.2.2).2.2.2 (a 12).key markerDifferent
  have verifierFrame := verifier_frame24 a dispatch b v readOnly
  rw [shape]
  simp [Frames4,Body18,entryProgram,program,VerifierInstruction18,selected,different,verifierPool,verifierToken,verifierFrame,fl,fr,ff,fm]

#print axioms frames24
end AspisRefine.BorrowFix24
end
