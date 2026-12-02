import AspisFeeL1Simp30
import AspisFeeL1Admission30
import AspisWithdrawPhysical24


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {pool token : solana_pubkey.Pubkey} {a : Fin 19 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem depth19 (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n) :
    depth = 1#usize := by
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  exact accepted.trans topOne

theorem root_success19 (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n) :
    root.RootSuccess := by
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨_,signers,b,c,ok,body,shape⟩ := reached
  rw [shape] at allSuccess ⊢
  exact allSuccess.1

theorem endpoints19
    (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    Endpoints4 pool token [] root := by
  obtain ⟨inputs,header,marker,plan,fplan,verified,dispatch,append,pub,masterBytes,raw,fee,payout,source,publicEq,values,feeEq,feeValues,plannedF,adj,keyBytes,authorityCreate,fauthorityCreate,vaultCreate⟩ := source_values19 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases feeValues with ⟨_,fprogram,fvaultEq,fmint,fdestination,fauthority,famount,fpositive,fbuilt,foperation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,v,c,d,w1,w2,w3,w4,tokenBody,feeBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,feeRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan fplan verified dispatch append source
  have invoked := invoke_at_source19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append source
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,returnedDecoded⟩ :=
    verifier_return24 (V19 a) dispatch verified.authenticated fixed clones invoked
  rw [shape]
  simp [Endpoints4,Body19,Execution21.pre,Execution21.post,entryProgram,program,fprogram,VerifierInstruction18,selected,different,verifierPool,verifierToken]

theorem nested19
    (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    Nested4 pool token [] root := by
  obtain ⟨inputs,header,marker,plan,fplan,verified,dispatch,append,pub,masterBytes,raw,fee,payout,source,publicEq,values,feeEq,feeValues,plannedF,adj,keyBytes,authorityCreate,fauthorityCreate,vaultCreate⟩ := source_values19 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases feeValues with ⟨_,fprogram,fvaultEq,fmint,fdestination,fauthority,famount,fpositive,fbuilt,foperation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,v,c,d,w1,w2,w3,w4,tokenBody,feeBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,feeRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan fplan verified dispatch append source
  have invoked := invoke_at_source19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append source
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,returnedDecoded⟩ :=
    verifier_return24 (V19 a) dispatch verified.authenticated fixed clones invoked
  rw [shape]
  simp [Nested4,Body19,entryProgram,program,fprogram,VerifierInstruction18,selected,different,Ne.symm different,verifierPool,verifierToken]

theorem scope19
    (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    Scope4 pool token (a 12).key [] root := by
  obtain ⟨inputs,header,marker,plan,fplan,verified,dispatch,append,pub,masterBytes,raw,fee,payout,source,publicEq,values,feeEq,feeValues,plannedF,adj,keyBytes,authorityCreate,fauthorityCreate,vaultCreate⟩ := source_values19 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases feeValues with ⟨_,fprogram,fvaultEq,fmint,fdestination,fauthority,famount,fpositive,fbuilt,foperation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,v,c,d,w1,w2,w3,w4,tokenBody,feeBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,feeRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan fplan verified dispatch append source
  have invoked := invoke_at_source19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append source
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,returnedDecoded⟩ :=
    verifier_return24 (V19 a) dispatch verified.authenticated fixed clones invoked
  have decoded := transfer_operation24 _ _ _ _ _ _ _ _ [pool] built
  have fdecoded := transfer_operation24 _ _ _ _ _ _ _ _ [pool] fbuilt
  rw [shape]
  simp [Scope4,Body19,entryProgram,program,fprogram,VerifierInstruction18,selected,different,verifierPool,verifierToken,decoded,fdecoded]

theorem frames19
    (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    Frames4 pool token (a 12).key [] root := by
  have admission := write_physical_admission19 h thenRow
  obtain ⟨inputs,header,marker,plan,fplan,verified,dispatch,append,pub,masterBytes,raw,fee,payout,source,publicEq,values,feeEq,feeValues,plannedF,adj,keyBytes,authorityCreate,fauthorityCreate,vaultCreate⟩ := source_values19 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases feeValues with ⟨_,fprogram,fvaultEq,fmint,fdestination,fauthority,famount,fpositive,fbuilt,foperation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,v,c,d,w1,w2,w3,w4,tokenBody,feeBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,feeRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan fplan verified dispatch append source
  have invoked := invoke_at_source19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append source
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,returnedDecoded⟩ :=
    verifier_return24 (V19 a) dispatch verified.authenticated fixed clones invoked
  obtain ⟨bl,br,bf,bm⟩ := admission inputs header marker plan fplan verified dispatch append source b v c d w1 w2 w3 w4 tokenBody feeBody ix shape
  have writes := writes_at_source19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append source handler
  obtain ⟨_,_,_,_,_,_,_,_,_,_,writeCalls⟩ := source_write_bounds19 a inputs header verified marker append source.2.2.2.2.2.2.2 writes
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
  have verifierFrame := verifier_frame24 (V19 a) dispatch b v readOnly
  rw [shape]
  simp [Frames4,Body19,entryProgram,program,fprogram,VerifierInstruction18,selected,different,verifierPool,verifierToken,verifierFrame,fl,fr,ff,fm]

theorem token_effects19
    (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    TokenEffects4 pool token (a 12).key [] root := by
  obtain ⟨inputs,header,marker,plan,fplan,verified,dispatch,append,pub,masterBytes,raw,fee,payout,source,publicEq,values,feeEq,feeValues,plannedF,adj,keyBytes,authorityCreate,fauthorityCreate,vaultCreate⟩ := source_values19 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases feeValues with ⟨_,fprogram,fvaultEq,fmint,fdestination,fauthority,famount,fpositive,fbuilt,foperation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,v,c,d,w1,w2,w3,w4,tokenBody,feeBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,feeRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan fplan verified dispatch append source
  have invoked := invoke_at_source19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append source
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,returnedDecoded⟩ :=
    verifier_return24 (V19 a) dispatch verified.authenticated fixed clones invoked
  have verifierFrame := verifier_frame24 (V19 a) dispatch b v readOnly
  have domain : NonNative3 token (v (a 12).key) := by
    rw [verifierFrame]
    simpa only [shape,Execution21.pre] using nonnative
  let child := Execution21.call plan.instruction (Settlement18 (V19 a)) [(a 14).key] v c true tokenBody
  have reachedChild : ReachedCall [child] 0 plan.instruction (Settlement18 (V19 a)) child :=
    ⟨rfl,[(a 14).key],v,c,tokenBody,rfl⟩
  obtain ⟨op,observed,raw1⟩ := tokenRows.2.2.1 reachedChild program (a 12).key domain
  have opEq := Option.some.inj (observed.symm.trans operation)
  subst op
  have width := transfer_width16 (a 12).key (a 13).key (a 12).key plan.amount.val (v (a 12).key) (c (a 12).key) raw1
  have decodedParent := transfer_operation24 _ _ _ _ _ _ _ _ [pool] built
  have domain2 : NonNative3 token (c (a 12).key) :=
    tokenRows.2.2.2 reachedChild program _ _ _ (operation) (a 12).key domain
  let child2 := Execution21.call fplan.instruction (FeeSettlement19 a) [(a 14).key] c d true feeBody
  have reachedChild2 : ReachedCall [child2] 0 fplan.instruction (FeeSettlement19 a) child2 :=
    ⟨rfl,[(a 14).key],c,d,feeBody,rfl⟩
  obtain ⟨op2,observed2,raw2⟩ := feeRows.2.2 reachedChild2 fprogram (a 12).key domain2
  have opEq2 := Option.some.inj (observed2.symm.trans foperation)
  subst op2
  have width2 := transfer_width16 (a 12).key (a 16).key (a 12).key fplan.amount.val (c (a 12).key) (d (a 12).key) raw2
  have decodedParent2 := transfer_operation24 _ _ _ _ _ _ _ _ [pool] fbuilt
  rw [shape]
  simpa [TokenEffects4,Body19,entryProgram,program,fprogram,VerifierInstruction18,selected,different,verifierPool,verifierToken] using
    And.intro domain (And.intro width (And.intro (show ∃ op, instructionOp3 (plan.instruction,[pool]) = some op ∧
      RawEffect3 op (a 12).key (v (a 12).key) (c (a 12).key) from ⟨_,decodedParent,raw1⟩)
      (And.intro domain2 (And.intro width2 (show ∃ op, instructionOp3 (fplan.instruction,[pool]) = some op ∧
      RawEffect3 op (a 12).key (c (a 12).key) (d (a 12).key) from ⟨_,decodedParent2,raw2⟩)))))

theorem physical19
    (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    LocalPhysical10 pool token (a 12).key root :=
  ⟨root_success19 h,endpoints19 h thenRow,frames19 h thenRow,nested19 h thenRow,
    token_effects19 h thenRow,scope19 h thenRow⟩

#print axioms depth19
#print axioms root_success19
#print axioms endpoints19
#print axioms nested19
#print axioms scope19
#print axioms frames19
#print axioms token_effects19
#print axioms physical19

end AspisRefine.FeeL1
end
