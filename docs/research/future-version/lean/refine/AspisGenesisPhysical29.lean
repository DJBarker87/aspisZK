import AspisGenesisClauses29

/-! Round 29. The six physical root clauses of `LocalPhysical10` for the
genesis deposit with the program-owned page, from the same antecedent.
`Frames4` additionally takes `CpiFrames26 root`, the adopted METAS-form
unpassed-account clause at the one Token call; the write bounds of the lane
write and of the 128-byte page-prefix write are derived from the emitted fit
checks and that frame, not assumed. -/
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

/-- Clause 6: RootSuccess. -/
theorem rootSuccess29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    root.RootSuccess := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape29 h
  rw [shape]
  rfl

/-- Clause 7: Endpoints4. -/
theorem endpoints29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Endpoints4 pool token [] root := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape29 h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have program := (plan_facts29 pool token a fixed distinct tokenId inputs plan source.2.2.1).1
  rw [shape]
  simp [Endpoints4,Execution21.pre,Execution21.post,ixProgram,program,different]

/-- Clause 9: Nested4. -/
theorem nested29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Nested4 pool token [] root := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape29 h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have program := (plan_facts29 pool token a fixed distinct tokenId inputs plan source.2.2.1).1
  rw [shape]
  simp [Nested4,ixProgram,program,different,Ne.symm different]

/-- Clause 11: Scope4. -/
theorem scope29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Scope4 pool token (a 6).key [] root := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape29 h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts29 pool token a fixed distinct tokenId inputs plan source.2.2.1
  obtain ⟨n,decoded⟩ := transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
    plan.amount plan.decimals plan.instruction [pool] wire
  rw [shape]
  simp [Scope4,ixProgram,program,different,decoded]

/-- Clause 10: TokenEffects4. -/
theorem tokenEffects29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    TokenEffects4 pool token (a 6).key [] root := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape29 h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts29 pool token a fixed distinct tokenId inputs plan source.2.2.1
  obtain ⟨n,decoded⟩ := transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
    plan.amount plan.decimals plan.instruction [] wire
  have hpre : root.pre = b := by rw [shape]; rfl
  have domain : NonNative3 token (b (a 6).key) := by
    rw [← hpre]; exact nonnative
  let child := Execution21.call plan.instruction (Settle26 (layout26 .genesis) a) signers b c true tokenBody
  have reachedChild : ReachedCall [child] 0 plan.instruction (Settle26 (layout26 .genesis) a) child :=
    ⟨rfl,signers,b,c,tokenBody,rfl⟩
  obtain ⟨op,observed,raw⟩ := rows.2 reachedChild program (a 6).key domain
  have opEq := Option.some.inj (observed.symm.trans decoded)
  subst op
  have width := transfer_width16 (a 4).key (a 6).key (a 6).key n (b (a 6).key) (c (a 6).key) raw
  have decodedParent : instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 4).key (a 6).key n) := decoded
  rw [shape]
  simpa [TokenEffects4,ixProgram,program,different] using
    And.intro domain (And.intro width (show ∃ op, instructionOp3 (plan.instruction,[pool]) = some op ∧
      RawEffect3 op (a 6).key (b (a 6).key) (c (a 6).key) from ⟨_,decodedParent,raw⟩))

#print axioms rootSuccess29
#print axioms endpoints29
#print axioms nested29
#print axioms scope29
#print axioms tokenEffects29
end AspisRefine.BorrowFix29
end
