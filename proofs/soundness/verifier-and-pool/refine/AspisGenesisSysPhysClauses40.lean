import AspisGenesisSysPhysical40

/-! Round 40. Copy of AspisGenesisSysPhysClauses38 for `AntecedentB40` (the antecedent on the canonical decomposition); the statements and proofs are those of round 38 with the names `...38` replaced by `...40`, and the shape lemma `shape40` in place of `shape38`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40G
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix29
open AspisRefine.BorrowFix30
open AspisRefine.BorrowFix38 AspisRefine.BorrowFix40
attribute [local instance] Classical.propDecidable

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

theorem plan_of_source40 {inputs : pair_forest.DepositInputsV1} {prep : processor.FreshPdaPreparationV1}
    {bump : U8} {plan : vault.LegacyDepositTransferPlanV1} {pb : Slice U8}
    (source : SourceSites26 pool .genesis a data inputs prep bump plan pb) :
    ∃ r, pair_forest.plan_deposit_transfer_v1 pool (Entry28 a) inputs 3#usize 10#usize false r = .ok (.Ok (.Spl plan)) := by
  obtain ⟨-,-,planOk,-⟩ := source
  exact planOk

/-- Clause 6: RootSuccess. -/
theorem rootSuccess40
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (rowS : SystemBodies26 system root)
    (h : AntecedentB40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    root.RootSuccess := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,
    -,-,-,-,-,ixProgram,chain,shape,-⟩ := sys_package40 systemTokenRow rowS h
  rw [shape]
  rfl

/-- Clause 7: Endpoints4. -/
theorem endpoints40
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (rowS : SystemBodies26 system root)
    (h : AntecedentB40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Endpoints4 pool token [] root := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,
    -,-,-,-,-,ixProgram,chain,shape,rows,wl,wr,qpost,b'eq,info⟩ := sys_package40 systemTokenRow rowS h
  obtain ⟨h26,different,-⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have program := (plan_facts29 pool token a fixed distinct tokenId inputs plan (plan_of_source40 source)).1
  have systemToken := systemTokenRow system token systemId tokenId
  have sysEnd : ∀ p ∈ sys, Endpoints4 pool token [pool] p := by
    intro p mem
    obtain ⟨ix',signers',b0,c0,body0,hp,program0,bpre,bpost,frame,-⟩ := info p mem
    subst hp
    simp only [Endpoints4]
    intro _ _ _
    exact ⟨bpre,bpost,atoms_endpoints30 pool token ix' _ body0 frame⟩
  have restEnd : Endpoints4 pool token [pool]
      (.seq (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b' c true tokenBody)
        (.seq (.atom c w1) (.atom w1 w2))) := by
    refine ⟨rfl,?_,rfl,trivial,trivial⟩
    simp only [Endpoints4]
    intro _ hne
    exact absurd program hne
  obtain ⟨bodyEnd,bodyPre⟩ := endpoints_foldr30 pool token [pool] sys b b' _ chain rfl sysEnd restEnd
  rw [shape]
  simp only [Endpoints4]
  intro _ _ _
  refine ⟨?_,?_,?_⟩
  · exact bodyPre
  · rw [Body26,foldr_post30]; rfl
  · rw [ixProgram]; exact bodyEnd

/-- Clause 9: Nested4. -/
theorem nested40
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (rowS : SystemBodies26 system root)
    (h : AntecedentB40 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Nested4 pool token [] root := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,
    -,-,-,-,-,ixProgram,chain,shape,rows,wl,wr,qpost,b'eq,info⟩ := sys_package40 systemTokenRow rowS h
  obtain ⟨h26,different,-⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have program := (plan_facts29 pool token a fixed distinct tokenId inputs plan (plan_of_source40 source)).1
  have systemToken := systemTokenRow system token systemId tokenId
  have hseq : ∀ x y, Nested4 pool token [pool] (.seq x y) ↔ Nested4 pool token [pool] x ∧ Nested4 pool token [pool] y :=
    fun _ _ => Iff.rfl
  have bodyNested : Nested4 pool token [pool] (Body26 sys
      (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b' c true tokenBody)
      (.seq (.atom c w1) (.atom w1 w2))) := by
    unfold Body26
    rw [foldr_pred30 _ hseq]
    refine ⟨?_,?_,trivial,trivial⟩
    · intro p mem
      obtain ⟨ix',signers',b0,c0,body0,hp,program0,bpre,bpost,frame,-⟩ := info p mem
      subst hp
      refine ⟨?_,?_⟩
      · intro hpool; rw [program0] at hpool; exact absurd hpool.symm different
      · intro _ _; exact atoms_nested30 pool token ix' _ body0 frame
    · refine ⟨?_,?_⟩
      · intro hpool; rw [program] at hpool; exact absurd hpool.symm programs
      · intro _ hne; exact absurd program hne
  rw [shape]
  refine ⟨?_,?_⟩
  · intro _ hne; exact absurd rfl hne
  · intro _ _; rw [ixProgram]; exact bodyNested

#print axioms plan_of_source40
#print axioms rootSuccess40
#print axioms endpoints40
#print axioms nested40
end AspisRefine.BorrowFix40G
end
