import AspisGenesisSysPhysClauses38
import AspisGenesisFrames29

/-! Round 38. Clauses 8, 10 and 11 of the conclusion of `Statement26 .genesis`
for the System-created page: Frames4 (the METAS-form clause at the Token
call, candidate row S and the System metas at the System calls, and the page
write guards: the lane length from the entry state, the page length from the
read-back copy), TokenEffects4 and Scope4. -/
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
open AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

theorem ne38 (a : Nat → solana_account_info.AccountInfo) (d : Distinct28 a) (i j : Nat)
    (hi : i < 10) (hj : j < 10) (h : i ≠ j) : (a i).key ≠ (a j).key :=
  fun e => h (d i j hi hj e)

/-- A key different from the payer and from the new page is untouched by the
System calls of the prefix. -/
theorem sys_untouched38 (d : Distinct28 a) (sys : List Execution21) (b b' : PhysicalAccountState)
    (chain : Chain26 b b' sys) (j : Nat) (hj : j < 10) (h9 : j ≠ 8) (h3 : j ≠ 2)
    (info : ∀ p ∈ sys, ∃ (ix' : solana_instruction.Instruction) (signers' : List solana_pubkey.Pubkey)
        (b0 c0 : PhysicalAccountState) (body0 : Execution21),
        p = Execution21.call ix' (SystemInfos26 (layout26 .genesis) a) signers' b0 c0 true body0 ∧
        ix'.program_id = system ∧ body0.pre = b0 ∧ body0.post = c0 ∧ AtomsFrame26 ix' body0 ∧
        ∀ m ∈ ix'.accounts.val, m.pubkey = (a 8).key ∨ m.pubkey = (a 2).key) :
    b' (a j).key = b (a j).key := by
  refine chain_frame30 system (a j).key sys b b' chain ?_
  intro p mem
  obtain ⟨ix',signers',b0,c0,body0,hp,program0,bpre,bpost,frame,metas⟩ := info p mem
  refine ⟨ix',signers',_,b0,c0,body0,hp,bpre,bpost,frame,?_⟩
  intro m hm e
  rcases metas m hm with h | h
  · exact h9 (d j 8 hj (by omega) (by rw [← e,h]))
  · exact h3 (d j 2 hj (by omega) (by rw [← e,h]))

theorem unpassed38 (d : Distinct28 a) (token : solana_pubkey.Pubkey) (plan : vault.LegacyDepositTransferPlanV1)
    (wire : TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key plan.amount plan.decimals =
      .ok plan.instruction) :
    ∀ k, (k = (a 1).key ∨ k = (a 2).key) → ∀ m ∈ plan.instruction.accounts.val, m.pubkey ≠ k := by
  have metas := AspisRefine.BorrowFix29.transfer_metas29 token (a 4).key (a 3).key (a 6).key (a 5).key plan.amount
    plan.decimals plan.instruction wire
  intro k hk m hm
  rw [metas] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl <;> intro e
  all_goals first
    | exact absurd (d 4 1 (by decide) (by decide) e) (by decide)
    | exact absurd (d 3 1 (by decide) (by decide) e) (by decide)
    | exact absurd (d 6 1 (by decide) (by decide) e) (by decide)
    | exact absurd (d 5 1 (by decide) (by decide) e) (by decide)
    | exact absurd (d 4 2 (by decide) (by decide) e) (by decide)
    | exact absurd (d 3 2 (by decide) (by decide) e) (by decide)
    | exact absurd (d 6 2 (by decide) (by decide) e) (by decide)
    | exact absurd (d 5 2 (by decide) (by decide) e) (by decide)

/-- Clause 10: TokenEffects4. -/
theorem tokenEffects38
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (rowS : SystemBodies26 system root)
    (h : AntecedentB38 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    TokenEffects4 pool token (a 6).key [] root := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,
    laneRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,chain,shape,rows,wl,wr,qpost,b'eq,info⟩ :=
    sys_package38 systemTokenRow rowS h
  obtain ⟨h26,different,-⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts29 pool token a fixed distinct tokenId inputs plan (plan_of_source38 source)
  obtain ⟨n,decoded⟩ := transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
    plan.amount plan.decimals plan.instruction [] wire
  have hpre : root.pre = b := by rw [shape]; rfl
  have vaultB : b' (a 6).key = b (a 6).key :=
    sys_untouched38 distinct sys b b' chain 6 (by omega) (by omega) (by omega) info
  have domain : NonNative3 token (b' (a 6).key) := by
    rw [vaultB, ← hpre]; exact nonnative
  let child := Execution21.call plan.instruction (Settle26 (layout26 .genesis) a) signers b' c true tokenBody
  have reachedChild : ReachedCall [child] 0 plan.instruction (Settle26 (layout26 .genesis) a) child :=
    ⟨rfl,signers,b',c,tokenBody,rfl⟩
  obtain ⟨op,observed,raw⟩ := rows.2 reachedChild program (a 6).key domain
  have opEq := Option.some.inj (observed.symm.trans decoded)
  subst op
  have width := transfer_width16 (a 4).key (a 6).key (a 6).key n (b' (a 6).key) (c (a 6).key) raw
  have decodedParent : instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 4).key (a 6).key n) := decoded
  have systemToken := systemTokenRow system token systemId tokenId
  have hseq : ∀ x y, TokenEffects4 pool token (a 6).key [pool] (.seq x y) ↔
      TokenEffects4 pool token (a 6).key [pool] x ∧ TokenEffects4 pool token (a 6).key [pool] y := fun _ _ => Iff.rfl
  have bodyEffects : TokenEffects4 pool token (a 6).key [pool] (Body26 sys
      (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b' c true tokenBody)
      (.seq (.atom c w1) (.atom w1 w2))) := by
    unfold Body26
    rw [foldr_pred30 _ hseq]
    refine ⟨?_,?_,trivial,trivial⟩
    · intro p mem
      obtain ⟨ix',signers',b0,c0,body0,hp,program0,bpre,bpost,frame,-⟩ := info p mem
      subst hp
      refine ⟨?_,?_⟩
      · intro hp0; rw [program0] at hp0; exact absurd hp0 systemToken
      · intro _ _ _; exact atoms_effects30 pool token _ ix' _ body0 frame
    · refine ⟨?_,?_⟩
      · intro _ _
        exact ⟨domain,by simpa using width,_,decodedParent,raw⟩
      · intro _ hne; exact absurd program hne
  rw [shape]
  refine ⟨?_,?_⟩
  · intro hp0; rw [ixProgram] at hp0; exact absurd hp0 programs
  · intro _ _ _; rw [ixProgram]; exact bodyEffects

/-- Clause 11: Scope4. -/
theorem scope38
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (rowS : SystemBodies26 system root)
    (h : AntecedentB38 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Scope4 pool token (a 6).key [] root := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,
    laneRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,chain,shape,rows,wl,wr,qpost,b'eq,info⟩ :=
    sys_package38 systemTokenRow rowS h
  obtain ⟨h26,different,-⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts29 pool token a fixed distinct tokenId inputs plan (plan_of_source38 source)
  obtain ⟨n,decoded⟩ := transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
    plan.amount plan.decimals plan.instruction [pool] wire
  have systemToken := systemTokenRow system token systemId tokenId
  have hseq : ∀ x y, Scope4 pool token (a 6).key [pool] (.seq x y) ↔
      Scope4 pool token (a 6).key [pool] x ∧ Scope4 pool token (a 6).key [pool] y := fun _ _ => Iff.rfl
  have bodyScope : Scope4 pool token (a 6).key [pool] (Body26 sys
      (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b' c true tokenBody)
      (.seq (.atom c w1) (.atom w1 w2))) := by
    unfold Body26
    rw [foldr_pred30 _ hseq]
    refine ⟨?_,?_,trivial,trivial⟩
    · intro p mem
      obtain ⟨ix',signers',b0,c0,body0,hp,program0,bpre,bpost,frame,-⟩ := info p mem
      subst hp
      refine ⟨?_,?_⟩
      · intro hp0; rw [program0] at hp0; exact absurd hp0 systemToken
      · intro _ _ _; exact atoms_scope30 pool token _ ix' _ body0 frame
    · refine ⟨?_,?_⟩
      · intro _ _ op hop
        have opEq := Option.some.inj (hop.symm.trans decoded)
        subst op
        exact ⟨fun _ => Or.inl ⟨_,_,_,rfl⟩,fun hnot => absurd (List.mem_singleton_self pool) hnot⟩
      · intro _ hne; exact absurd program hne
  rw [shape]
  refine ⟨?_,?_⟩
  · intro hp0; rw [ixProgram] at hp0; exact absurd hp0 programs
  · intro _ _ _; rw [ixProgram]; exact bodyScope

/-- Clause 8: Frames4, from the METAS-form frame at the Token call, candidate
row S at the System calls (with the System metas) and the page write guards. -/
theorem frames38
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (rowS : SystemBodies26 system root)
    (h : AntecedentB38 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top)
    (frame : CpiFrames26 root) :
    Frames4 pool token (a 6).key [] root := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,
    laneRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,chain,shape,rows,wl,wr,qpost,b'eq,info⟩ :=
    sys_package38 systemTokenRow rowS h
  obtain ⟨h26,different,-⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts29 pool token a fixed distinct tokenId inputs plan (plan_of_source38 source)
  have systemToken := systemTokenRow system token systemId tokenId
  have hpre : root.pre = b := by rw [shape]; rfl
  rw [shape] at frame
  have f : ChildFrames26 (Body26 sys
      (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b' c true tokenBody)
      (.seq (.atom c w1) (.atom w1 w2))) := frame
  have hseqF : ∀ x y, ChildFrames26 (.seq x y) ↔ ChildFrames26 x ∧ ChildFrames26 y := fun _ _ => Iff.rfl
  unfold Body26 at f
  obtain ⟨tokenF,-⟩ := ((foldr_pred30 _ hseqF _ _).mp f).2
  have reachedChild : ReachedCall
      [Execution21.call plan.instruction (Settle26 (layout26 .genesis) a) signers b' c true tokenBody] 0
      plan.instruction (Settle26 (layout26 .genesis) a)
      (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b' c true tokenBody) :=
    ⟨rfl,signers,b',c,tokenBody,rfl⟩
  have tokenFrame : ∀ key, (∀ m ∈ plan.instruction.accounts.val, m.pubkey ≠ key) → c key = b' key :=
    tokenF reachedChild
  have unpassed := unpassed38 distinct token plan wire
  have hLane : c (a 1).key = b' (a 1).key := tokenFrame _ (unpassed _ (Or.inl rfl))
  have hPage : c (a 2).key = b' (a 2).key := tokenFrame _ (unpassed _ (Or.inr rfl))
  have laneB' : b' (a 1).key = b (a 1).key :=
    sys_untouched38 distinct sys b b' chain 1 (by omega) (by omega) (by omega) info
  have vaultB' : b' (a 6).key = b (a 6).key :=
    sys_untouched38 distinct sys b b' chain 6 (by omega) (by omega) (by omega) info
  have laneLenPhys := AspisRefine.BorrowFix29.entry_length29 (Entry26 (layout26 .genesis) a) cells root (a 1) 1#usize
    laneLen carried entryData (entry_index29 a 1 (by decide)) laneRead
  rw [hpre] at laneLenPhys
  have laneBounds : WriteBounds16 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c := by
    refine ⟨laneFit.1,laneFit.2.1,?_⟩
    rw [hLane,laneB',← laneLenPhys]
    exact laneFit.2.2
  have laneAfter := (wl laneBounds.1 laneBounds.2.1 laneBounds.2.2 laneWrite).2.2.2
  have pageDifferent : (a 2).key ≠ (a 1).key := ne38 a distinct 2 1 (by omega) (by omega) (by omega)
  have copyLen : (128#usize).val ≤ (copy.copied_data.deref.val).length := by
    have := pageFit.2.2
    simpa [alloc.vec.Vec.deref,alloc.vec.Vec.val] using this
  have pageBounds : WriteBounds16 (a 2) 0#usize 128#usize (Array.to_slice prefixBytes) w1 := by
    refine ⟨pageFit.1,pageFit.2.1,?_⟩
    rw [laneAfter (a 2).key pageDifferent,hPage,b'eq,qpost]
    exact copyLen
  have pageAfter := (wr pageBounds.1 pageBounds.2.1 pageBounds.2.2 pageWrite).2.2.2
  have vaultLane : (a 6).key ≠ (a 1).key := ne38 a distinct 6 1 (by omega) (by omega) (by omega)
  have vaultPage : (a 6).key ≠ (a 2).key := ne38 a distinct 6 2 (by omega) (by omega) (by omega)
  have fl := laneAfter (a 6).key vaultLane
  have fr := pageAfter (a 6).key vaultPage
  have hseq : ∀ x y, Frames4 pool token (a 6).key [pool] (.seq x y) ↔
      Frames4 pool token (a 6).key [pool] x ∧ Frames4 pool token (a 6).key [pool] y := fun _ _ => Iff.rfl
  have bodyFrames : Frames4 pool token (a 6).key [pool] (Body26 sys
      (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b' c true tokenBody)
      (.seq (.atom c w1) (.atom w1 w2))) := by
    unfold Body26
    rw [foldr_pred30 _ hseq]
    refine ⟨?_,?_,?_,?_⟩
    · intro p mem
      obtain ⟨ix',signers',b0,c0,body0,hp,program0,bpre,bpost,frame0,metas⟩ := info p mem
      subst hp
      refine fun _ hne _ => atoms_frames30 pool token _ ix' _ ?_ body0 frame0
      intro m hm e
      rcases metas m hm with h' | h'
      · exact ne38 a distinct 6 8 (by omega) (by omega) (by omega) (e.symm.trans h')
      · exact vaultPage (e.symm.trans h')
    · exact fun _ hne => absurd program hne
    · simp [Frames4,fl]
    · simp [Frames4,fr]
  rw [shape]
  intro _ _ _
  rw [ixProgram]
  exact bodyFrames

#print axioms sys_untouched38
#print axioms unpassed38
#print axioms tokenEffects38
#print axioms scope38
#print axioms frames38
end AspisRefine.BorrowFix38
end
