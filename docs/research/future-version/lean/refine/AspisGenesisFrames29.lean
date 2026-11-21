import AspisGenesisPhysical29

/-! Round 29. `Frames4` for the genesis deposit with the program-owned page,
and the whole corrected conclusion `Statement29`. The vault frame needs the
numeric guards of the two physical writes: the lane write [0,768) and the
page-prefix write [0,128). They come from the emitted fit checks
(`stages29`), the entry-data link (`entry_length29`) and the adopted METAS-form
unpassed-account clause at the one Token call (`CpiFrames26`): the lane and the
page are not among the accounts of the TransferChecked instruction. -/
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

theorem transfer_metas29 (token src mint dst authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) (ix : solana_instruction.Instruction)
    (built : TransferChecked10 token src mint dst authority amount decimals = .ok ix) :
    ix.accounts.val = [⟨src,false,true⟩,⟨mint,false,false⟩,⟨dst,false,true⟩,⟨authority,true,false⟩] := by
  unfold TransferChecked10 at built
  simp only [lift,bind_ok] at built
  have same := Result.ok_injective built
  subst ix
  rfl

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

/-- Clause 8: Frames4, from the METAS-form frame at the Token call. -/
theorem frames29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top)
    (frame : CpiFrames26 root) :
    Frames4 pool token (a 6).key [] root := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape29 h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts29 pool token a fixed distinct tokenId inputs plan source.2.2.1
  have metas := transfer_metas29 token (a 4).key (a 3).key (a 6).key (a 5).key plan.amount plan.decimals
    plan.instruction wire
  have hpre : root.pre = b := by rw [shape]; rfl
  rw [shape] at frame
  have f : ChildFrames26 (.seq (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b c true tokenBody)
      (.seq (.atom c w1) (.atom w1 w2))) := frame
  have reachedChild : ReachedCall
      [Execution21.call plan.instruction (Settle26 (layout26 .genesis) a) signers b c true tokenBody] 0
      plan.instruction (Settle26 (layout26 .genesis) a)
      (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b c true tokenBody) :=
    ⟨rfl,signers,b,c,tokenBody,rfl⟩
  have tokenFrame : ∀ key, (∀ m ∈ plan.instruction.accounts.val, m.pubkey ≠ key) → c key = b key :=
    f.1 reachedChild
  have unpassed : ∀ k, (k = (a 1).key ∨ k = (a 2).key) → ∀ m ∈ plan.instruction.accounts.val, m.pubkey ≠ k := by
    intro k hk m hm
    rw [metas] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl <;> intro e
    all_goals first
      | exact absurd (distinct 4 1 (by decide) (by decide) e) (by decide)
      | exact absurd (distinct 3 1 (by decide) (by decide) e) (by decide)
      | exact absurd (distinct 6 1 (by decide) (by decide) e) (by decide)
      | exact absurd (distinct 5 1 (by decide) (by decide) e) (by decide)
      | exact absurd (distinct 4 2 (by decide) (by decide) e) (by decide)
      | exact absurd (distinct 3 2 (by decide) (by decide) e) (by decide)
      | exact absurd (distinct 6 2 (by decide) (by decide) e) (by decide)
      | exact absurd (distinct 5 2 (by decide) (by decide) e) (by decide)
  have hLane : c (a 1).key = b (a 1).key := tokenFrame _ (unpassed _ (Or.inl rfl))
  have hPage : c (a 2).key = b (a 2).key := tokenFrame _ (unpassed _ (Or.inr rfl))
  have laneLenPhys := entry_length29 (Entry26 (layout26 .genesis) a) cells root (a 1) 1#usize laneLen carried
    entryData (entry_index29 a 1 (by decide)) laneRead
  have pageLenPhys := entry_length29 (Entry26 (layout26 .genesis) a) cells root (a 2) 2#usize pageLen carried
    entryData (entry_index29 a 2 (by decide)) pageRead
  rw [hpre] at laneLenPhys pageLenPhys
  have laneBounds : WriteBounds16 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c := by
    refine ⟨laneFit.1,laneFit.2.1,?_⟩
    rw [hLane,← laneLenPhys]
    exact laneFit.2.2
  have laneAfter := (wl laneBounds.1 laneBounds.2.1 laneBounds.2.2 laneWrite).2.2.2
  have pageDifferent : (a 2).key ≠ (a 1).key := by
    intro e; exact absurd (distinct 2 1 (by decide) (by decide) e) (by decide)
  have pageBounds : WriteBounds16 (a 2) 0#usize 128#usize (Array.to_slice prefixBytes) w1 := by
    refine ⟨pageFit.1,pageFit.2.1,?_⟩
    rw [laneAfter (a 2).key pageDifferent,hPage,← pageLenPhys]
    exact pageFit.2.2
  have pageAfter := (wr pageBounds.1 pageBounds.2.1 pageBounds.2.2 pageWrite).2.2.2
  have vaultLane : (a 6).key ≠ (a 1).key := by
    intro e; exact absurd (distinct 6 1 (by decide) (by decide) e) (by decide)
  have vaultPage : (a 6).key ≠ (a 2).key := by
    intro e; exact absurd (distinct 6 2 (by decide) (by decide) e) (by decide)
  have fl := laneAfter (a 6).key vaultLane
  have fr := pageAfter (a 6).key vaultPage
  rw [shape]
  simp [Frames4,ixProgram,program,different,fl,fr]

#print axioms transfer_metas29
#print axioms frames29
end AspisRefine.BorrowFix29
end
