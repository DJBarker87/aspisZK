import AspisDepositFrames16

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

def EmptyCopy16 (copy : account_write.AccountCopyV1) : account_write.AccountCopyV1 :=
  {copy with copied_data := ⟨Slice.from [] (by simp)⟩}

def FlipCopy16 (copy : account_write.AccountCopyV1) : account_write.AccountCopyV1 :=
  {copy with copied_data := ⟨if copy.copied_data.deref.val = [] then
    Slice.from [0#u8] (by scalar_tac) else Slice.from [] (by simp)⟩}

theorem flip_copy_diff16 (copy : account_write.AccountCopyV1) :
    (FlipCopy16 copy).copied_data ≠ copy.copied_data := by
  intro same
  have bytes := congrArg (fun x : alloc.vec.Vec U8 => x.deref.val) same
  by_cases empty : copy.copied_data.deref.val = []
  · simp only [alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val] at empty
    simp [FlipCopy16,empty,alloc.vec.Vec.deref,alloc.vec.Vec.val] at bytes
  · simp only [alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val] at empty
    simp [FlipCopy16,empty,alloc.vec.Vec.deref,alloc.vec.Vec.val] at bytes
    exact empty bytes.symm

def ErasePages16 (a : Fin 8 → solana_account_info.AccountInfo) (c : PhysicalAccountState) : PhysicalAccountState :=
  fun key => if key = (a 1).key ∨ key = (a 2).key then EmptyCopy16 (c key) else c key

def BadWrite16 (a : Fin 8 → solana_account_info.AccountInfo) (c : PhysicalAccountState) : PhysicalAccountState :=
  fun key => if key = (a 6).key then FlipCopy16 (c key) else EmptyCopy16 (c key)

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

/-- Every whole-antecedent execution, including the round-15 witness, has
an alternative physical trace admitted by the same antecedent with a false
vault frame. Source arguments and all SDK observations are preserved. -/
theorem frame_counter16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ badRoot, badRoot.pre = root.pre ∧
      Antecedent16 pool token a data rent runtime runtimeOut cells lamports badRoot entryIx depth top n ∧
      ¬ Frames4 pool token (a 6).key [] badRoot := by
  obtain ⟨inputs,header,plan,append,source⟩ := source_sites16 h
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have inner := plan_identity16 pool a inputs plan source.2.2.1
  have program := (identity_token16 pool token a inputs.master.identity inputs.amount plan unique fixed tokenId inner).1
  obtain ⟨b,c,w1,w2,w3,body,signers,ix,entryProgram,shape,rows,wl,wr,wf⟩ := sites inputs header plan append source
  have neq (i j : Fin 8) (ne : i ≠ j) : (a i).key ≠ (a j).key := fun e => ne (unique e)
  have laneVault := neq 1 6 (by decide)
  have pageVault := neq 2 6 (by decide)
  have sourceLane := neq 4 1 (by decide)
  have sourcePage := neq 4 2 (by decide)
  have vaultLane := neq 6 1 (by decide)
  have vaultPage := neq 6 2 (by decide)
  let c' := ErasePages16 a c
  let w := BadWrite16 a c
  let badRoot := Execution21.call ix (EntrySlice10 a) [] b w true
    (Body10 plan.instruction (SettlementSlice10 a) signers b c' w w w body)
  have preSame : badRoot.pre = root.pre := by rw [shape]; rfl
  have lanePool : (b (a 1).key).copied_owner = pool := by
    have eo := entryOwner 1#usize (a 1) (by simp [EntrySlice10,Slice.index_usize])
    simpa only [shape,Execution21.pre,laneOwner] using eo
  have pagePool : (b (a 2).key).copied_owner = pool := by
    have eo := entryOwner 2#usize (a 2) (by simp [EntrySlice10,Slice.index_usize])
    simpa only [shape,Execution21.pre,pageOwner] using eo
  let child := Execution21.call plan.instruction (SettlementSlice10 a) signers b c true body
  have oldReached : ReachedCall [child] 0 plan.instruction (SettlementSlice10 a) child :=
    ⟨rfl,signers,b,c,body,rfl⟩
  have newSites : AtSuccessfulSites10 pool token a data badRoot := by
    intro i' h' p' x' source'
    obtain ⟨ei,eh,ep,ea⟩ := source_sites_unique10 pool a data inputs i' header h' plan p' append x' source source'
    subst i'; subst h'; subst p'; subst x'
    refine ⟨b,c',w,w,w,body,signers,ix,entryProgram,rfl,?_,?_,?_,?_⟩
    · constructor
      · intro _ v d src dst observed srcAt dstAt
        have cp := rows.1 oldReached v d src dst observed srcAt dstAt
        have es := Result.ok_injective (srcAt.symm.trans (slice_widths10 a).2.2.2.1)
        have ed := Result.ok_injective (dstAt.symm.trans (slice_widths10 a).2.2.2.2)
        subst src; subst dst
        simpa [child,Execution21.post,c',ErasePages16,sourceLane,sourcePage,vaultLane,vaultPage] using cp
      · intro _ pid key domain
        have notLane : key ≠ (a 1).key := by
          intro e; subst key
          exact different (lanePool.symm.trans domain.1)
        have notPage : key ≠ (a 2).key := by
          intro e; subst key
          exact different (pagePool.symm.trans domain.1)
        simpa [child,Execution21.pre,Execution21.post,c',ErasePages16,notLane,notPage] using
          rows.2 oldReached pid key domain
    · intro _ _ fits
      have impossible : 768 ≤ 0 := by
        simpa [c',ErasePages16,EmptyCopy16,alloc.vec.Vec.deref,alloc.vec.Vec.val] using fits
      omega
    · intro _ _ fits
      have ends := (append_ends_positive16 header inputs.append.root append source.2.2.2).1
      have impossible : append.root_end.val ≤ 0 := by
        simpa [w,BadWrite16,pageVault,EmptyCopy16,alloc.vec.Vec.deref,alloc.vec.Vec.val] using fits
      omega
    · intro _ _ fits
      have ends := (append_ends_positive16 header inputs.append.root append source.2.2.2).2
      have impossible : append.filled_end.val ≤ 0 := by
        simpa [w,BadWrite16,pageVault,EmptyCopy16,alloc.vec.Vec.deref,alloc.vec.Vec.val] using fits
      omega
  have ixEq : ix = entryIx := by
    obtain ⟨sg,bb,aa,ss,bd,eq⟩ := reached.2
    exact (Execution21.call.inj (shape.symm.trans eq)).1
  have newReached : ReachedInvocation [badRoot] 0 entryIx (EntrySlice10 a) badRoot := by
    refine ⟨rfl,[],b,w,true,Body10 plan.instruction (SettlementSlice10 a) signers b c' w w w body,?_⟩
    rw [← ixEq]
  have bodySuccess : AllCallsSucceeded body := by
    simpa [shape,Body10,AllCallsSucceeded] using allSuccess
  have newSuccess : AllCallsSucceeded badRoot := by
    simpa [badRoot,Body10,AllCallsSucceeded] using bodySuccess
  have newH : Antecedent16 pool token a data rent runtime runtimeOut cells lamports badRoot entryIx depth top n := by
    refine ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,?_,?_,carried,?_,?_,?_,clones,metadata,
      newSites,tokenId,newReached,?_,topSdk,accepted,topOne,newSuccess,handler⟩
    · rw [preSame]; exact samePage
    · rw [preSame]; exact nonnative
    · simpa only [AspisContracts.EntryData,preSame] using entryData
    · simpa only [AspisContracts.EntryLamports,preSame] using entryLamports
    · simpa only [AspisContracts.EntryOwner,preSame] using entryOwner
    · intro _; exact height reached
  refine ⟨badRoot,preSame,newH,?_⟩
  intro frame
  have eq : (w (a 6).key).copied_data = (c' (a 6).key).copied_data := by
    simpa [badRoot,Frames4,Body10,entryProgram,program,different] using frame
  exact flip_copy_diff16 (c (a 6).key) (by
    simpa [w,c',BadWrite16,ErasePages16,vaultLane,vaultPage] using eq)

#print axioms flip_copy_diff16
#print axioms frame_counter16
end AspisRefine.BorrowFix16
end
