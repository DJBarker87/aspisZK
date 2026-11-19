# Round 16 exact sources and statements

All new theorem binders, definitions, namespace opens and proofs are reproduced below.

## docs/research/future-version/lean/refine/AspisDepositAmount16.lean

Source SHA256: `2e2e95102bdbc292e50e4475cfc2ccd2c3808dfab7df062a2948b7332bd2c868`.

- 19: `amount16`

```lean
import AspisDepositReceipts16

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

theorem amount16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append, SourceSites10 pool a data inputs header plan append ∧
      plan.amount.val = inputs.amount.val := by
  obtain ⟨inputs,header,plan,append,source,program,src,mint,dst,auth,amount,wire,receipts,pda⟩ := shared16 h
  exact ⟨inputs,header,plan,append,source,amount⟩

#print axioms amount16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositAuthority16.lean

Source SHA256: `5b96fa2bd4c6c2b536fb758e1f5fe98a644fed10a07c62d2e09cc53a9515fbe2`.

- 19: `authority16`

```lean
import AspisDepositReceipts16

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

theorem authority16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append, SourceSites10 pool a data inputs header plan append ∧
      plan.authority = (a 5).key := by
  obtain ⟨inputs,header,plan,append,source,program,src,mint,dst,auth,amount,wire,receipts,pda⟩ := shared16 h
  exact ⟨inputs,header,plan,append,source,auth⟩

#print axioms authority16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositDepth16.lean

Source SHA256: `d34c0867bdc1841dbe0e9e0f3a227774a7a9cef8edd622ee11ec16bfb7ed28eb`.

- 16: `Antecedent16`
- 49: `depth16`

```lean
import AspisDepositWire10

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

/-- The unchanged round-10 antecedent, as a conjunction. -/
def Antecedent16
  (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat) : Prop :=
  Fixed10 ∧
  entryIx.data.slice = data ∧
  pool ≠ token ∧ Function.Injective (fun i => (a i).key) ∧
  (a 1).owner = pool ∧ (a 2).owner = pool ∧
  SamePageEntry10 root.pre (a 1).key n ∧
  NonNative3 token (root.pre (a 6).key) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (EntrySlice10 a) root ∧
  AspisContracts.EntryLamports lamports (EntrySlice10 a) root ∧
  AspisContracts.EntryOwner (EntrySlice10 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (EntrySlice10 a) ∧
  AtSuccessfulSites10 pool token a data root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (EntrySlice10 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt
    (fun _ => processor.runtime_stack_height_v1) [root] 0 entryIx (EntrySlice10 a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧
  depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (EntrySlice10 a) data rent runtime =
    .ok (.Ok (),runtimeOut)

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem depth16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) : depth = 1#usize := by
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  exact accepted.trans topOne

#print axioms depth16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositEndpoints16.lean

Source SHA256: `286efe54eef20492ae3ed3e4a74c3451e240767d0a83e1c7614d1c13a47d00ea`.

- 19: `endpoints16`

```lean
import AspisDepositReceipts16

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

theorem endpoints16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    Endpoints4 pool token [] root := by
  obtain ⟨inputs,header,plan,append,source⟩ := source_sites16 h
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have inner := plan_identity16 pool a inputs plan source.2.2.1
  have program := (identity_token16 pool token a inputs.master.identity inputs.amount plan unique fixed tokenId inner).1
  obtain ⟨b,c,w1,w2,w3,body,signers,ix,entryProgram,shape,rows,wl,wr,wf⟩ := sites inputs header plan append source
  rw [shape]
  simp [Endpoints4,Body10,Execution21.pre,Execution21.post,entryProgram,program,different]

#print axioms endpoints16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositFrameCounter16.lean

Source SHA256: `f6f86be0675fcc727399c2e0f3998ebb91398f06fd073dba1d99e6f26848f07f`.

- 15: `EmptyCopy16`
- 18: `FlipCopy16`
- 22: `flip_copy_diff16`
- 32: `ErasePages16`
- 35: `BadWrite16`
- 46: `frame_counter16`

```lean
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
```

## docs/research/future-version/lean/refine/AspisDepositFrames16.lean

Source SHA256: `98f0cd47dfde2e33dd2850a88333377940e6aa60667613333a3ed99fcea9a12c`.

- 19: `frames16`

```lean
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
```

## docs/research/future-version/lean/refine/AspisDepositLayer1Statement16.lean

Source SHA256: `fcd326ea765d6af17abe2e34606934933b2c6de8837da740432bd2cb2edd5b39`.

- 23: `Statement16`
- 43: `deposit_layer1_16`
- 54: `statement10_false16`

```lean
import AspisDepositRootSuccess16
import AspisDepositEndpoints16
import AspisDepositFrames16
import AspisDepositFrameCounter16
import AspisDepositNested16
import AspisDepositTokenEffects16
import AspisDepositScope16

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

/-- Corrected target: the original conclusion with the missing physical
write admission explicit. The round-10 target remains unchanged. -/
def Statement16 : Prop :=
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n →
  WritePhysicalAdmission16 pool a data root →
  LocalPhysical10 pool token (a 6).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
      (plan : vault.LegacyDepositTransferPlanV1) (append : history.RootPageAppendOneV1),
    SourceSites10 pool a data inputs header plan append ∧
    plan.instruction.program_id = token ∧
    plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧
    plan.vault = (a 6).key ∧ plan.authority = (a 5).key ∧
    plan.amount.val = inputs.amount.val ∧
    TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump)

theorem deposit_layer1_16 : Statement16 := by
  intro pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n h admission
  exact ⟨⟨rootSuccess16 h,endpoints16 h,frames16 h admission,nested16 h,tokenEffects16 h,scope16 h⟩,
    depth16 h,shared16 h⟩

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

/-- The original proposition is false whenever its antecedent has a witness. -/
theorem statement10_false16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ¬ DepositLayer1Statement10 := by
  obtain ⟨badRoot,_,badH,badFrame⟩ := frame_counter16 h
  intro layer1
  rcases badH with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have result := layer1 pool token a data rent runtime runtimeOut cells lamports badRoot entryIx depth top n
    fixed dataEq different unique laneOwner pageOwner samePage nonnative carried entryData entryLamports entryOwner
    clones metadata sites tokenId reached height topSdk accepted topOne allSuccess handler
  exact badFrame result.1.2.2.1

#print axioms deposit_layer1_16
#print axioms statement10_false16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositLayer2Plug16.lean

Source SHA256: `99292e7d2c44993459204b82917d105d810b680668908317a4b5a1749658389e`.

- 18: `PoolCalls11`
- 24: `deposit_layer2_plug16`

```lean
import AspisDepositLayer1Statement16
import AspisVaultPhysicalProof7

/-! Corrected deposit consumer plug. Physical write admission is explicit.
The transaction has one root instruction. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix16Plug
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7Proof AspisRefine.BorrowFix10
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Count the full tree, including Token implementation bodies. -/
def PoolCalls11 (pool : solana_pubkey.Pubkey) : Execution21 → Nat
  | .atom _ _ => 0
  | .seq a b => PoolCalls11 pool a + PoolCalls11 pool b
  | .call ix _ _ _ _ _ body => (if ix.program_id = pool then 1 else 0) + PoolCalls11 pool body

/-- The round-11 transaction facts, plus the corrected physical admission. -/
theorem deposit_layer2_plug16 :
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  Fixed10 →
  entryIx.data.slice = data →
  pool ≠ token → Function.Injective (fun i => (a i).key) →
  (a 1).owner = pool → (a 2).owner = pool →
  SamePageEntry10 root.pre (a 1).key n →
  NonNative3 token (root.pre (a 6).key) →
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
  AspisContracts.EntryData cells (EntrySlice10 a) root →
  AspisContracts.EntryLamports lamports (EntrySlice10 a) root →
  AspisContracts.EntryOwner (EntrySlice10 a) root →
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
  ReadMetadata10 cells lamports (EntrySlice10 a) →
  AtSuccessfulSites10 pool token a data root →
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token →
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (EntrySlice10 a) root →
  AspisContracts.RuntimeStackHeight.stackHeightAt
    (fun _ => processor.runtime_stack_height_v1) [root] 0 entryIx (EntrySlice10 a) root depth →
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top →
  depth = top → top = 1#usize →
  AllCallsSucceeded root →
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (EntrySlice10 a) data rent runtime =
    .ok (.Ok (),runtimeOut) →
  WritePhysicalAdmission16 pool a data root →
  ∀ (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1)),
  system ≠ token →
  AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1 →
  t.1.committed = true →
  t.1.instructions = t.2.map Prod.fst →
  t.2.map Prod.fst = [root] →
  Thread21 t.1.instructions t.1.entry t.1.tentative →
  rss = t.2.map (fun r => scopedReceipts16 token [] r.1) →
  PoolCalls11 pool root = 1 →
  PhysicalTransaction pool token (a 6).key t rss ∧
  SolvencyConclusion4 pool token (a 6).key [rss] t.1.before t.1.after := by
  intro pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n
  intro fixed dataEq different unique laneOwner pageOwner samePage nonnative carried
  intro entryData entryLamports entryOwner clones metadata sites tokenId reached height topSdk
  intro accepted topOne allSuccess handler admission
  intro system t rss systemDifferent preprocess committed rootEnumeration soleRoot
  intro threading receiptAssembly onlyPool
  have localResult := deposit_layer1_16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n
    ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩ admission
  have rootList : t.1.instructions = [root] := rootEnumeration.trans soleRoot
  have entryLink : root.pre = t.1.entry := by
    rw [rootList] at threading
    cases threading with | cons _ _ _ _ h _ => exact h
  have rootMember (r) (hr : r ∈ t.2) : r.1 = root := by
    have hm : r.1 ∈ t.2.map Prod.fst := List.mem_map.mpr ⟨r,hr,rfl⟩
    simpa only [soleRoot,List.mem_singleton] using hm
  have entryToken : (t.1.entry (a 6).key).copied_owner = token := by
    rw [← entryLink]
    exact nonnative.1
  have preprocessingData : (t.1.entry (a 6).key).copied_data =
      (t.1.before (a 6).key).copied_data := by
    obtain ⟨owner,frame | nonce⟩ := preprocess.2 (a 6).key
    · exact frame
    · exact False.elim (systemDifferent (nonce.symm.trans (owner.symm.trans entryToken)))
  have physical : PhysicalTransaction pool token (a 6).key t rss := by
    refine ⟨⟨preprocessingData,?_⟩,?_,?_⟩
    · rw [committed]
      refine ⟨rootEnumeration,threading,receiptAssembly,?_⟩
      intro r hr
      rw [rootMember r hr]
      exact localResult.1
    · intro failed
      rw [committed] at failed
      cases failed
    · intro _ e he
      rw [rootList] at he
      have eq : e = root := List.mem_singleton.mp he
      simpa only [eq] using allSuccess
  have width : (t.1.before (a 6).key).copied_data.deref.val.length = 165 := by
    rw [← preprocessingData,← entryLink]
    exact nonnative.2.1
  refine ⟨physical,?_⟩
  exact layer2_proved7 pool token (a 6).key (t.1.before (a 6).key)
    [t] [rss] t.1.before t.1.after width rfl ⟨rfl,rfl⟩ (.cons physical .nil)

#print axioms deposit_layer2_plug16
end AspisRefine.BorrowFix16Plug
end
```

## docs/research/future-version/lean/refine/AspisDepositMint16.lean

Source SHA256: `d11059a11b0e193291e14e9a38884ef9c06d05aa83e487cfe0a283a9b20d4821`.

- 19: `mint16`

```lean
import AspisDepositReceipts16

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

theorem mint16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append, SourceSites10 pool a data inputs header plan append ∧
      plan.mint = (a 3).key := by
  obtain ⟨inputs,header,plan,append,source,program,src,mint,dst,auth,amount,wire,receipts,pda⟩ := shared16 h
  exact ⟨inputs,header,plan,append,source,mint⟩

#print axioms mint16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositNested16.lean

Source SHA256: `96abeed0d9522458e4af2df0dc807671dfb397bd8f7e4142ff64ce511d5295c6`.

- 19: `nested16`

```lean
import AspisDepositReceipts16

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

theorem nested16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    Nested4 pool token [] root := by
  obtain ⟨inputs,header,plan,append,source⟩ := source_sites16 h
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have inner := plan_identity16 pool a inputs plan source.2.2.1
  have program := (identity_token16 pool token a inputs.master.identity inputs.amount plan unique fixed tokenId inner).1
  obtain ⟨b,c,w1,w2,w3,body,signers,ix,entryProgram,shape,rows,wl,wr,wf⟩ := sites inputs header plan append source
  rw [shape]
  simp [Nested4,Body10,entryProgram,program,different,Ne.symm different]

#print axioms nested16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositProgramId16.lean

Source SHA256: `6a3d0d591fb4a016aa82aa829bcb6830e04725c5a699f2cd828056d5db662267`.

- 19: `programId16`

```lean
import AspisDepositReceipts16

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

theorem programId16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append, SourceSites10 pool a data inputs header plan append ∧
      plan.instruction.program_id = token := by
  obtain ⟨inputs,header,plan,append,source,program,src,mint,dst,auth,amount,wire,receipts,pda⟩ := shared16 h
  exact ⟨inputs,header,plan,append,source,program⟩

#print axioms programId16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositReceipts16.lean

Source SHA256: `5c05aa81887cdc558e93c83e18f009f544c5de812cae91fb44ef4dc6376008ee`.

- 21: `shared16`
- 44: `scoped_receipts16`

```lean
import AspisDepositSites16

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

/-- All source-determined values are joined to SourceSites10, without
choosing a second plan. -/
theorem shared16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append,
      SourceSites10 pool a data inputs header plan append ∧
      plan.instruction.program_id = token ∧
      plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧ plan.vault = (a 6).key ∧
      plan.authority = (a 5).key ∧ plan.amount.val = inputs.amount.val ∧
      TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
        plan.amount plan.decimals = .ok plan.instruction ∧
      scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
      ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump) := by
  obtain ⟨inputs,header,plan,append,source⟩ := source_sites16 h
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have inner := plan_identity16 pool a inputs plan source.2.2.1
  obtain ⟨program,src,mint,dst,auth,amount,wire⟩ :=
    identity_token16 pool token a inputs.master.identity inputs.amount plan unique fixed tokenId inner
  obtain ⟨b,c,w1,w2,w3,body,signers,ix,entryProgram,shape,rows,wl,wr,wf⟩ := sites inputs header plan append source
  refine ⟨inputs,header,plan,append,source,program,src,mint,dst,auth,amount,wire,?_,?_⟩
  · rw [shape]
    simp [scopedReceipts16,Body10,entryProgram,program,different]
  · exact identity_vault16 pool a inputs.master.identity inputs.amount plan unique fixed.1 inner

theorem scoped_receipts16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append, SourceSites10 pool a data inputs header plan append ∧
      scopedReceipts16 token [] root = [(plan.instruction,[pool])] := by
  obtain ⟨inputs,header,plan,append,source,_,_,_,_,_,_,_,receipts,_⟩ := shared16 h
  exact ⟨inputs,header,plan,append,source,receipts⟩

#print axioms shared16
#print axioms scoped_receipts16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositRootSuccess16.lean

Source SHA256: `47a14970ebce12abcd36e426bc8994949fe645b33600182011f9a5b3a81ecdf2`.

- 19: `rootSuccess16`

```lean
import AspisDepositReceipts16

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

theorem rootSuccess16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    root.RootSuccess := by
  obtain ⟨inputs,header,plan,append,source⟩ := source_sites16 h
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have inner := plan_identity16 pool a inputs plan source.2.2.1
  have program := (identity_token16 pool token a inputs.master.identity inputs.amount plan unique fixed tokenId inner).1
  obtain ⟨b,c,w1,w2,w3,body,signers,ix,entryProgram,shape,rows,wl,wr,wf⟩ := sites inputs header plan append source
  rw [shape]
  rfl

#print axioms rootSuccess16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositScope16.lean

Source SHA256: `b7f27aa11ce60b937785dcf6a0561f04266acf6aa3f41ad4f72611190e4ccdc7`.

- 19: `scope16`

```lean
import AspisDepositTokenEffects16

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

theorem scope16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    Scope4 pool token (a 6).key [] root := by
  obtain ⟨inputs,header,plan,append,source⟩ := source_sites16 h
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have inner := plan_identity16 pool a inputs plan source.2.2.1
  obtain ⟨program,src,mint,dst,auth,amount,wire⟩ :=
    identity_token16 pool token a inputs.master.identity inputs.amount plan unique fixed tokenId inner
  obtain ⟨n,decoded⟩ := transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
    plan.amount plan.decimals plan.instruction [pool] wire
  obtain ⟨b,c,w1,w2,w3,body,signers,ix,entryProgram,shape,rows,wl,wr,wf⟩ := sites inputs header plan append source
  rw [shape]
  simp [Scope4,Body10,entryProgram,program,different,decoded]

#print axioms scope16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositSites16.lean

Source SHA256: `6ed570ffe8772ab018da6e7c73c76839dbfd4ce6b5a1271d0e009e9acc99f0ae`.

- 16: `existing_writes16`
- 43: `write_append16`
- 62: `source_sites16`

```lean
import AspisDepositToken16
import AspisDepositWriteEnvironment12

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

theorem existing_writes16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
    (plan : vault.LegacyDepositTransferPlanV1)
    (loaded : pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs))
    (selected : pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
      inputs.lane inputs.append.root_sequence = .ok (.Ok (.ExistingSamePage header,3#usize,8#usize)))
    (planned : pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize = .ok (.Ok plan))
    (success : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool
      (EntrySlice10 a) data rent runtime = .ok (.Ok (),runtimeOut)) :
    pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none (.ExistingSamePage header) inputs = .ok (.Ok ()) := by
  have lane : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have page : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok (a 2) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1 at success
  simp only [loaded,lane,page,selected,planned,bind_ok,uncurry_apply_pair,prepare_existing10] at success
  accepted_steps success
  all_goals
    have he := Result.ok_injective success
    cases he
    simpa only [pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX] using
      (show pair_forest.write_deposit_accounts_v1 (EntrySlice10 a)
        pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX none (.ExistingSamePage header) inputs = .ok (.Ok ()) by assumption)

theorem write_append16 (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
    (success : pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none
      (.ExistingSamePage header) inputs = .ok (.Ok ())) :
    ∃ append, history.root_page_append_one_v1 header inputs.append.root = .ok append := by
  unfold pair_forest.write_deposit_accounts_v1 pair_forest.deposit_page_write_v1 at success
  have lane : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  rw [lane] at success
  simp only [bind_ok] at success
  obtain ⟨out,inner,_⟩ := bind_ok_inv _ _ _ success
  obtain ⟨append,appended,_⟩ := bind_ok_inv _ _ _ inner
  exact ⟨append,appended⟩

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem source_sites16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append, SourceSites10 pool a data inputs header plan append := by
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,header,plan,loaded,selected,planned⟩ := handler_same_page16 pool a data rent runtime runtimeOut handler
  have writes := existing_writes16 pool a data rent runtime runtimeOut inputs header plan loaded selected planned handler
  obtain ⟨append,appended⟩ := write_append16 a inputs header writes
  exact ⟨inputs,header,plan,append,loaded,selected,planned,appended⟩

#print axioms existing_writes16
#print axioms write_append16
#print axioms source_sites16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositSource16.lean

Source SHA256: `67c3b057660bdba29ad29bf34f5902e3e44a496eeb2147a7d995ac1e74ea0073`.

- 19: `source16`

```lean
import AspisDepositReceipts16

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

theorem source16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append, SourceSites10 pool a data inputs header plan append ∧
      plan.source = (a 4).key := by
  obtain ⟨inputs,header,plan,append,source,program,src,mint,dst,auth,amount,wire,receipts,pda⟩ := shared16 h
  exact ⟨inputs,header,plan,append,source,src⟩

#print axioms source16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositStages16.lean

Source SHA256: `bbe1a315a4b3821c8c4ac9cb4e9c3b56e2ac21bf50058e50296a54513ebefd99`.

- 17: `handler_stages16`
- 37: `plan_count16`
- 59: `select_eight16`
- 81: `handler_same_page16`

```lean
import AspisDepositDepth16
import AspisDepositJointInterface10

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

/-- Extract the three source stages preceding preparation, on this same call. -/
theorem handler_stages16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool
      (EntrySlice10 a) data rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs mode start count plan,
      pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs) ∧
      pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence = .ok (.Ok (mode,start,count)) ∧
      pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs start count = .ok (.Ok plan) := by
  have lane : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have page : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok (a 2) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1 at success
  simp only [lane,page,bind_ok] at success
  accepted_steps success
  all_goals exact ⟨_,_,_,_,_,by assumption,by assumption,by assumption⟩

theorem plan_count16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (plan : vault.LegacyDepositTransferPlanV1)
    (success : pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs start count = .ok (.Ok plan)) :
    count = 8#usize := by
  unfold pair_forest.plan_deposit_transfer_v1 at success
  obtain ⟨r,observed,success⟩ := bind_ok_inv _ _ _ success
  have exactCount : r = .Ok () := by
    cases r with
    | Ok value => cases value; rfl
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at success
  rw [exactCount] at observed
  unfold pair_forest.require_exact_account_count at observed
  simp only [Slice.len,EntrySlice10,Slice.from_val,List.length_cons,List.length_nil] at observed
  split at observed
  · accepted_steps observed
  · rename_i noDiff
    apply UScalar.eq_of_val_eq
    simpa using noDiff

theorem select_eight16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (sequence : U64) (mode : pair_forest.PairForestDepositPageModeV1) (start : Usize)
    (success : pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
      lane sequence = .ok (.Ok (mode,start,8#usize))) :
    ∃ header, mode = .ExistingSamePage header ∧ start = 3#usize := by
  unfold pair_forest.select_deposit_page_mode_v1 at success
  accepted_steps success
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective success)
    first
    | solve
      | have impossible := congrArg (fun x => x.2.2.val) he
        norm_num [pair_forest.FOREST_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT,
          pair_forest.FOREST_DEPOSIT_ROLLOVER_ACCOUNT_COUNT,UScalar.ofNatCore_val_eq] at impossible
    | have hs := congrArg (fun x => x.2.1) he
      have hm := congrArg Prod.fst he
      exact ⟨_,hm.symm,hs.symm⟩

/-- Successful preparation is irrelevant to this classification: an eight-
account handler success can only select ExistingSamePage. -/
theorem handler_same_page16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool
      (EntrySlice10 a) data rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs header plan,
      pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs) ∧
      pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence = .ok (.Ok (.ExistingSamePage header,3#usize,8#usize)) ∧
      pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize = .ok (.Ok plan) := by
  obtain ⟨inputs,mode,start,count,plan,loaded,selected,planned⟩ := handler_stages16 pool a data rent runtime runtimeOut success
  have countEq := plan_count16 pool a inputs start count plan planned
  subst count
  obtain ⟨header,modeEq,startEq⟩ := select_eight16 pool a inputs.lane inputs.append.root_sequence mode start selected
  subst mode; subst start
  exact ⟨inputs,header,plan,loaded,selected,planned⟩

#print axioms handler_stages16
#print axioms plan_count16
#print axioms select_eight16
#print axioms handler_same_page16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositToken16.lean

Source SHA256: `c9430e7a225cd473b9e364af4449c9256b6742dac483d4fda8f38d62a408df6f`.

- 15: `transfer_built16`
- 39: `identity_token16`
- 78: `token16`

```lean
import AspisDepositVault16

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

theorem transfer_built16 (token src mint dst authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) (first middle out : alloc.vec.Vec U8)
    (beginOk : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 10#usize) 12#u8 = .ok first)
    (extendOk : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 first
      (Array.to_slice (core.num.U64.to_le_bytes amount)) = .ok middle)
    (lastOk : alloc.vec.Vec.push middle decimals = .ok out) :
    TransferChecked10 token src mint dst authority amount decimals = .ok
      {program_id := token, accounts := ⟨Array.to_slice (Array.make 4#usize
        [⟨src,false,true⟩,⟨mint,false,false⟩,⟨dst,false,true⟩,⟨authority,true,false⟩])⟩, data := out} := by
  have firstValues := push_values10 _ _ _ beginOk
  have middleValues := extend_bytes10 _ _ _ extendOk
  have finalValues := push_values10 _ _ _ lastOk
  have bytes : out.val = 12#u8 :: ((core.num.U64.to_le_bytes amount).val ++ [decimals]) := by
    rw [finalValues,middleValues,firstValues]
    simp [alloc.vec.Vec.with_capacity,Array.to_slice]
  unfold TransferChecked10
  simp only [lift,bind_ok]
  congr 1
  congr 1
  apply alloc.vec.Vec.ext
  simpa only [alloc.vec.Vec.val,Slice.from_val] using bytes.symm

/-- Every shared field and the entire instruction come from this same
successful plan, for arbitrary successful amounts and decimals. -/
theorem identity_token16
    (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1) (amount : U32)
    (plan : vault.LegacyDepositTransferPlanV1)
    (unique : Function.Injective (fun i => (a i).key)) (fixed : Fixed10)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (success : vault.plan_legacy_deposit_transfer_from_identity_v1 pool (a 0).key identity
      (TokenSlice10 a) amount = .ok (.Ok plan)) :
    plan.instruction.program_id = token ∧
    plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧ plan.vault = (a 6).key ∧
    plan.authority = (a 5).key ∧ plan.amount.val = amount.val ∧
    TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals = .ok plan.instruction := by
  have metaRow := fixed.2.2.1
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at success
  rw [exact_five10 a unique fixed.1] at success
  simp only [bind_ok,uncurry_apply_pair] at success
  simp [Array.index_usize,Array.make] at success
  rw [tokenId] at success
  simp only [lift,bind_ok,uncurry_apply_pair,metaRow.1,metaRow.2,
    vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT] at success
  accepted_steps success
  all_goals repeat' (source_option10 success <;> accepted_steps success)
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective success)
    cases he
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_⟩
    · simp [core.convert.num.FromU64U32.from_val_eq]
    · apply transfer_built16
      · assumption
      · assumption
      · assumption

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem token16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan,
      pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs) ∧
      pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence = .ok (.Ok (.ExistingSamePage header,3#usize,8#usize)) ∧
      pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize = .ok (.Ok plan) ∧
      plan.instruction.program_id = token ∧
      plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧ plan.vault = (a 6).key ∧
      plan.authority = (a 5).key ∧ plan.amount.val = inputs.amount.val ∧
      TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
        plan.amount plan.decimals = .ok plan.instruction := by
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,header,plan,loaded,selected,planned⟩ := handler_same_page16 pool a data rent runtime runtimeOut handler
  exact ⟨inputs,header,plan,loaded,selected,planned,
    identity_token16 pool token a inputs.master.identity inputs.amount plan unique fixed tokenId
      (plan_identity16 pool a inputs plan planned)⟩

#print axioms transfer_built16
#print axioms identity_token16
#print axioms token16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositTokenEffects16.lean

Source SHA256: `9e2867cffba0f6322f02d02c49ef49dc356a700a6458e53e02bbad4383d8a5e8`.

- 16: `transfer_class16`
- 29: `transfer_width16`
- 43: `tokenEffects16`

```lean
import AspisDepositReceipts16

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

/-- Classify the complete instruction; ancestry does not change decoding. -/
theorem transfer_class16 (token src mint dst authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) (ix : solana_instruction.Instruction)
    (ancestors : List solana_pubkey.Pubkey)
    (built : TransferChecked10 token src mint dst authority amount decimals = .ok ix) :
    ∃ n, instructionOp3 (ix,ancestors) = some (.transfer src dst n) := by
  unfold TransferChecked10 at built
  simp only [lift,bind_ok] at built
  have same := Result.ok_injective built
  subst ix
  have width := (core.num.U64.to_le_bytes amount).length_eq
  simp [instructionOp3,decodedFlow1,metaKey1,alloc.vec.Vec.val,Array.to_slice,Array.make_val,
    Slice.from_val,List.length_append,width]

theorem transfer_width16 (src dst key : solana_pubkey.Pubkey) (n : Nat)
    (b c : account_write.AccountCopyV1)
    (effect : RawEffect3 (.transfer src dst n) key b c) : c.copied_data.deref.val.length = 165 := by
  obtain ⟨x,_,_,y,returned,_,_,_⟩ := effect
  unfold vaultAmount1 at returned
  split at returned
  · assumption
  · cases returned

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem tokenEffects16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    TokenEffects4 pool token (a 6).key [] root := by
  obtain ⟨inputs,header,plan,append,source⟩ := source_sites16 h
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have inner := plan_identity16 pool a inputs plan source.2.2.1
  obtain ⟨program,src,mint,dst,auth,amount,wire⟩ :=
    identity_token16 pool token a inputs.master.identity inputs.amount plan unique fixed tokenId inner
  obtain ⟨n,decoded⟩ := transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
    plan.amount plan.decimals plan.instruction [] wire
  obtain ⟨b,c,w1,w2,w3,body,signers,ix,entryProgram,shape,rows,wl,wr,wf⟩ := sites inputs header plan append source
  have domain : NonNative3 token (b (a 6).key) := by simpa only [shape,Execution21.pre] using nonnative
  let child := Execution21.call plan.instruction (SettlementSlice10 a) signers b c true body
  have reachedChild : ReachedCall [child] 0 plan.instruction (SettlementSlice10 a) child :=
    ⟨rfl,signers,b,c,body,rfl⟩
  obtain ⟨op,observed,raw⟩ := rows.2 reachedChild program (a 6).key domain
  have opEq := Option.some.inj (observed.symm.trans decoded)
  subst op
  have width := transfer_width16 (a 4).key (a 6).key (a 6).key n (b (a 6).key) (c (a 6).key) raw
  have decodedParent : instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 4).key (a 6).key n) := decoded
  rw [shape]
  simpa [TokenEffects4,Body10,entryProgram,program,different] using
    And.intro domain (And.intro width (show ∃ op, instructionOp3 (plan.instruction,[pool]) = some op ∧
      RawEffect3 op (a 6).key (b (a 6).key) (c (a 6).key) from ⟨_,decodedParent,raw⟩))

#print axioms transfer_class16
#print axioms transfer_width16
#print axioms tokenEffects16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositTransferChecked16.lean

Source SHA256: `80a0ee0e8b20b6ae1259aacf4a2abf74c7a4a20214422c572b4a9bb91a72f2b2`.

- 19: `transferChecked16`

```lean
import AspisDepositReceipts16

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

theorem transferChecked16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append, SourceSites10 pool a data inputs header plan append ∧
      TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
        plan.amount plan.decimals = .ok plan.instruction := by
  obtain ⟨inputs,header,plan,append,source,program,src,mint,dst,auth,amount,wire,receipts,pda⟩ := shared16 h
  exact ⟨inputs,header,plan,append,source,wire⟩

#print axioms transferChecked16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositVault16.lean

Source SHA256: `0c8177b6ac4d6e8c7d003d082ff872773311c2b3a5611606723dbb3d367f4874`.

- 15: `ne_false16`
- 22: `plan_identity16`
- 40: `identity_vault16`
- 68: `vault16`

```lean
import AspisDepositStages16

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

theorem ne_false16 (row : AspisContracts.SdkTypeModels.poolPubkeyEq)
    {p q : solana_pubkey.Pubkey}
    (observed : core.cmp.PartialEq.ne.trait_default
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey p q = .ok false) : p = q := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at row
  simpa [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,row,lift,bind_tc_eq] using observed

theorem plan_identity16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (plan : vault.LegacyDepositTransferPlanV1)
    (success : pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize = .ok (.Ok plan)) :
    vault.plan_legacy_deposit_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
      (TokenSlice10 a) inputs.amount = .ok (.Ok plan) := by
  unfold pair_forest.plan_deposit_transfer_v1 at success
  rw [token_end10] at success
  simp only [lift,bind_ok,uncurry_apply_pair] at success
  rw [token_suffix10] at success
  have tokenAt : Slice.index_usize (TokenSlice10 a) 4#usize = .ok (a 7) := by
    simp [TokenSlice10,Slice.index_usize]
  have masterAt : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok (a 0) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX]
  simp only [tokenAt,masterAt,bind_ok,uncurry_apply_pair] at success
  accepted_steps success
  all_goals exact success

theorem identity_vault16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1) (amount : U32)
    (plan : vault.LegacyDepositTransferPlanV1)
    (unique : Function.Injective (fun i => (a i).key))
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (success : vault.plan_legacy_deposit_transfer_from_identity_v1 pool (a 0).key identity
      (TokenSlice10 a) amount = .ok (.Ok plan)) :
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump) := by
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at success
  rw [exact_five10 a unique row] at success
  simp only [bind_ok,uncurry_apply_pair] at success
  simp [Array.index_usize,Array.make] at success
  accepted_steps success
  all_goals repeat' (source_option10 success <;> accepted_steps success)
  all_goals
    have found : ∃ out : solana_pubkey.Pubkey × U8,
        vault.pool_v1_vault_token_account_address pool (a 0).key = .ok out ∧ (a 6).key = out.1 := by
      refine ⟨_,by assumption,?_⟩
      exact ne_false16 row (by assumption)
    obtain ⟨out,returned,matched⟩ := found
    exact ⟨out.2,by simpa only [matched] using returned⟩

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem vault16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump) := by
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,header,plan,load,select,planned⟩ := handler_same_page16 pool a data rent runtime runtimeOut handler
  exact identity_vault16 pool a inputs.master.identity inputs.amount plan unique fixed.1
    (plan_identity16 pool a inputs plan planned)

#print axioms ne_false16
#print axioms plan_identity16
#print axioms identity_vault16
#print axioms vault16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositVaultRole16.lean

Source SHA256: `fa3682f5efce9b4a85faf62511b067a1e69864e0c7e6487cbe58674e7cae80a8`.

- 19: `vaultRole16`

```lean
import AspisDepositReceipts16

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

theorem vaultRole16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append, SourceSites10 pool a data inputs header plan append ∧
      plan.vault = (a 6).key := by
  obtain ⟨inputs,header,plan,append,source,program,src,mint,dst,auth,amount,wire,receipts,pda⟩ := shared16 h
  exact ⟨inputs,header,plan,append,source,dst⟩

#print axioms vaultRole16
end AspisRefine.BorrowFix16
end
```

## docs/research/future-version/lean/refine/AspisDepositWitnessCounter16.lean

Source SHA256: `96d1774bedcef3a477caae313a5f7585e9572219d981044a915796bb9520c683`.

- 17: `witness_antecedent16`
- 46: `round15_counterexample16`

```lean
import AspisDepositRelativeWitness15
import AspisDepositLayer1Statement16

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
open AspisRefine.BorrowFix10

theorem witness_antecedent16
    (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (handler : HandlerSuccess10 pool a rent runtime runtimeOut)
    (hyp : HypothesesExceptHandler10 pool token a cells lamports root) :
    Antecedent16 pool token a OneData10 rent runtime runtimeOut cells lamports root
      (EntryInstruction10 pool a) 1#usize 1#usize 1 := by
  rcases hyp with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess⟩
  exact ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩

#print axioms witness_antecedent16
end AspisRefine.BorrowFix16
end

noncomputable section
namespace AspisRefine.BorrowFix16Witness
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultCons
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix14 AspisRefine.BorrowFix15 AspisRefine.BorrowFix16
attribute [local instance] Classical.propDecidable

/-- Apply the compiled counterexample construction to the exact round-15
whole-antecedent witness and preserve its independent observation check. -/
theorem round15_counterexample16
    (pool token loader vaultAuthority : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality14 : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (unique : Function.Injective (fun i => (raw i).key))
    (tokenKey : (raw 7).key = token) (nonzeroKeys : NonzeroKeyDomain14 token raw)
    (dataHandlesDistinct14 : Function.Injective (fun i => (raw i).data))
    (refGuardsDistinct14 : Function.Injective g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts13 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize) (pageImage : Array U8 8256#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    let images := EntryImages14 token base bytes masterImage laneImage pageImage
    let cells := Cells14 a images
    let root := WitnessRoot10 pool token a cells lamports base rest (Head14 (bytes 3) (bytes 4))
      (Head14 (bytes 3) (bytes 5)) inputs.next_lane_image rootBytes
    ObsConsistent13 pool token loader vaultAuthority zero a bytes images g r lamports back inputs rootBytes
      (SourceCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump ∧
    (∀ i, cells (a i).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero a i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs14 pool token loader vaultAuthority a (bytes 0) (bytes 1) (bytes 3) (bytes 2) (bytes 4) (bytes 5)
       pageBump vaultBump authorityBump masterImage laneImage pageImage rootBytes inputs cells lamports base g r back →
     HandlerSuccess10 pool a rent runtime runtime ∧ HypothesesExceptHandler10 pool token a cells lamports root ∧
     ∃ badRoot, badRoot.pre = root.pre ∧
       Antecedent16 pool token a OneData10 rent runtime runtime cells lamports badRoot
         (EntryInstruction10 pool a) 1#usize 1#usize 1 ∧
       ¬ Frames4 pool token (a 6).key [] badRoot ∧ ¬ DepositLayer1Statement10) := by
  dsimp only
  obtain ⟨zero,bytes,masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,consistent,atCells,returned,whole⟩ :=
    relative_whole_and_consistent15 pool token loader vaultAuthority raw
      deployment registry authority binding masterBump laneBump pageBump vaultBump authorityBump
      base rest rent runtime lamports g r back fixed keyReturnTotality14 programsDifferent unique
      tokenKey nonzeroKeys dataHandlesDistinct14 refGuardsDistinct14 nonzeroBindings chunks
  refine ⟨zero,bytes,masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,consistent,atCells,returned,?_⟩
  intro carried cloneRow obs
  obtain ⟨handler,hyp⟩ := whole carried cloneRow obs
  have h := witness_antecedent16 pool token _ _ _ _ rent runtime runtime handler hyp
  obtain ⟨badRoot,preSame,badH,badFrame⟩ := frame_counter16 h
  exact ⟨handler,hyp,badRoot,preSame,badH,badFrame,statement10_false16 h⟩

#print axioms round15_counterexample16
end AspisRefine.BorrowFix16Witness
end
```

## docs/research/future-version/lean/refine/AspisDepositWriteBounds16.lean

Source SHA256: `a232766aff954711a1da70739281544eae1702abe43ae66a9442f4c05220868e`.

- 16: `WriteBounds16`
- 23: `WritePhysicalAdmission16`
- 33: `small_mod16`
- 39: `append_ends_positive16`
- 76: `write_successes16`

```lean
import AspisDepositReceipts16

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

/-- Caller-side numeric guards of AccountWriteBoundary at a physical site. -/
def WriteBounds16 (info : solana_account_info.AccountInfo) (start stop : Usize)
    (bytes : Slice U8) (before : PhysicalAccountState) : Prop :=
  start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
    stop.val ≤ (before info.key).copied_data.deref.val.length

/-- The missing source-to-physical admission target. It asserts only the
three numeric write guards, not a vault frame or any LocalPhysical10 clause. -/
def WritePhysicalAdmission16 (pool : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (data : Slice U8) (root : Execution21) : Prop :=
  ∀ inputs header plan append, SourceSites10 pool a data inputs header plan append →
  ∀ b c w1 w2 w3 body signers ix,
    root = .call ix (EntrySlice10 a) [] b w3 true
      (Body10 plan.instruction (SettlementSlice10 a) signers b c w1 w2 w3 body) →
    WriteBounds16 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c ∧
    WriteBounds16 (a 2) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 ∧
    WriteBounds16 (a 2) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2

theorem small_mod16 (n : Nat) (h : n < 2^32) : n % UScalar.size .Usize = n := by
  apply Nat.mod_eq_of_lt
  have lower : 2^32 ≤ UScalar.size .Usize := by
    cases System.Platform.numBits_eq <;> simp [UScalar.size,Usize.size,Usize.numBits, *]
  omega

theorem append_ends_positive16 (header : history.RootPageHeaderV1)
    (root : Array aspis_core.field.M31 8#usize) (append : history.RootPageAppendOneV1)
    (success : history.root_page_append_one_v1 header root = .ok append) :
    0 < append.root_end.val ∧ 0 < append.filled_end.val := by
  let f := core.convert.num.FromUsizeU16.from header.filled
  have fv : f.val = header.filled.val := by simp [f,core.convert.num.FromUsizeU16.from_val_eq]
  have fb : header.filled.val ≤ 65535 := by
    have bound := header.filled.hmax
    norm_num [U16.max,U16.numBits] at bound
    omega
  have mul : (Usize.wrapping_mul f (32#usize)).val = header.filled.val * 32 := by
    rw [Usize.wrapping_mul_val_eq,fv]
    simp only [UScalar.ofNatCore_val_eq]
    apply small_mod16; omega
  have start : (Usize.wrapping_add history.PAGE_ROOTS_OFFSET (Usize.wrapping_mul f (32#usize))).val =
      64 + header.filled.val * 32 := by
    rw [Usize.wrapping_add_val_eq,mul]
    simp only [history.PAGE_ROOTS_OFFSET,UScalar.ofNatCore_val_eq]
    apply small_mod16; omega
  have stop : (Usize.wrapping_add
      (Usize.wrapping_add history.PAGE_ROOTS_OFFSET (Usize.wrapping_mul f (32#usize))) (32#usize)).val =
      96 + header.filled.val * 32 := by
    rw [Usize.wrapping_add_val_eq,start]
    simp only [UScalar.ofNatCore_val_eq]
    rw [small_mod16 _ (by omega)]
    omega
  unfold history.root_page_append_one_v1 at success
  simp only [lift,bind_ok] at success
  obtain ⟨encoded,encoding,success⟩ := bind_ok_inv _ _ _ success
  have same := Result.ok_injective success
  subst append
  change 0 < (Usize.wrapping_add
    (Usize.wrapping_add history.PAGE_ROOTS_OFFSET (Usize.wrapping_mul f (32#usize))) (32#usize)).val ∧ 0 < (58#usize).val
  rw [stop]
  simp only [UScalar.ofNatCore_val_eq]
  omega

theorem write_successes16 (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
    (append : history.RootPageAppendOneV1)
    (appended : history.root_page_append_one_v1 header inputs.append.root = .ok append)
    (success : pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none
      (.ExistingSamePage header) inputs = .ok (.Ok ())) :
    account_write.write_account_data_v1 (a 1) 0#usize 768#usize
      (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
    account_write.write_account_data_v1 (a 2) append.root_start append.root_end
      (Array.to_slice append.root_bytes) = .ok (.Ok ()) ∧
    account_write.write_account_data_v1 (a 2) append.filled_start append.filled_end
      (Array.to_slice append.filled_bytes) = .ok (.Ok ()) := by
  have lane : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have page : Slice.index_usize (EntrySlice10 a) 2#usize = .ok (a 2) := by
    simp [EntrySlice10,Slice.index_usize]
  unfold pair_forest.write_deposit_accounts_v1 pair_forest.deposit_page_write_v1 at success
  simp only [lane,page,appended,bind_ok,uncurry_apply_pair,lift,AspisRefine.BorrowFix12.lane_size12] at success
  accepted_steps success
  all_goals
    refine ⟨by assumption,?_⟩
    unfold pair_forest.write_root_page_v1 at success
    simp only [lift,bind_ok] at success
    accepted_steps success
    all_goals exact ⟨by assumption,success⟩

#print axioms small_mod16
#print axioms append_ends_positive16
#print axioms write_successes16
end AspisRefine.BorrowFix16
end
```

