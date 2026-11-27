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
