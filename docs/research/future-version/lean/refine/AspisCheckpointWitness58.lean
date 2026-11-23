import AspisCheckpointClass58
import AspisCheckpointLog58
import AspisDepositLayer1Statement26
import AspisSettlementPayout22

/-! Round 58, part 3. The checkpoint-update instruction in `TxClass58`: a run of `process_pair_forest_checkpoint_with_runtime_v1`,
a physical root that is a Pool call whose direct CPIs are the run's logged System instructions, and the System-call row S
(`SysBodies26`, owner-adopted 23 November 2026), give the class `checkpoint` of AspisCheckpointClass58.lean and so the vault frame.

`LogCalls58 log body`: every direct CPI of the root's body is the instruction of one logged record of the run (the log-to-tree
occurrence link; the direction of the proposed `RuntimeCpi.children28` row that is needed here, not the equality of the lists).

`foreignOnly_of_log58`: from `LogCalls58`, the System builder rows, `SysBodies26 system body` (row S: a System call changes only the
accounts it names and makes no further calls) and success of every call, `ForeignOnly43 pool token body`: no call to the Pool or to
the Token program anywhere below the root.
`tx_class58_checkpoint`: the one-root checkpoint transaction `TxOf42 root (Preimage42 ...)` is in `TxClass58`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix58
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44 AspisRefine.BorrowFix48
  AspisRefine.BorrowFix49
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix43 AspisRefine.BorrowFix45 AspisRefine.BorrowFix47
open AspisRefine.BorrowFix50 AspisRefine.BorrowFix51 AspisRefine.BorrowFix26
open AspisRefine.Pool.VaultConfig Logged28
attribute [local instance] Classical.propDecidable

/-- Every direct CPI of `body` is the instruction of a record of `log`. -/
def LogCalls58 {R : Type} (log : List (CallRecord R)) (body : Execution21) : Prop :=
  ∀ (ix : solana_instruction.Instruction) infos sg b a s cb,
    Execution21.call ix infos sg b a s cb ∈ AspisRefine.Payment.directCalls22 body →
    ∃ entry ∈ log, AspisRefine.Pool.VaultConfig.instruction entry = ix

theorem foreignOnly_of_atoms58 (pool token : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction) (e : Execution21)
    (h : AtomsFrame26 ix e) : ForeignOnly43 pool token e := by
  induction e with
  | atom b a => trivial
  | seq x y ihx ihy => exact ⟨ihx h.1, ihy h.2.1⟩
  | call ix' infos sg b a s body => exact absurd h (by simp [AtomsFrame26])

theorem foreignOnly_of_log58 {R : Type} (pool token system : solana_pubkey.Pubkey)
    (create : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
    (transfer : AspisContracts.SdkInstructionBuilders.poolTransfer)
    (allocate : AspisContracts.SdkInstructionBuilders.poolAllocate)
    (assign : AspisContracts.SdkInstructionBuilders.poolAssign)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (poolNotSystem : pool ≠ system) (systemDifferent : system ≠ token)
    (log : List (CallRecord R)) (hsys : ∀ entry ∈ log, Sys4 (AspisRefine.Pool.VaultConfig.instruction entry))
    (body : Execution21) :
    LogCalls58 log body → SysBodies26 system body → AllCallsSucceeded body →
    ForeignOnly43 pool token body := by
  induction body with
  | atom b a => intro _ _ _; trivial
  | seq x y ihx ihy =>
    intro occ row ab
    refine ⟨ihx ?_ row.1 ab.1, ihy ?_ row.2 ab.2⟩
    · intro ix infos sg b a s cb hm
      exact occ ix infos sg b a s cb (by simp [AspisRefine.Payment.directCalls22, hm])
    · intro ix infos sg b a s cb hm
      exact occ ix infos sg b a s cb (by simp [AspisRefine.Payment.directCalls22, hm])
  | call ix infos sg b a s cb ih =>
    intro occ row ab
    obtain ⟨entry, member, hix⟩ := occ ix infos sg b a s cb (by simp [AspisRefine.Payment.directCalls22])
    obtain ⟨sys, sid, hs⟩ := AspisRefine.Pool.VaultConfig.sys4_program58 create transfer allocate assign ix
      (hix ▸ hsys entry member)
    have sEq : sys = system := Result.ok_injective (sid.symm.trans systemId)
    rw [sEq] at hs
    have succ : s = true := ab.1
    have frame := row hs succ
    exact ⟨by rw [hs]; exact fun h => poolNotSystem h.symm, by rw [hs]; exact systemDifferent,
      foreignOnly_of_atoms58 pool token ix cb frame.2.2⟩

theorem tx_class58_checkpoint {R : Type}
    (pool token system key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (create : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
    (transfer : AspisContracts.SdkInstructionBuilders.poolTransfer)
    (allocate : AspisContracts.SdkInstructionBuilders.poolAllocate)
    (assign : AspisContracts.SdkInstructionBuilders.poolAssign)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (poolNotSystem : pool ≠ system) (systemDifferent : system ≠ token) (poolToken : pool ≠ token)
    (inst : processor.PoolCpiRuntimeV1 R) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r out : R) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (run : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst pool accounts data rent r = .ok (answer,out))
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (body : Execution21)
    (isPool : ix.program_id = pool)
    (occurrence : ∀ log, pair_forest.process_pair_forest_checkpoint_with_runtime_v1 (logged inst) pool accounts data rent
        (r,[]) = .ok (answer,(out,log)) → LogCalls58 log body)
    (rowS : SysBodies26 system body) (succeeded : AllCallsSucceeded body)
    (writes : Writes6) (exec : Exec6)
    (trace : Raw6 writes exec (.call ix infos sg b a true body))
    (rules : ForeignRules44 token ix.program_id body)
    (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
    (nonceSystem : ∀ nk d, nonce = some (nk, d) → ((Execution21.call ix infos sg b a true body).pre nk).copied_owner = system) :
    TxClass58 pool token key initial
      (TxOf42 (.call ix infos sg b a true body) (Preimage42 (Execution21.call ix infos sg b a true body).pre fp prior nonce))
      (Rss42 token (.call ix infos sg b a true body)) := by
  obtain ⟨log, hlog, hsys⟩ := AspisRefine.Pool.VaultConfig.checkpoint_log_system58 inst pool accounts data rent r out answer run
  have hOnly := foreignOnly_of_log58 pool token system create transfer allocate assign systemId poolNotSystem
    systemDifferent log hsys body (occurrence log hlog) rowS succeeded
  refine TxClass58.checkpoint system rfl rfl ?_ rfl
    (preprocess42 system systemId _ fp prior nonce nonceSystem) systemDifferent poolToken ?_ ?_ ?_ ?_ writes exec ?_ ?_
  · exact Thread21.cons _ [] _ _ rfl (Thread21.nil _)
  · intro e he
    simp only [TxOf42, List.mem_singleton] at he
    subst he
    exact ⟨rfl, succeeded⟩
  · intro r' hr
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    exact ⟨ix, infos, sg, b, a, true, body, rfl⟩
  · intro r' hr ix' infos' sg' b' a' s' body' h
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h1; exact isPool
  · intro r' hr ix' infos' sg' b' a' s' body' h
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h7; exact hOnly
  · intro r' hr
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    exact trace
  · intro r' hr ix' infos' sg' b' a' s' body' h
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h1 h7; exact rules

#print axioms foreignOnly_of_atoms58
#print axioms foreignOnly_of_log58
#print axioms tx_class58_checkpoint
end AspisRefine.BorrowFix58
end
