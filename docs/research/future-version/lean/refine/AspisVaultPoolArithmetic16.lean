import AspisVaultNoTransferSource16
import AspisVaultNonPoolAccounting16

/-! Round-16 primitive arithmetic, using the same unsigned/signed functions as
Faithful31.fold. SPL amountEffect3 is specialized at successful actual runtime
boundaries; the raw InitializeAccount3 and readonly frames are projections of
the adopted full SPL/runtime semantics, not balance assumptions. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Hybrid16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 Trace6 AspisRefine.Pool.VaultConfig
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
attribute [local instance] Classical.propDecidable

def unsignedExec16 (u : InvocationPostState) (infos : Slice solana_account_info.AccountInfo) : Exec6 :=
  fun ix b => if solana_program.program.invoke ix infos = .ok (.Ok ()) then some (u ix infos b) else none

def signedExec16 (s : SignedInvocationPostState) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) : Exec6 :=
  fun ix b => if solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) then some (s ix infos seeds b) else none

end AspisRefine.Pool.VaultCons.Hybrid16
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.Faithful31
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Split11

/-- Full adopted SPL amount row at the actual successful invoke boundary.
Its content is exactly amountEffect3, with no source shape or fold equation. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.poolArithmetic16 (token : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  (∀ infos, AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (unsignedExec16 u infos) token) ∧
  (∀ infos seeds, AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (signedExec16 s infos seeds) token)

/-- Existing initialized accounts cannot be reinitialized by opcode 18.
Rejected CPI has no effective owner/data mutation. No amount equation occurs. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.existingInit16 (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  ∀ token mint pda initial, Initial11 token mint pda initial →
  ∀ ix b key, ix.program_id = token → ix.data.slice.val.head? = some (18#u8) →
    Live11 (b key) → custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
    (∀ infos, systemConfig5 (u ix infos b key) = systemConfig5 (b key)) ∧
    (∀ infos seeds, systemConfig5 (s ix infos seeds b key) = systemConfig5 (b key))

/-- Validator writable privilege frame, including rejected calls. -/
def _root_.AspisContracts.RuntimeCpi.readonly16 (v : InvocationPostState) : Prop :=
  ∀ ix infos b key, ¬ instructionWritable ix key → v ix infos b key = b key

end AspisX2
namespace AspisRefine.Pool.VaultCons.Hybrid16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 Trace6 AspisRefine.Pool.VaultConfig
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
attribute [local instance] Classical.propDecidable

abbrev PoolArithmetic16 := AspisContracts.SPL_LEGACY_EXEC21.poolArithmetic16
abbrev ExistingInit16 := AspisContracts.SPL_LEGACY_EXEC21.existingInit16
abbrev Readonly16 := AspisContracts.RuntimeCpi.readonly16

/-- The primitive instruction is literally the source log record's instruction. -/
theorem call_rawEffect16 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
    (token key : solana_pubkey.Pubkey) (arithmetic : PoolArithmetic16 token u s)
    (c : CallRecord R) (b : PhysicalAccountState)
    (program : (instruction c).program_id = token) (domain : NonNative3 token (b key))
    (success : System5.success c) (ancestors : List solana_pubkey.Pubkey) :
    ∃ op, instructionOp3 (instruction c,ancestors) = some op ∧
      RawEffect3 op key (b key) (poolEffect u s b c key) := by
  cases c with
  | invoke r a ix infos result =>
    apply arithmetic.1 infos (ix,ancestors) b _ key program domain
    change solana_program.program.invoke ix infos = .ok (.Ok ()) at success
    simp only [unsignedExec16,success,ite_true]
    rfl
  | invoke_signed r a ix infos seeds result =>
    apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
    change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
    simp only [signedExec16,success,ite_true]
    rfl
  | invoke_copy_v1 r a ix infos index result =>
    apply arithmetic.1 infos (ix,ancestors) b _ key program domain
    change solana_program.program.invoke ix infos = .ok (.Ok ()) at success
    simp only [unsignedExec16,success,ite_true]
    rfl
  | invoke_copy_two_v1 r a ix infos first second result =>
    apply arithmetic.1 infos (ix,ancestors) b _ key program domain
    change solana_program.program.invoke ix infos = .ok (.Ok ()) at success
    simp only [unsignedExec16,success,ite_true]
    rfl
  | invoke_signed_copy_v1 r a ix infos seeds index result =>
    apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
    change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
    simp only [signedExec16,success,ite_true]
    rfl
  | invoke_signed_copy_owner_and_account_v1 r a ix infos seeds oi ai result =>
    apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
    change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
    simp only [signedExec16,success,ite_true]
    rfl
  | invoke_signed_copy_two_v1 r a ix infos seeds first second result =>
    apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
    change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
    simp only [signedExec16,success,ite_true]
    rfl

/-- Only the existing two source-allowed Token tags can occur. The decoder's
successful result at tag 12 is a transfer; tag 18 is unchanged. -/
theorem allowed_op16 (r : Receipt1) (op : AmountOp3)
    (tag : r.1.data.slice.val.head? = some (12#u8) ∨
      r.1.data.slice.val.head? = some (18#u8))
    (decoded : instructionOp3 r = some op) :
    (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged := by
  rcases tag with tag | tag
  · simp only [instructionOp3,decodedFlow1,fallbackOp3,tag] at decoded
    simp at decoded
    split_ifs at decoded <;>
      cases hs : metaKey1 r.1 0 <;> cases hd : metaKey1 r.1 2 <;>
      simp [hs,hd] at decoded
    all_goals first
      | (subst op; exact Or.inl ⟨_,_,_,rfl⟩)
      | contradiction
  · have same : instructionOp3 r = some .unchanged := by
      simp [instructionOp3,decodedFlow1,fallbackOp3,tag]
    exact Or.inr (Option.some.inj (decoded.symm.trans same))

/-- No unplanned numeric debit/credit remains in a Pool transfer occurrence.
The existing prefix-corrected D/W terms use the actual encoded instruction. -/
theorem pool_ledger16 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
    (op : AmountOp3) (b a : account_write.AccountCopyV1)
    (program : r.1.program_id = token) (ancestry : pool ∈ r.2)
    (decoded : instructionOp3 r = some op)
    (allowed : (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged)
    (raw : RawEffect3 op key b a) :
    ledgerValue3 a + (contribution4 pool token key r).2.1 =
      ledgerValue3 b + (contribution4 pool token key r).1 ∧
    (contribution4 pool token key r).2.2 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
  have accounting := movement_accounting4 pool token key r op program decoded
  have equation := effect_ledger3 op key b a raw
  have zero : (contribution4 pool token key r).2.2 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
    rcases allowed with ⟨src,dst,n,rfl⟩ | rfl <;>
      simp [contribution4,decodedFlow4,decoded,program,ancestry,unmatchedDebit4] <;>
      split_ifs <;> simp_all
  exact ⟨by omega,zero⟩

/-- No-transfer source helper on the SAME fold primitive. Ownership and all
bytes are retained; this is stronger than erasing the amount bytes. -/
theorem noTransfer_step16 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (init : ExistingInit16 u s) (builders : SystemBuilders12)
    (token mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial)
    (b : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial)
    (live : Live11 (b key)) (c : CallRecord R) (shape : NoTransferIx16 (instruction c)) :
    systemConfig5 (poolEffect u s b c key) = systemConfig5 (b key) := by
  have owner : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
  have step (ix : solana_instruction.Instruction) (good : NoTransferIx16 ix) :
      (∀ infos, systemConfig5 (u ix infos b key) = systemConfig5 (b key)) ∧
      (∀ infos seeds, systemConfig5 (s ix infos seeds b key) = systemConfig5 (b key)) := by
    by_cases isToken : ix.program_id = token
    · rcases good with system | tag
      · obtain ⟨a,b,c,d,e,f,g,h⟩ := builders
        exact False.elim (system_built_not_token a b c d e f g h ix system token initialization.2.1 isToken)
      · exact init token mint pda initial initialization ix b key isToken tag live entry
    · obtain ⟨up,sp⟩ := foreign token ix b key owner isToken
      exact ⟨up,sp⟩
  cases c <;> first | exact (step _ shape).1 _ | exact (step _ shape).2 _ _

#print axioms call_rawEffect16
#print axioms allowed_op16
#print axioms pool_ledger16
#print axioms noTransfer_step16
end AspisRefine.Pool.VaultCons.Hybrid16
end
