import AspisVaultPoolEffects12
import AspisVaultPoolSource12
import AspisVaultNoAdministrativeCpi
import AspisStateRuntime6 -- unchanged row; contracts/RuntimeFaithfulPool6.lean facade

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Handlers12
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 Primitive3 Split11

/-- Existing SDK-builder rows, factored for readability. No account-state or
preservation assertion is included. These are the unchanged round-1 rows. -/
def SystemBuilders12 : Prop :=
  AspisContracts.SdkInstructionBuilders.poolCreateAccount ∧
  AspisContracts.SdkInstructionBuilders.poolTransfer ∧
  AspisContracts.SdkInstructionBuilders.poolAllocate ∧
  AspisContracts.SdkInstructionBuilders.poolAssign ∧
  AspisContracts.SdkInstructionBuilders.poolCreateAccountWithSeed ∧
  AspisContracts.SdkInstructionBuilders.poolAllocateWithSeed ∧
  AspisContracts.SdkInstructionBuilders.poolAssignWithSeed ∧
  AspisContracts.SdkConstant.poolSystemTokenDistinct

theorem raw_split12 (before after : account_write.AccountCopyV1)
    (size : 72 ≤ before.copied_data.deref.val.length)
    (raw : transferBytes4 before after) :
    custodyConfigurationBytes after = custodyConfigurationBytes before ∧
    stateByte11 after = stateByte11 before := by
  have nextSize : 72 ≤ after.copied_data.deref.val.length := by
    rcases raw.2 with same | ⟨amount,len,packed⟩
    · rw [same]; exact size
    · rw [packed]
      simp only [replaceAmount,List.length_append,List.length_take,List.length_drop,len]
      omega
  exact configuration_split12 before after size nextSize (Token4.bytes_configuration before after size raw)

theorem same_data_split12 (before after : account_write.AccountCopyV1)
    (raw : systemConfig5 after = systemConfig5 before) :
    custodyConfigurationBytes after = custodyConfigurationBytes before ∧
    stateByte11 after = stateByte11 before := by
  have owner : after.copied_owner = before.copied_owner := congrArg Prod.fst raw
  have bytes : after.copied_data = before.copied_data := congrArg Prod.snd raw
  constructor
  · unfold custodyConfigurationBytes
    rw [bytes,owner]
  · unfold stateByte11
    rw [bytes]

/-- Symbolic primitive result. Source provenance is supplied by the three
handler shape theorems, not a top-level assumption of the requested equality. -/
theorem pool_step12 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (builders : SystemBuilders12)
    (token mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial)
    (before : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (entry : custodyConfigurationBytes (before key) = custodyConfigurationBytes initial)
    (live : Live11 (before key)) (c : CallRecord R) (safe : SafeIx (instruction c)) :
    custodyConfigurationBytes (poolEffect u s before c key) = custodyConfigurationBytes (before key) ∧
    stateByte11 (poolEffect u s before c key) = stateByte11 (before key) := by
  have own : (before key).copied_owner = token :=
    (congrArg Prod.fst entry).trans initialization.1
  have step (ix : solana_instruction.Instruction) (good : SafeIx ix) :
      (∀ infos, custodyConfigurationBytes (u ix infos before key) = custodyConfigurationBytes (before key) ∧
        stateByte11 (u ix infos before key) = stateByte11 (before key)) ∧
      (∀ infos seeds, custodyConfigurationBytes (s ix infos seeds before key) = custodyConfigurationBytes (before key) ∧
        stateByte11 (s ix infos seeds before key) = stateByte11 (before key)) := by
    by_cases isToken : ix.program_id = token
    · rcases good with system | ⟨tag,tail,bytes,tagEq⟩
      · obtain ⟨a,b,d,e,f,g,h,j⟩ := builders
        exact False.elim (system_built_not_token a b d e f g h j ix system token initialization.2.1 isToken)
      · have tags : ix.data.val.head? = some (12#u8) ∨ ix.data.val.head? = some (18#u8) := by
          rw [bytes]; rcases tagEq with rfl | rfl <;> simp
        obtain ⟨size,up,sp⟩ := spl token mint pda initial initialization ix before key isToken tags live entry
        exact ⟨fun infos => raw_split12 _ _ size (up infos),
          fun infos seeds => raw_split12 _ _ size (sp infos seeds)⟩
    · obtain ⟨up,sp⟩ := foreign token ix before key own isToken
      exact ⟨fun infos => same_data_split12 _ _ (up infos),
        fun infos seeds => same_data_split12 _ _ (sp infos seeds)⟩
  cases c <;> first | exact (step _ safe).1 _ | exact (step _ safe).2 _ _

/-- Round 8's ordered CPI/WRITE pattern generalized to the other handlers.
The WRITE key exclusion is source-derived at the root theorem below. -/
theorem fold_split12 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (builders : SystemBuilders12)
    (token mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial)
    (before : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (entry : custodyConfigurationBytes (before key) = custodyConfigurationBytes initial)
    (live : Live11 (before key)) (log : List (Entry R))
    (shape : GoodEntries12 log)
    (excluded : ∀ a start stop bytes answer, Entry.WRITE a start stop bytes answer ∈ log → a.key ≠ key) :
    custodyConfigurationBytes (fold u s v w before log key) = custodyConfigurationBytes initial ∧
    stateByte11 (fold u s v w before log key) = stateByte11 (before key) := by
  induction log generalizing before with
  | nil => exact ⟨entry,rfl⟩
  | cons e rest ih =>
    have one := shape e List.mem_cons_self
    have tail : GoodEntries12 rest := fun x hx => shape x (List.mem_cons_of_mem _ hx)
    have ex : ∀ a start stop bytes answer, Entry.WRITE a start stop bytes answer ∈ rest → a.key ≠ key :=
      fun a lo hi b ans mem => excluded a lo hi b ans (List.mem_cons_of_mem _ mem)
    have step : custodyConfigurationBytes (effect u s v w before e key) = custodyConfigurationBytes (before key) ∧
        stateByte11 (effect u s v w before e key) = stateByte11 (before key) := by
      cases e with
      | pool c => exact pool_step12 u s spl foreign builders token mint pda initial initialization before key entry live c one
      | verifier c => exact False.elim one
      | WRITE a lo hi bytes answer =>
        have same := writeFrame a lo hi bytes before key (excluded a lo hi bytes answer List.mem_cons_self)
        change custodyConfigurationBytes (w a lo hi bytes before key) = _ ∧ stateByte11 (w a lo hi bytes before key) = _
        rw [same]; exact ⟨rfl,rfl⟩
    have nextLive : Live11 (effect u s v w before e key) := by
      unfold Live11 at *
      rw [step.2]
      exact live
    have next := ih (effect u s v w before e) (step.1.trans entry) nextLive tail ex
    exact ⟨next.1,next.2.trans step.2⟩

#print axioms raw_split12
#print axioms same_data_split12
#print axioms pool_step12
#print axioms fold_split12
end AspisRefine.Pool.VaultConfig.Handlers12
end
