import AspisVaultPoolAccounting16

/-! Round 16 endpoint specialization. ComputedRoot16 stores only emitted
source equations and the unchanged named endpoint contracts, never a balance
or preservation conclusion. EntryOwner remains NAMED PENDING. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Hybrid16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultConfig
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
open AspisRefine.State.Log5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

inductive ComputedRoot16 (pool : solana_pubkey.Pubkey) (root : Execution21)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1)) : Prop where
  | terminal (slot : U64) (rent : solana_rent.Rent) (runtime after : processor.SolanaPoolCpiRuntimeV1)
      (runtimeFaithful31 : AspisContracts.RuntimeFaithful31 solana pool accounts data slot rent runtime u s v w root)
      (computed : run solana pool accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
      ComputedRoot16 pool root u s v w accounts data out
  | handler (kind : Write6.HandlerKind) (other : kind ≠ .terminal)
      (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 pool accounts data u s v w root)
      (computed : processTrace5 pool accounts data [] = .ok (.Ok (),out))
      (source : Write6.SourceLog solana pool accounts kind out) :
      ComputedRoot16 pool root u s v w accounts data out

theorem computed_source16
    (pool : solana_pubkey.Pubkey) (root : Execution21)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (signedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
    (evidence : ComputedRoot16 pool root u s v w accounts data out)
    (success : root.RootSuccess) :
    (∃ kind, Write6.SourceLog solana pool accounts kind out) ∧ GoodEntries16 out ∧
      root.post = fold u s v w root.pre out := by
  cases evidence with
  | terminal slot rent runtime after faithful computed =>
    exact ⟨⟨.terminal,.terminal data slot rent runtime after out computed⟩,
      terminal_shape16 metas signedCopy pool accounts data slot rent runtime after out computed,
      faithful success after out computed⟩
  | handler kind other faithful computed source =>
    refine ⟨⟨kind,source⟩,?_,faithful success out computed⟩
    cases source with
    | «initialize» d rent r after log h => exact initialize_shape16 solana _ _ _ _ _ _ _ h
    | checkpoint d rent r after log h => exact checkpoint_shape16 solana _ _ _ _ _ _ _ h
    | deposit d rent r after log h => exact deposit_shape16 unsignedCopy _ _ _ _ _ _ _ h
    | terminal => exact False.elim (other rfl)

/-- (A): the root's D/W equation follows from the adopted endpoint and its
actual computed source log. All WRITE exclusions are proved from source;
primitive custody/liveness and amount states are threaded by the fold proof.
No raw child translation or RuntimeCpiExact13 is an input. -/
theorem pool_root_accounting16
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (arithmetic : PoolArithmetic16 token u s) (init : ExistingInit16 u s)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (readonly : Readonly16 v) (builders : SystemBuilders12)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (signedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
    (root : Execution21) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (initialization : Initial11 token mint pda initial)
    (entry : custodyConfigurationBytes (root.pre key) = custodyConfigurationBytes initial)
    (live : Live11 (root.pre key))
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
    (entryOwner : Primitive3.EntryOwner accounts root)
    (computed : ComputedRoot16 pool root u s v w accounts data out)
    (success : root.RootSuccess)
    (domain : PoolDomain16 u s v w token key root.pre out) :
    ledgerValue3 (root.post key) + debits16 pool token key (computedReceipts16 pool out) =
      ledgerValue3 (root.pre key) + deposits16 pool token key (computedReceipts16 pool out) ∧
    credits16 pool token key (computedReceipts16 pool out) = 0 := by
  obtain ⟨⟨kind,source⟩,shape,endpoint⟩ := computed_source16 pool root u s v w accounts data out
    metas signedCopy unsignedCopy computed success
  have excluded a lo hi bytes ans (mem : Entry.WRITE a lo hi bytes ans ∈ out) : a.key ≠ key :=
    Write6.every_write_ne_vault eqRow solana pool system token key accounts kind out systemId source root entryOwner
      ((congrArg Prod.fst entry).trans initialization.1) poolDistinct systemDistinct a lo hi bytes ans mem
  have result := pool_fold_accounting16 u s v w pool token mint pda key arithmetic init spl foreign writeFrame readonly
    builders initial initialization root.pre out entry live shape domain excluded
  rw [endpoint]
  exact result.2.2

#print axioms computed_source16
#print axioms pool_root_accounting16
end AspisRefine.Pool.VaultCons.Hybrid16
end
