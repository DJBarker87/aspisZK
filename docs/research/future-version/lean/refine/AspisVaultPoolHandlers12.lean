import AspisVaultPoolFold12

/-! Pool AS8I (existing selected vault after initialization), AS8C and AS8D.
This is a successful-root refinement. EntryOwner and RuntimeAtomic6 remain
named and pending; no whole-transaction composition, conservation or physical
deployment observation is established. RuntimeFaithfulPool6 is the other
lead's unchanged definition, cited through contracts/RuntimeFaithfulPool6.lean.
-/
noncomputable section
namespace AspisRefine.Pool.VaultConfig.Handlers12
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 Primitive3 Split11
open AspisRefine.State.Log5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- One root theorem for exactly the three requested source handlers. The
source constructor contains the actual handler computation, not a claim about
its effects. `computed` ties that SAME log to the processor endpoint row.

The freeze conclusion is stronger than the required "unchanged unless a
mint-authorised Freeze/Thaw": these Pool handlers issue neither opcode, and
their state byte is unchanged even when the matching mint has an authority.
Initial11/Live11 concern an EXISTING selected vault; newly creating a vault is
round 1's initialization obligation, not a preservation claim here. -/
theorem handler_custody_freeze12
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (builders : SystemBuilders12)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program system token mint pda key : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (root : Execution21) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial)
    (entry : custodyConfigurationBytes (root.pre key) = custodyConfigurationBytes initial)
    (live : Live11 (root.pre key))
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (poolDistinct : program ≠ token) (systemDistinct : system ≠ token)
    (entryOwner : EntryOwner accounts root)
    (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 program accounts data u s v w root)
    (rootSuccess : root.RootSuccess)
    (kind : Write6.HandlerKind) (otherHandlers : kind ≠ .terminal)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (computed : processTrace5 program accounts data [] = .ok (.Ok (),out))
    (source : Write6.SourceLog solana program accounts kind out) :
    custodyConfigurationBytes (root.post key) = custodyConfigurationBytes (root.pre key) ∧
    stateByte11 (root.post key) = stateByte11 (root.pre key) := by
  have shape : GoodEntries12 out := by
    cases source with
    | «initialize» d rent r after log h => exact initialize_shape12 solana program accounts d rent r after _ h
    | checkpoint d rent r after log h => exact checkpoint_shape12 solana program accounts d rent r after _ h
    | deposit d rent r after log h => exact deposit_shape12 solana program accounts d rent r after _ h
    | terminal => exact False.elim (otherHandlers rfl)
  have excluded a start stop bytes answer
      (member : Entry.WRITE a start stop bytes answer ∈ out) : a.key ≠ key :=
    Write6.every_write_ne_vault eqRow solana program system token key accounts kind out systemId source
      root entryOwner ((congrArg Prod.fst entry).trans initialization.1) poolDistinct systemDistinct a start stop bytes answer member
  have result := fold_split12 u s v w spl foreign writeFrame builders token mint pda initial
    initialization root.pre key entry live out shape excluded
  have endpoint := congrFun (runtimeFaithfulPool6 rootSuccess out computed) key
  rw [endpoint]
  exact ⟨result.1.trans entry.symm,result.2⟩

/-- Separately conditional rollback, with the named pending RuntimeAtomic6.
No failed-root physical-post=pre assertion is inferred from successful rows. -/
theorem failed_custody_freeze12 (transaction : Transaction21)
    (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
    (failed : transaction.committed = false) (key : solana_pubkey.Pubkey) :
    custodyConfigurationBytes (transaction.after key) = custodyConfigurationBytes (transaction.before key) ∧
    stateByte11 (transaction.after key) = stateByte11 (transaction.before key) := by
  rw [AspisRefine.State.Runtime6.failed_transaction_unchanged transaction runtimeAtomic6 failed key]
  exact ⟨rfl,rfl⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @handler_custody_freeze12
#check @failed_custody_freeze12
#print axioms handler_custody_freeze12
#print axioms failed_custody_freeze12
end AspisRefine.Pool.VaultConfig.Handlers12
end
