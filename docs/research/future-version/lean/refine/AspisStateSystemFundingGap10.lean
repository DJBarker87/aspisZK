import contracts.RuntimeCpi_poolSystem

/-! Status: target not yet established.
STATE round 10 stop condition: the adopted System5 projection has no funding
owner requirement. The additional occurrence-local clause below is UNADOPTED.
It is not installed as an axiom or used to prove marker preservation.

`call` and `before` must denote one actual invocation and its physical
predecessor state. In particular, this proposal does not quantify the stateless
emitted invoke's success over all arbitrary physical states. The occurrence
linkage would have to be supplied by the runtime realiser before adoption.
The existing builder classification covers Transfer, CreateAccount and
CreateAccountWithSeed exactly when its debit flag is true. No signing-key,
PDA, amount arithmetic, failure-frame or source-refinement claim is added.
-/
noncomputable section
namespace AspisRefine.State.SystemFundingGap10
open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.VaultConfig

/-- UNADOPTED missing clause, on the actual call's predecessor state.
Successful System funding requires the funding account to be System-owned.
Reuse System5's instruction provenance and all seven invocation forms. -/
def _root_.AspisContracts.RuntimeCpi.poolSystemFundingOwner10 {R : Type}
    (call : CallRecord R) (before : PhysicalAccountState) : Prop :=
  ∀ system payer target config,
    solana_sdk_ids.system_program.id = .ok system →
    systemCall5 (instruction call) payer target config true →
    System5.success call →
    (before payer).copied_owner = system

/-- A concrete physical-state interpretation for joint satisfiability only.
This does not claim that an arbitrary real Pool state has System owners. -/
def systemOwnedState10 (system : solana_pubkey.Pubkey)
    (template : account_write.AccountCopyV1) : PhysicalAccountState :=
  fun _ => { template with copied_owner := system }

/-- The adopted field projection and the missing local clause are jointly
satisfiable, including for a supplied actual successful funding occurrence.
No successful invoke is invented, and no deployed semantics is discharged. -/
theorem joint_satisfier {R : Type} (call : CallRecord R)
    (system : solana_pubkey.Pubkey) (template : account_write.AccountCopyV1)
    (systemId : solana_sdk_ids.system_program.id = .ok system) :
    AspisContracts.RuntimeCpi.poolSystem identityUnsigned identitySigned ∧
    AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call
      (systemOwnedState10 system template) := by
  refine ⟨System5.satisfier, ?_⟩
  intro other payer target config otherId _ _
  have same : system = other := Result.ok_injective (systemId.symm.trans otherId)
  exact same

/-- Any supplied successful funding occurrence whose predecessor payer is
not System-owned violates exactly the proposed missing clause. This is a
boundary counterinterpretation, not an emitted marker-mutation witness. -/
theorem funding_owner_violator {R : Type} (call : CallRecord R)
    (before : PhysicalAccountState) (system payer target : solana_pubkey.Pubkey)
    (config : Bool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (built : systemCall5 (instruction call) payer target config true)
    (ok : System5.success call)
    (foreignOwner : (before payer).copied_owner ≠ system) :
    ¬ AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before := by
  intro row
  exact foreignOwner (row system payer target config systemId built ok)

/-- The unchanged adopted row admits identity effects and the full local
System5 footprint even at this non-System-owned payer. Consequently neither
the adopted row nor its field projection supplies the missing requirement.
The actual opaque builder/invoke success observations remain explicit. -/
theorem adopted_projection_countermodel {R : Type} (call : CallRecord R)
    (before : PhysicalAccountState) (system payer target : solana_pubkey.Pubkey)
    (config : Bool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (built : systemCall5 (instruction call) payer target config true)
    (ok : System5.success call)
    (foreignOwner : (before payer).copied_owner ≠ system) :
    AspisContracts.RuntimeCpi.poolSystem identityUnsigned identitySigned ∧
    systemFields5 system payer target config true before before ∧
    ¬ AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before := by
  refine ⟨System5.satisfier, ?_,
    funding_owner_violator call before system payer target config systemId built ok foreignOwner⟩
  exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, Or.inl rfl, fun _ _ => rfl⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#print AspisContracts.RuntimeCpi.poolSystemFundingOwner10
#check @joint_satisfier
#check @funding_owner_violator
#check @adopted_projection_countermodel
#print axioms AspisContracts.RuntimeCpi.poolSystemFundingOwner10
#print axioms joint_satisfier
#print axioms funding_owner_violator
#print axioms adopted_projection_countermodel
end AspisRefine.State.SystemFundingGap10
end
