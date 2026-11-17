# STATE round 10 — exact compiler output

Status: target not yet established. RuntimeAtomic6 is UNADOPTED, unused. poolSystemFundingOwner10 is a NEW UNADOPTED proposal, not assumed.

Attempt: `STATE1-r10-funding-gap-02`.

```text
def AspisContracts.RuntimeCpi.poolSystemFundingOwner10 : {R : Type} →
  (call : AspisRefine.Pool.Logged28.CallRecord R) → (before : AspisX2.PhysicalAccountState) → Prop :=
fun {R} call before =>
  ∀ (system payer target : solana_pubkey.Pubkey) (config : Bool),
    AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system →
      AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config Bool.true →
        AspisRefine.Pool.VaultConfig.System5.success call → (before payer).copied_owner = system
@AspisRefine.State.SystemFundingGap10.joint_satisfier : ∀ {R : Type} (call : AspisRefine.Pool.Logged28.CallRecord R)
  (system : solana_pubkey.Pubkey) (template : AspisX2.account_write.AccountCopyV1)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system),
  AspisContracts.RuntimeCpi.poolSystem AspisRefine.Pool.Faithful31.identityUnsigned
      AspisRefine.Pool.Faithful31.identitySigned ∧
    AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call
      (AspisRefine.State.SystemFundingGap10.systemOwnedState10 system template)
@AspisRefine.State.SystemFundingGap10.funding_owner_violator : ∀ {R : Type}
  (call : AspisRefine.Pool.Logged28.CallRecord R) (before : AspisX2.PhysicalAccountState)
  (system payer target : solana_pubkey.Pubkey) (config : Bool)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config Bool.true)
  (ok : AspisRefine.Pool.VaultConfig.System5.success call) (foreignOwner : (before payer).copied_owner ≠ system),
  ¬AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before
@AspisRefine.State.SystemFundingGap10.adopted_projection_countermodel : ∀ {R : Type}
  (call : AspisRefine.Pool.Logged28.CallRecord R) (before : AspisX2.PhysicalAccountState)
  (system payer target : solana_pubkey.Pubkey) (config : Bool)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config Bool.true)
  (ok : AspisRefine.Pool.VaultConfig.System5.success call) (foreignOwner : (before payer).copied_owner ≠ system),
  AspisContracts.RuntimeCpi.poolSystem AspisRefine.Pool.Faithful31.identityUnsigned
      AspisRefine.Pool.Faithful31.identitySigned ∧
    AspisX2.systemFields5 system payer target config Bool.true before before ∧
      ¬AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before
'AspisContracts.RuntimeCpi.poolSystemFundingOwner10' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
'AspisRefine.State.SystemFundingGap10.joint_satisfier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
'AspisRefine.State.SystemFundingGap10.funding_owner_violator' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
'AspisRefine.State.SystemFundingGap10.adopted_projection_countermodel' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
```
