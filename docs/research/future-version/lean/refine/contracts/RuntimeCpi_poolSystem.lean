import AspisVaultPrimitive3
import AspisVaultCallSafety
import contracts.RuntimeFaithful31

/-! Round 5. ADOPTED RuntimeCpi row, quoted verbatim from
research:ASPIS-TRUST-ROWS-20261112.md:103:
- RuntimeCpi. Realiser: the validator, not the SDK (solana-cpi 2.2.1 lib.rs:300-326 only calls sol_invoke_signed_rust; the account refresh is solana-program-runtime cpi.rs:1234). Contract after a successful invoke/invoke_signed: for each account passed in account_infos that is writable and not executable, lamports, owner, data length and data bytes equal the callee's post-state; key, is_signer, is_writable, executable and rent_epoch are unchanged; read-only accounts are untouched. The callee's semantics (System create_account/assign/allocate/transfer and seeded forms, SPL Token instructions) are part of the row and are checkable against no SDK crate: they rest on the program versions deployed on the cluster, recorded in the manifest. The CPI read-back boundary (R2F) copies exactly the refreshed fields (owner, lamports, data).

Only the successful System field-footprint projection is specified here.
The new account's data/owner and the create payer's lamports can change;
allocate/assign do not move lamports; transfer changes only addressed lamports.
A successful config-changing System operation requires a System-owned target;
assign to the existing owner can succeed without a change. Thus the disjunction
below retains that no-op case even for a non-System-owned target. No new owner
adoption, instruction decoder, deployed-image linkage, balance arithmetic,
all-WRITE source facts, fold induction or conservation is established here.
-/
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std

/-- Exact emitted builder provenance and addressed keys. Both seeded and
unseeded forms used by the Pool are covered. A false config flag is transfer;
a false debit flag is allocate/assign. No writable metas are guessed. -/
inductive systemCall5 (ix : solana_instruction.Instruction) :
    solana_pubkey.Pubkey → solana_pubkey.Pubkey → Bool → Bool → Prop where
  | create (payer target owner : solana_pubkey.Pubkey) (amount space : U64)
      (builder : solana_system_interface.instruction.create_account payer target amount space owner = .ok ix) :
      systemCall5 ix payer target true true
  | allocate (target : solana_pubkey.Pubkey) (space : U64)
      (builder : solana_system_interface.instruction.allocate target space = .ok ix) :
      systemCall5 ix target target true false
  | assign (target owner : solana_pubkey.Pubkey)
      (builder : solana_system_interface.instruction.assign target owner = .ok ix) :
      systemCall5 ix target target true false
  | createSeed (payer target base owner : solana_pubkey.Pubkey) (seed : Str) (amount space : U64)
      (builder : solana_system_interface.instruction.create_account_with_seed payer target base seed amount space owner = .ok ix) :
      systemCall5 ix payer target true true
  | allocateSeed (target base owner : solana_pubkey.Pubkey) (seed : Str) (space : U64)
      (builder : solana_system_interface.instruction.allocate_with_seed target base seed space owner = .ok ix) :
      systemCall5 ix target target true false
  | assignSeed (target base owner : solana_pubkey.Pubkey) (seed : Str)
      (builder : solana_system_interface.instruction.assign_with_seed target base seed owner = .ok ix) :
      systemCall5 ix target target true false
  | transfer (payer target : solana_pubkey.Pubkey) (amount : U64)
      (builder : solana_system_interface.instruction.transfer payer target amount = .ok ix) :
      systemCall5 ix payer target false true

/-- Configuration is full data and owner; lamports are deliberately separate. -/
def systemConfig5 (a : account_write.AccountCopyV1) := (a.copied_owner, a.copied_data)

/-- Callee field effects, not a stored vault-invariant conclusion. Unaddressed
accounts are completely unchanged. Config changes require both the config
operation and its System-owned addressed target. The no-op assign is retained.
The amount and new data contents are intentionally unspecified. -/
def systemFields5 (system payer target : solana_pubkey.Pubkey) (config debit : Bool)
    (before after : PhysicalAccountState) : Prop :=
  (∀ key, key ≠ target → key ≠ payer → after key = before key) ∧
  (∀ key, config = false ∨ key ≠ target →
    systemConfig5 (after key) = systemConfig5 (before key)) ∧
  (systemConfig5 (after target) = systemConfig5 (before target) ∨
    (before target).copied_owner = system) ∧
  (∀ key, debit = false ∨ (key ≠ payer ∧ key ≠ target) →
    (after key).copied_lamports = (before key).copied_lamports)

/-- The SAME unsigned and signed functions supplied to Faithful31.fold.
Builder success identifies the instruction; actual invoke success selects the
adopted row's successful domain, including for copy wrappers. -/
def _root_.AspisContracts.RuntimeCpi.poolSystem
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState) : Prop :=
  (∀ ix infos before system payer target config debit,
    solana_sdk_ids.system_program.id = .ok system →
    systemCall5 ix payer target config debit →
    solana_program.program.invoke ix infos = .ok (.Ok ()) →
    systemFields5 system payer target config debit before (unsigned ix infos before)) ∧
  (∀ ix infos seeds before system payer target config debit,
    solana_sdk_ids.system_program.id = .ok system →
    systemCall5 ix payer target config debit →
    solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) →
    systemFields5 system payer target config debit before (signed ix infos seeds before))

end AspisX2
namespace AspisRefine.Pool.VaultConfig.System5
open Aeneas Aeneas.Std AspisX2 Logged28 Faithful31 Primitive3

/-- Underlying successful runtime invocation for every one of the seven forms.
Wrapper result alone is not silently converted to opaque invoke success. -/
def success {R : Type} : CallRecord R → Prop
  | .invoke _ _ ix infos _ | .invoke_copy_v1 _ _ ix infos _ _ |
    .invoke_copy_two_v1 _ _ ix infos _ _ _ =>
      solana_program.program.invoke ix infos = .ok (.Ok ())
  | .invoke_signed _ _ ix infos seeds _ | .invoke_signed_copy_v1 _ _ ix infos seeds _ _ |
    .invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ |
    .invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ =>
      solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ())

/-- For any occurrence, hence every selected occurrence in a handler's log,
prove the complete addressed field footprint on the actual fold primitive.
Source success-to-runtime linkage is the existing RuntimeCpi boundary. -/
theorem occurrence_fields {R : Type}
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (row : AspisContracts.RuntimeCpi.poolSystem unsigned signed)
    (call : CallRecord R) (before : PhysicalAccountState)
    (system payer target : solana_pubkey.Pubkey) (config debit : Bool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (built : systemCall5 (instruction call) payer target config debit)
    (ok : success call) :
    systemFields5 system payer target config debit before
      (poolEffect unsigned signed before call) := by
  cases call <;> first
    | exact row.1 _ _ _ _ _ _ _ _ systemId built ok
    | exact row.2 _ _ _ _ _ _ _ _ _ systemId built ok

/-- A token-owned vault has a non-System owner. Even if its key aliases payer,
transfer destination, or the config target, its entire data and owner survive.
There is no lamports equality in this conclusion. -/
theorem fields_vault (system payer target vault : solana_pubkey.Pubkey)
    (config debit : Bool) (before after : PhysicalAccountState)
    (fields : systemFields5 system payer target config debit before after)
    (tokenOwner : (before vault).copied_owner ≠ system) :
    systemConfig5 (after vault) = systemConfig5 (before vault) := by
  by_cases same : vault = target
  · subst vault
    rcases fields.2.2.1 with unchanged | owned
    · exact unchanged
    · exact False.elim (tokenOwner owned)
  · exact fields.2.1 vault (Or.inr same)

/-- Same fold occurrence; full configuration equality, stronger than the
amount-erasing projection used for Token. No distinct-address premise. -/
theorem occurrence_vault {R : Type}
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (row : AspisContracts.RuntimeCpi.poolSystem unsigned signed)
    (call : CallRecord R) (before : PhysicalAccountState)
    (system payer target vault : solana_pubkey.Pubkey) (config debit : Bool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (built : systemCall5 (instruction call) payer target config debit)
    (ok : success call)
    (tokenOwner : (before vault).copied_owner ≠ system) :
    systemConfig5 (poolEffect unsigned signed before call vault) = systemConfig5 (before vault) ∧
    configurationBytes (poolEffect unsigned signed before call vault) = configurationBytes (before vault) := by
  have h := fields_vault system payer target vault config debit before _
    (occurrence_fields unsigned signed row call before system payer target config debit systemId built ok)
    tokenOwner
  refine ⟨h, ?_⟩
  have ho := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  exact Prod.ext ho (congrArg (fun d => d.deref.val.take 64 ++ d.deref.val.drop 72) hd)

/-- Identity satisfies only this footprint projection, not full positive
create/transfer amount semantics. -/
theorem satisfier : AspisContracts.RuntimeCpi.poolSystem identityUnsigned identitySigned := by
  constructor
  all_goals
    intros
    exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, Or.inl rfl, fun _ _ => rfl⟩

def changedOwner (owner : solana_pubkey.Pubkey) : InvocationPostState :=
  fun _ _ before key => { before key with copied_owner := owner }

/-- Supplied successful System occurrence with non-System vault owner: the
bad interpretation changing that owner violates the contract even for aliases.
Opaque runtime success and a distinct Pubkey are not fabricated here. -/
theorem violator (owner system payer target vault : solana_pubkey.Pubkey)
    (signed : SignedInvocationPostState) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (before : PhysicalAccountState)
    (config debit : Bool) (systemId : solana_sdk_ids.system_program.id = .ok system)
    (built : systemCall5 ix payer target config debit)
    (ok : solana_program.program.invoke ix infos = .ok (.Ok ()))
    (tokenOwner : (before vault).copied_owner ≠ system)
    (different : owner ≠ (before vault).copied_owner) :
    ¬ AspisContracts.RuntimeCpi.poolSystem (changedOwner owner) signed := by
  intro row
  have h := fields_vault system payer target vault config debit before _
    (row.1 ix infos before system payer target config debit systemId built ok) tokenOwner
  exact different (congrArg Prod.fst h)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @occurrence_fields
#print axioms occurrence_fields
#check @fields_vault
#print axioms fields_vault
#check @occurrence_vault
#print axioms occurrence_vault
#check @satisfier
#print axioms satisfier
#check @violator
#print axioms violator
end AspisRefine.Pool.VaultConfig.System5
end
