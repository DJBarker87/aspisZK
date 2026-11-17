import AspisVaultPrimitive3
import AspisVaultConfiguration
import contracts.RuntimeFaithful31

/-! Round 4. ADOPTED RuntimeCpi row, ASPIS-TRUST-- RuntimeCpi. Realiser: the validator, not the SDK (solana-cpi 2.2.1 lib.rs:300-326 only calls sol_invoke_signed_rust; the account refresh is solana-program-runtime cpi.rs:1234). Contract after a successful invoke/invoke_signed: for each account passed in account_infos that is writable and not executable, lamports, owner, data length and data bytes equal the callee's post-state; key, is_signer, is_writable, executable and rent_epoch are unchanged; read-only accounts are untouched. The callee's semantics (System create_account/assign/allocate/transfer and seeded forms, SPL Token instructions) are part of the row and are checkable against no SDK crate: they rest on the program versions deployed on the cluster, recorded in the manifest. The CPI read-back boundary (R2F) copies exactly the refreshed fields (owner, lamports, data).S-20261112.md:103,
quoted verbatim:
- RuntimeCpi. Realiser: the validator, not the SDK (solana-cpi 2.2.1 lib.rs:300-326 only calls sol_invoke_signed_rust; the account refresh is solana-program-runtime cpi.rs:1234). Contract after a successful invoke/invoke_signed: for each account passed in account_infos that is writable and not executable, lamports, owner, data length and data bytes equal the callee's post-state; key, is_signer, is_writable, executable and rent_epoch are unchanged; read-only accounts are untouched. The callee's semantics (System create_account/assign/allocate/transfer and seeded forms, SPL Token instructions) are part of the row and are checkable against no SDK crate: they rest on the program versions deployed on the cluster, recorded in the manifest. The CPI read-back boundary (R2F) copies exactly the refreshed fields (owner, lamports, data).

ADOPTED SPL-LEGACY-EXEC21 wording (P1-ACC-ROUND21-CUSTODY.md):
For the measured, deployed legacy Tokenkeg program, its successful instructions
have the SPL Token state-transition semantics. In particular, for an existing,
initialized, non-native token account whose token authority is the canonical
Pool PDA (not a multisig or the system/incinerator special owner), a strict
decrease in its amount at a token instruction is a Transfer/TransferChecked or
Burn/BurnChecked from that account. Authority validation succeeds for its
owner or its recorded delegate; for the delegate, the delegated allowance must
cover the amount. For this non-multisig authority, validation requires the
runtime signer privilege. Transfer to a distinct destination of the same mint
subtracts the encoded amount from source and adds it to destination, with
checked arithmetic; self-transfer does not create a strict debit. An error
rolls back that instruction's changes. Token data cannot be changed directly
by a different program (RUNTIME-CUSTODY21). The decoder and deployed Tokenkeg
image must be linked to these semantics at release.

This contract is the clean non-native TransferChecked byte-effect projection
of those full semantics, not a new adoption or a decoder/deployment proof.
It deliberately leaves the new amount unspecified: checked amount arithmetic,
authority validation, mint/decimal checks and rejection semantics are not
needed for this projection and are not claimed proved here. The unchanged
case includes self-transfer. Delegated source accounts are excluded by Clean;
no such exclusion is imposed on a distinct destination's delegate fields.
The supplied unsigned/signed functions are literally the fold parameters.
-/
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Primitive3

/-- Decode just the TransferChecked tag, exact data length and source/destination
meta positions. Successful Token execution supplies all remaining validation.
No source account is inferred from an AccountInfo display name. -/
def transferChecked4 (ix : solana_instruction.Instruction)
    (source destination : solana_pubkey.Pubkey) : Prop :=
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok ix.program_id ∧
  ix.data.slice.val.head? = some (12#u8) ∧ ix.data.slice.val.length = 10 ∧
  ∃ sm dm, Slice.index_usize ix.accounts.slice 0#usize = .ok sm ∧
    Slice.index_usize ix.accounts.slice 2#usize = .ok dm ∧
    sm.pubkey = source ∧ dm.pubkey = destination

/-- The exact clean initialized domain for the selected vault account.
For a destination only non-native is required; for a source the clean base
rules out the delegated branch's allowance/delegate writes. Parser-to-image
linkage and the deployed Token image remain the adopted row's release inputs. -/
def transferVault4 (before : PhysicalAccountState)
    (source destination key : solana_pubkey.Pubkey) : Prop :=
  (key = source ∨ key = destination) ∧
  ∃ token tokenProgram,
    vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokenProgram ∧
    (before key).copied_owner = tokenProgram ∧
    vault.parse_legacy_token_account_v1 (before key).copied_data.deref = .ok (.Ok token) ∧
    72 ≤ (before key).copied_data.deref.val.length ∧
    token.is_native = false ∧ (key = source → Clean token)

/-- Byte packing effect, prior to taking the configuration projection.
No claim about lamports is made. Both cases preserve program ownership.
The existential amount is the eight bytes packed by Token, not an assumed
configurationBytes equality. -/
def transferBytes4 (before after : account_write.AccountCopyV1) : Prop :=
  after.copied_owner = before.copied_owner ∧
  (after.copied_data.deref.val = before.copied_data.deref.val ∨
    ∃ amount : List U8, amount.length = 8 ∧
      after.copied_data.deref.val = replaceAmount before.copied_data.deref.val amount)

/-- One shared contract on the SAME two interpretations used by Faithful31.
This is only the successful clean TransferChecked projection of the adopted
full Token semantics. It asserts no whole-fold or source-call provenance. -/
def _root_.AspisContracts.RuntimeCpi.poolTokenTransferChecked
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState) : Prop :=
  (∀ ix infos before source destination key,
    transferChecked4 ix source destination → transferVault4 before source destination key →
    solana_program.program.invoke ix infos = .ok (.Ok ()) →
    transferBytes4 (before key) (unsigned ix infos before key)) ∧
  (∀ ix infos seeds before source destination key,
    transferChecked4 ix source destination → transferVault4 before source destination key →
    solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) →
    transferBytes4 (before key) (signed ix infos seeds before key))

end AspisX2
namespace AspisRefine.Pool.VaultConfig.Token4
open Aeneas Aeneas.Std AspisX2
open Primitive3 AspisRefine.Pool.Faithful31

/-- The byte-effect contract yields the requested configuration equality by
Round 3's symbolic replacement lemma, without evaluating a concrete account. -/
theorem bytes_configuration (before after : account_write.AccountCopyV1)
    (size : 72 ≤ before.copied_data.deref.val.length)
    (effect : transferBytes4 before after) :
    configurationBytes after = configurationBytes before := by
  obtain ⟨owner, same | ⟨amount, length, packed⟩⟩ := effect
  · exact Prod.ext owner (by simp only [configurationBytes, same])
  · apply Prod.ext owner
    change after.copied_data.deref.val.take 64 ++ after.copied_data.deref.val.drop 72 = _
    rw [packed]
    exact replaceAmount_configuration _ amount size length

/-- Actual unsigned fold primitive, with no replacement post-function. -/
theorem unsigned_configuration {R : Type}
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (row : AspisContracts.RuntimeCpi.poolTokenTransferChecked unsigned signed)
    (r s : R) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (before : PhysicalAccountState) (source destination key : solana_pubkey.Pubkey)
    (instruction : transferChecked4 ix source destination)
    (vault : transferVault4 before source destination key)
    (success : solana_program.program.invoke ix infos = .ok (.Ok ())) :
    configurationBytes (poolEffect unsigned signed before (.invoke r s ix infos (.Ok ())) key) =
      configurationBytes (before key) := by
  have size : 72 ≤ (before key).copied_data.deref.val.length := by
    obtain ⟨token, program, _, _, _, size, _, _⟩ := vault.2
    exact size
  exact bytes_configuration _ _ size
    (row.1 ix infos before source destination key instruction vault success)

/-- Actual signed fold primitive; seeds are the occurrence's supplied seeds. -/
theorem signed_configuration {R : Type}
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (row : AspisContracts.RuntimeCpi.poolTokenTransferChecked unsigned signed)
    (r s : R) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (before : PhysicalAccountState) (source destination key : solana_pubkey.Pubkey)
    (instruction : transferChecked4 ix source destination)
    (vault : transferVault4 before source destination key)
    (success : solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ())) :
    configurationBytes (poolEffect unsigned signed before
      (.invoke_signed r s ix infos seeds (.Ok ())) key) = configurationBytes (before key) := by
  have size : 72 ≤ (before key).copied_data.deref.val.length := by
    obtain ⟨token, program, _, _, _, size, _, _⟩ := vault.2
    exact size
  exact bytes_configuration _ _ size
    (row.2 ix infos seeds before source destination key instruction vault success)

/-- Structural satisfier only: identity has an allowed unchanged byte effect.
This does not assert identity implements actual positive distinct transfers. -/
theorem satisfier : AspisContracts.RuntimeCpi.poolTokenTransferChecked
    identityUnsigned identitySigned := by
  constructor
  · intro ix infos before source destination key _ _ _
    exact ⟨rfl, Or.inl rfl⟩
  · intro ix infos seeds before source destination key _ _ _
    exact ⟨rfl, Or.inl rfl⟩

/-- A concrete bad interpretation used only for the contract test. -/
def changedOwner (owner : solana_pubkey.Pubkey) : InvocationPostState :=
  fun _ _ before key => { before key with copied_owner := owner }

/-- Non-vacuous-on-the-supplied-occurrence violator: a successful clean Token
transfer cannot use a post-function changing the selected vault's program owner.
The instruction, clean pre-state and success must be supplied, not fabricated
from the opaque runtime. This is a contract test, not a deployment finding. -/
theorem violator (owner : solana_pubkey.Pubkey) (signed : SignedInvocationPostState)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (before : PhysicalAccountState) (source destination key : solana_pubkey.Pubkey)
    (instruction : transferChecked4 ix source destination)
    (vault : transferVault4 before source destination key)
    (success : solana_program.program.invoke ix infos = .ok (.Ok ()))
    (changed : owner ≠ (before key).copied_owner) :
    ¬ AspisContracts.RuntimeCpi.poolTokenTransferChecked (changedOwner owner) signed := by
  intro row
  exact changed (row.1 ix infos before source destination key instruction vault success).1

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @bytes_configuration
#check @unsigned_configuration
#check @signed_configuration
#check @satisfier
#check @violator
#print axioms bytes_configuration
#print axioms unsigned_configuration
#print axioms signed_configuration
#print axioms satisfier
#print axioms violator
end AspisRefine.Pool.VaultConfig.Token4
end
