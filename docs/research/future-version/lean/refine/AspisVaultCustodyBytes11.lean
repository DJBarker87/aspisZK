import AspisVaultFreezeGap10
import AspisVaultConfiguration

/-! Round 11: explicit split of round 9, as ruled in the round-10 FINDING.
The earlier configurationBytes and freeze counterexample are retained unchanged.

Contracts below project the ADOPTED SPL-LEGACY-EXEC21 and RUNTIME-CUSTODY21
paragraphs quoted verbatim in AspisVaultFreezeGap10. They introduce no axioms.
SPL's full transition semantics supplies the packing/authorization alternatives;
runtime supplies writer ownership and PDA signature provenance. Deployment
linkage of the Token decoder/image and complete trace remains a release input.

IMPORTANT SCOPE: absence of Pool ANYWHERE in the invocation ancestry is stronger
than a non-Pool top-level program. We prove the former and expose the remaining
source/trace link for the latter. We do not install the false projection that a
non-Pool top-level caller precludes a nested Pool invoke_signed.

Freeze authorization includes legacy Token multisig validation: the authority
account itself need not carry signer privilege in that branch. 'Signed by the
mint freeze authority' must mean this authorization, not always is_signer=true.
-/
noncomputable section
namespace AspisRefine.Pool.VaultConfig.Split11
open Aeneas Aeneas.Std AspisX2 Primitive3 FreezeGap10

/-- Program owner and the serialized custody fields: mint [0,32), authority
[32,64), delegate [72,108), is_native [109,121), delegated_amount [121,129),
close_authority [129,165). Amount [64,72) and state byte 108 are excluded.
Optional payloads as well as tags are retained, as in the earlier projection. -/
def custodyConfigurationBytes (account : account_write.AccountCopyV1) :=
  (account.copied_owner, account.copied_data.deref.val.take 64 ++
    (account.copied_data.deref.val.drop 72).take 36 ++
    account.copied_data.deref.val.drop 109)

def stateByte11 (account : account_write.AccountCopyV1) : Option U8 :=
  (account.copied_data.deref.val.drop 108).head?

/-- Full symbolic legacy packing; every component is variable. -/
def packed11 (head amount delegate : List U8) (state : U8) (tail : List U8) :=
  head ++ amount ++ delegate ++ [state] ++ tail

/-- Pure byte fact, independent of Token/runtime trust and concrete numerals. -/
theorem packed_custody11 (account : account_write.AccountCopyV1)
    (head amount delegate tail : List U8) (state : U8)
    (headLength : head.length = 64) (amountLength : amount.length = 8)
    (delegateLength : delegate.length = 36)
    (bytes : account.copied_data.deref.val = packed11 head amount delegate state tail) :
    custodyConfigurationBytes account = (account.copied_owner, head ++ delegate ++ tail) := by
  simp [custodyConfigurationBytes, bytes, packed11, List.take_append,
    List.drop_append, headLength, amountLength, delegateLength]

theorem packed_state11 (account : account_write.AccountCopyV1)
    (head amount delegate tail : List U8) (state : U8)
    (headLength : head.length = 64) (amountLength : amount.length = 8)
    (delegateLength : delegate.length = 36)
    (bytes : account.copied_data.deref.val = packed11 head amount delegate state tail) :
    stateByte11 account = some state := by
  simp [stateByte11, bytes, packed11, List.drop_append,
    headLength, amountLength, delegateLength]

/-- Raw amount/state packing effect. This permits independent amount and state
changes; authorization and opcode restrictions are separate clauses. -/
def PackedEffect11 (before after : account_write.AccountCopyV1) : Prop :=
  after.copied_owner = before.copied_owner ∧
  ∃ head oldAmount newAmount delegate tail oldState newState,
    head.length = 64 ∧ oldAmount.length = 8 ∧ newAmount.length = 8 ∧
    delegate.length = 36 ∧ tail.length = 56 ∧
    before.copied_data.deref.val = packed11 head oldAmount delegate oldState tail ∧
    after.copied_data.deref.val = packed11 head newAmount delegate newState tail

theorem packed_effect_custody11 (before after : account_write.AccountCopyV1)
    (effect : PackedEffect11 before after) :
    custodyConfigurationBytes after = custodyConfigurationBytes before := by
  obtain ⟨owner,h,oa,na,d,t,os,ns,hl,ol,nl,dl,_,b,a⟩ := effect
  rw [packed_custody11 after h na d t ns hl nl dl a,
    packed_custody11 before h oa d t os hl ol dl b,owner]

/-- Named round-1 initial domain, not an assumed preservation fact. Borrowed
and copied images must still be linked to the physical initial image. -/
def Initial11 (token mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) : Prop :=
  initial.copied_owner = token ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  ∃ parsed, vault.parse_legacy_token_account_v1 initial.copied_data.deref = .ok (.Ok parsed) ∧
    parsed.mint = mint ∧ parsed.authority = pda ∧ Clean parsed

/-- The named canonical-address precondition of RUNTIME-CUSTODY21. -/
def Canonical11 (program pda : solana_pubkey.Pubkey) : Prop :=
  ∃ pool bump, vault.pool_v1_vault_authority_address program pool = .ok (pda,bump)

def Live11 (account : account_write.AccountCopyV1) : Prop :=
  stateByte11 account = some (1#u8) ∨ stateByte11 account = some (2#u8)

/-- Observation carrier only. `ancestors` lists ALL caller program ids, not
just the immediate caller. Mint freeze authority is read at THIS occurrence. -/
structure Step11 where
  program : solana_pubkey.Pubkey
  ancestors : List solana_pubkey.Pubkey
  signers : List solana_pubkey.Pubkey
  opcode : U8
  -- Decoder observation: non-multisig, non-system/incinerator vault authority.
  ordinaryVaultAuthority : Bool
  mint : solana_pubkey.Pubkey
  freezeAccountAuthority : solana_pubkey.Pubkey
  freezeAuthority : Option solana_pubkey.Pubkey
  multisigMembers : List solana_pubkey.Pubkey
  threshold : Nat
  before : account_write.AccountCopyV1
  after : account_write.AccountCopyV1

/-- Exact authorization alternatives needed here. In the multisig alternative,
observed distinct configured members provide the threshold. Decoder/linkage
must identify the Token-owned initialized multisig, its m/n and member list.
No fact about the state byte is contained in this predicate. -/
def FreezeAuthorization11 (e : Step11) : Prop :=
  ∃ authority, e.freezeAuthority = some authority ∧
    e.freezeAccountAuthority = authority ∧
    (authority ∈ e.signers ∨
      (0 < e.threshold ∧ e.threshold ≤ e.multisigMembers.length ∧
       e.multisigMembers.Nodup ∧ ∀ key ∈ e.multisigMembers, key ∈ e.signers))

/-- Decoded FreezeAccount/ThawAccount, with matching vault mint supplied by the
semantic projection. Opcodes 10/11 are the legacy Token discriminants. -/
def FreezeInstruction11 (token mint : solana_pubkey.Pubkey) (e : Step11) : Prop :=
  e.program = token ∧ e.mint = mint ∧
  ((e.opcode = 10#u8 ∧ stateByte11 e.before = some (1#u8) ∧
      stateByte11 e.after = some (2#u8)) ∨
   (e.opcode = 11#u8 ∧ stateByte11 e.before = some (2#u8) ∧
      stateByte11 e.after = some (1#u8))) ∧ FreezeAuthorization11 e


set_option pp.fullNames true
set_option pp.piBinderNames true
#check @packed_custody11
#print axioms packed_custody11
#check @packed_state11
#print axioms packed_state11
#check @packed_effect_custody11
#print axioms packed_effect_custody11

end AspisRefine.Pool.VaultConfig.Split11
end
