import AspisVaultFreezeGap10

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

/-- Observation carrier only. `ancestors` lists ALL caller program ids, not
just the immediate caller. Mint freeze authority is read at THIS occurrence. -/
structure Step11 where
  program : solana_pubkey.Pubkey
  ancestors : List solana_pubkey.Pubkey
  signers : List solana_pubkey.Pubkey
  opcode : U8
  mint freezeAccountAuthority : solana_pubkey.Pubkey
  freezeAuthority : Option solana_pubkey.Pubkey
  multisigMembers : List solana_pubkey.Pubkey
  threshold : Nat
  before after : account_write.AccountCopyV1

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

/-- SPL-LEGACY-EXEC21 projection on an existing canonical, non-native, clean
vault (possibly frozen): Token either packs only amount/state, with state
changes restricted to freeze/thaw, or validates the vault owner signer for an
authority/delegate/close/reinitialization effect. The base is deployment checked
by round 1; the input's custody equality retains that domain through induction.
This is a contract on decoded occurrences, NOT a proof of deployed execution. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.custodySplit11
    (token mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (events : List Step11) : Prop :=
  ∀ e ∈ events, e.program = token →
    custodyConfigurationBytes e.before = custodyConfigurationBytes initial →
    (PackedEffect11 e.before e.after ∧
      (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e)) ∨
    pda ∈ e.signers

/-- RUNTIME-CUSTODY21 projection. Foreign programs cannot change a live
Token-owned vault's owner/data. A canonical off-curve Pool PDA signer at a
callee has a Pool ancestor; inherited/forwarded privilege is INCLUDED.
No exclusion from the top-level program alone is asserted. -/
def _root_.AspisContracts.RUNTIME_CUSTODY21.custodySplit11
    (token pool pda : solana_pubkey.Pubkey) (events : List Step11) : Prop :=
  (∀ e ∈ events, e.before.copied_owner = token → e.program ≠ token →
    e.after.copied_owner = e.before.copied_owner ∧
    e.after.copied_data.deref.val = e.before.copied_data.deref.val) ∧
  (∀ e ∈ events, pda ∈ e.signers → pool ∈ e.ancestors)

/-- A per-occurrence consequence, with the EXACT ancestry premise visible.
The ancestry exclusion is an intermediate case, not a claim about all non-Pool
roots. It is retained in the conclusion's implication to expose the open case. -/
theorem occurrence_split11 (token mint pool pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (events : List Step11)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
    (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
    (owner : initial.copied_owner = token) (e : Step11) (member : e ∈ events)
    (entry : custodyConfigurationBytes e.before = custodyConfigurationBytes initial) :
    pool ∉ e.ancestors →
    custodyConfigurationBytes e.after = custodyConfigurationBytes e.before ∧
    (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e) := by
  intro absent
  have beforeOwner : e.before.copied_owner = token :=
    (congrArg Prod.fst entry).trans owner
  by_cases isToken : e.program = token
  · rcases spl e member isToken entry with packed | signed
    · exact ⟨packed_effect_custody11 _ _ packed.1,packed.2⟩
    · exact False.elim (absent (runtime.2 e member signed))
  · obtain ⟨sameOwner,sameData⟩ := runtime.1 e member beforeOwner isToken
    exact ⟨Prod.ext sameOwner (by simp only [custodyConfigurationBytes,sameData]),
      Or.inl (by simp only [stateByte11,sameData])⟩

/-- FREEZE / None case at the occurrence, independent of byte preservation.
The authority is the mint's authority AT EXECUTION, not a stale observation. -/
theorem freeze_none11 (token mint : solana_pubkey.Pubkey) (e : Step11)
    (none : e.freezeAuthority = none) : ¬ FreezeInstruction11 token mint e := by
  rintro ⟨_,_,_,authority,present,_,_⟩
  rw [none] at present
  cases present

/-- Complete explicit split for one occurrence; this does not erase the open
Pool-ancestor branch. There is no hypothesis assuming the requested equality. -/
theorem occurrence_or_pool_ancestor11 (token mint pool pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (events : List Step11)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
    (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
    (owner : initial.copied_owner = token) (e : Step11) (member : e ∈ events)
    (entry : custodyConfigurationBytes e.before = custodyConfigurationBytes initial) :
    pool ∈ e.ancestors ∨
      (custodyConfigurationBytes e.after = custodyConfigurationBytes e.before ∧
       (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e)) := by
  classical
  by_cases h : pool ∈ e.ancestors
  · exact Or.inl h
  · exact Or.inr (occurrence_split11 token mint pool pda initial events spl runtime owner e member entry h)

/-- The round-10 symbolic counterexample still changes the OLD projection;
it preserves the NEW custody projection. This is an explicit split, not an
alteration of the model, initial domain, old theorem, or counterexample. -/
theorem freeze_preserves_custody11 (before after : account_write.AccountCopyV1)
    (head amount delegate tail : List U8)
    (hl : head.length = 64) (al : amount.length = 8) (dl : delegate.length = 36)
    (owner : after.copied_owner = before.copied_owner)
    (b : before.copied_data.deref.val = packed11 head amount delegate (1#u8) tail)
    (a : after.copied_data.deref.val = packed11 head amount delegate (2#u8) tail) :
    custodyConfigurationBytes after = custodyConfigurationBytes before ∧
    configurationBytes after ≠ configurationBytes before := by
  constructor
  · rw [packed_custody11 after head amount delegate tail (2#u8) hl al dl a,
      packed_custody11 before head amount delegate tail (1#u8) hl al dl b,owner]
  · intro equal
    have length : (head ++ amount ++ delegate).length = 108 := by
      simp only [List.length_append,hl,al,dl]
    have bb : before.copied_data.deref.val = freezeData10 (head ++ amount ++ delegate) tail (1#u8) := by
      simpa only [packed11,freezeData10,List.append_assoc] using b
    have aa : after.copied_data.deref.val = freezeData10 (head ++ amount ++ delegate) tail (2#u8) := by
      simpa only [packed11,freezeData10,List.append_assoc] using a
    have observed := congrArg (fun c => (c.2.drop 100).head?) equal
    rw [state_visible10 after _ tail (2#u8) length aa,
      state_visible10 before _ tail (1#u8) length bb] at observed
    have scalar := congrArg (fun x : U8 => x.val) (Option.some.inj observed)
    contradiction

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @packed_custody11
#check @packed_state11
#check @packed_effect_custody11
#check @occurrence_split11
#check @freeze_none11
#check @occurrence_or_pool_ancestor11
#check @freeze_preserves_custody11
#print axioms packed_custody11
#print axioms packed_state11
#print axioms packed_effect_custody11
#print axioms occurrence_split11
#print axioms freeze_none11
#print axioms occurrence_or_pool_ancestor11
#print axioms freeze_preserves_custody11
end AspisRefine.Pool.VaultConfig.Split11
end
