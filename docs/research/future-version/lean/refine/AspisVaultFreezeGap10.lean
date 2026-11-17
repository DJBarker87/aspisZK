import AspisVaultPrimitive3

/-! Round 10: the requested configurationBytes invariant is false on the
initially configured domain when the mint has a freeze authority. The symbolic
byte witness below isolates the state byte; it is not a validator replay.
No replacement contract claiming that every configuration change needs the
TOKEN OWNER signature is introduced: FreezeAccount uses the MINT freeze authority.

Already-adopted text, verbatim from P1-ACC-ROUND21-CUSTODY.md:

SPL-LEGACY-EXEC21:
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

RUNTIME-CUSTODY21:
For every instruction and nested invocation in the transaction, account data
writes are permitted only to the account's owning program and through runtime
writable privileges. CPI privileges cannot be escalated. For any canonical
Pool PDA carrying signer privilege in a callee, that privilege originates at
an ancestor Pool invocation's invoke_signed: the runtime derives that address
from the supplied seeds and the **calling program id**. A caller cannot
originate another program's PDA signature. Signer privilege can be inherited
and forwarded by descendant CPIs; it need not be originated by the immediate
caller of the Token instruction. Off-curve PDAs cannot acquire ordinary
transaction-signature privilege. Seed-family separation and authenticated
canonical address/history facts remain separately necessary.

The ordered instruction/CPI/write trace is complete and faithful to validator
execution, including every writable-account effect and success/failure result.
Nested failed calls roll back to their entry states. Top-level instruction
failure aborts instruction effects. Full transaction endpoints also contain
fee effects and, for validated durable-nonce transactions, the retained nonce
advance. These runtime preprocessing and rollback effects must instantiate
`atom before entry` and `rollback before entry tentative rolledBack` in the
new relation; no claim that failed physical post-state equals original pre-state
is made.

A direct Token FreezeAccount writes its own token data and needs no Pool PDA
signature. It satisfies both quoted rows. Consequently a signer-only projection
covering ALL configurationBytes changes would add false new trust. The byte
projection retains the account state as well as authority/delegate/close fields.
-/
noncomputable section
namespace AspisRefine.Pool.VaultConfig.FreezeGap10
open Aeneas Aeneas.Std AspisX2 Primitive3

/-- The prefix is mint+owner+amount+delegate; state is byte 108, tail is
native reserve+delegated amount+close authority. All remain symbolic. -/
def freezeData10 (prefix tail : List U8) (state : U8) : List U8 :=
  prefix ++ [state] ++ tail

/-- State byte 108 is visible as byte 100 of configurationBytes: precisely
8 amount bytes were removed. No concrete large term is reduced. -/
theorem state_visible10 (account : account_write.AccountCopyV1)
    (prefix tail : List U8) (state : U8)
    (prefixLength : prefix.length = 108)
    (bytes : account.copied_data.deref.val = freezeData10 prefix tail state) :
    ((configurationBytes account).2.drop 100).head? = some state := by
  simp only [configurationBytes,bytes,freezeData10]
  have short : 64 ≤ prefix.length := by omega
  simp [List.take_append,List.drop_append,prefixLength,
    List.length_take,Nat.min_eq_left short]

/-- Any two physical copies differing from Initialized=1 to Frozen=2 in the
state byte have different configurationBytes, even with IDENTICAL program owner
and all other bytes. The shape is the standard 165-byte legacy account. -/
theorem freeze_changes_configuration10 (before after : account_write.AccountCopyV1)
    (prefix tail : List U8)
    (prefixLength : prefix.length = 108) (tailLength : tail.length = 56)
    (beforeBytes : before.copied_data.deref.val = freezeData10 prefix tail (1#u8))
    (afterBytes : after.copied_data.deref.val = freezeData10 prefix tail (2#u8)) :
    configurationBytes after ≠ configurationBytes before := by
  intro equal
  have observed := congrArg (fun c => (c.2.drop 100).head?) equal
  rw [state_visible10 after prefix tail (2#u8) prefixLength afterBytes,
    state_visible10 before prefix tail (1#u8) prefixLength beforeBytes] at observed
  have scalar := congrArg (fun x : U8 => x.val) (Option.some.inj observed)
  contradiction

/-- Construct the post-copy for ANY supplied 165-byte initialized pre-copy.
Program owner, lamports, mint, token owner, amount, delegate, native reserve,
delegated amount and close authority are retained byte for byte. There is no
hypothesis of a configuration difference. Mint freeze authorization and actual
Token execution are source-semantics facts discussed in the record, not a
fabricated realization of an opaque emitted call. -/
theorem freeze_copy_exists10 (before : account_write.AccountCopyV1)
    (prefix tail : List U8)
    (prefixLength : prefix.length = 108) (tailLength : tail.length = 56)
    (beforeBytes : before.copied_data.deref.val = freezeData10 prefix tail (1#u8)) :
    ∃ after : account_write.AccountCopyV1,
      after.copied_owner = before.copied_owner ∧
      after.copied_lamports = before.copied_lamports ∧
      after.copied_data.deref.val = freezeData10 prefix tail (2#u8) ∧
      configurationBytes after ≠ configurationBytes before := by
  have bound : (freezeData10 prefix tail (2#u8)).length ≤ Usize.max := by
    have old := before.copied_data.property
    change before.copied_data.deref.val.length ≤ Usize.max at old
    rw [beforeBytes] at old
    simpa only [freezeData10,List.length_append,List.length_singleton] using old
  let after : account_write.AccountCopyV1 :=
    { before with copied_data := alloc.vec.Vec.from (freezeData10 prefix tail (2#u8)) bound }
  have bytes : after.copied_data.deref.val = freezeData10 prefix tail (2#u8) := by
    change (alloc.vec.Vec.from _ bound).val = _
    exact alloc.vec.Vec.from_val _ _
  exact ⟨after,rfl,rfl,bytes,
    freeze_changes_configuration10 before after prefix tail prefixLength tailLength beforeBytes bytes⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @state_visible10
#check @freeze_changes_configuration10
#check @freeze_copy_exists10
#print axioms state_visible10
#print axioms freeze_changes_configuration10
#print axioms freeze_copy_exists10
end AspisRefine.Pool.VaultConfig.FreezeGap10
end
