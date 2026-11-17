# Round 10 complete statements and final audit

```lean
   1 import AspisVaultPrimitive3
   2 
   3 /-! Round 10: the requested configurationBytes invariant is false on the
   4 initially configured domain when the mint has a freeze authority. The symbolic
   5 byte witness below isolates the state byte; it is not a validator replay.
   6 No replacement contract claiming that every configuration change needs the
   7 TOKEN OWNER signature is introduced: FreezeAccount uses the MINT freeze authority.
   8 
   9 Already-adopted text, verbatim from P1-ACC-ROUND21-CUSTODY.md:
  10 
  11 SPL-LEGACY-EXEC21:
  12 For the measured, deployed legacy Tokenkeg program, its successful instructions
  13 have the SPL Token state-transition semantics. In particular, for an existing,
  14 initialized, non-native token account whose token authority is the canonical
  15 Pool PDA (not a multisig or the system/incinerator special owner), a strict
  16 decrease in its amount at a token instruction is a Transfer/TransferChecked or
  17 Burn/BurnChecked from that account. Authority validation succeeds for its
  18 owner or its recorded delegate; for the delegate, the delegated allowance must
  19 cover the amount. For this non-multisig authority, validation requires the
  20 runtime signer privilege. Transfer to a distinct destination of the same mint
  21 subtracts the encoded amount from source and adds it to destination, with
  22 checked arithmetic; self-transfer does not create a strict debit. An error
  23 rolls back that instruction's changes. Token data cannot be changed directly
  24 by a different program (RUNTIME-CUSTODY21). The decoder and deployed Tokenkeg
  25 image must be linked to these semantics at release.
  26 
  27 RUNTIME-CUSTODY21:
  28 For every instruction and nested invocation in the transaction, account data
  29 writes are permitted only to the account's owning program and through runtime
  30 writable privileges. CPI privileges cannot be escalated. For any canonical
  31 Pool PDA carrying signer privilege in a callee, that privilege originates at
  32 an ancestor Pool invocation's invoke_signed: the runtime derives that address
  33 from the supplied seeds and the **calling program id**. A caller cannot
  34 originate another program's PDA signature. Signer privilege can be inherited
  35 and forwarded by descendant CPIs; it need not be originated by the immediate
  36 caller of the Token instruction. Off-curve PDAs cannot acquire ordinary
  37 transaction-signature privilege. Seed-family separation and authenticated
  38 canonical address/history facts remain separately necessary.
  39 
  40 The ordered instruction/CPI/write trace is complete and faithful to validator
  41 execution, including every writable-account effect and success/failure result.
  42 Nested failed calls roll back to their entry states. Top-level instruction
  43 failure aborts instruction effects. Full transaction endpoints also contain
  44 fee effects and, for validated durable-nonce transactions, the retained nonce
  45 advance. These runtime preprocessing and rollback effects must instantiate
  46 `atom before entry` and `rollback before entry tentative rolledBack` in the
  47 new relation; no claim that failed physical post-state equals original pre-state
  48 is made.
  49 
  50 A direct Token FreezeAccount writes its own token data and needs no Pool PDA
  51 signature. It satisfies both quoted rows. Consequently a signer-only projection
  52 covering ALL configurationBytes changes would add false new trust. The byte
  53 projection retains the account state as well as authority/delegate/close fields.
  54 -/
  55 noncomputable section
  56 namespace AspisRefine.Pool.VaultConfig.FreezeGap10
  57 open Aeneas Aeneas.Std AspisX2 Primitive3
  58 
  59 /-- The front is mint+owner+amount+delegate; state is byte 108, tail is
  60 native reserve+delegated amount+close authority. All remain symbolic. -/
  61 def freezeData10 (front tail : List U8) (state : U8) : List U8 :=
  62   front ++ [state] ++ tail
  63 
  64 /-- State byte 108 is visible as byte 100 of configurationBytes: precisely
  65 8 amount bytes were removed. No concrete large term is reduced. -/
  66 theorem state_visible10 (account : account_write.AccountCopyV1)
  67     (front tail : List U8) (state : U8)
  68     (prefixLength : front.length = 108)
  69     (bytes : account.copied_data.deref.val = freezeData10 front tail state) :
  70     ((configurationBytes account).2.drop 100).head? = some state := by
  71   simp only [configurationBytes,bytes,freezeData10]
  72   simp [List.take_append,List.drop_append,prefixLength, List.length_take]
  73 
  74 /-- Any two physical copies differing from Initialized=1 to Frozen=2 in the
  75 state byte have different configurationBytes, even with IDENTICAL program owner
  76 and all other bytes. The shape is the standard 165-byte legacy account. -/
  77 theorem freeze_changes_configuration10 (before after : account_write.AccountCopyV1)
  78     (front tail : List U8)
  79     (prefixLength : front.length = 108) (_tailLength : tail.length = 56)
  80     (beforeBytes : before.copied_data.deref.val = freezeData10 front tail (1#u8))
  81     (afterBytes : after.copied_data.deref.val = freezeData10 front tail (2#u8)) :
  82     configurationBytes after ≠ configurationBytes before := by
  83   intro equal
  84   have observed := congrArg (fun c => (c.2.drop 100).head?) equal
  85   rw [state_visible10 after front tail (2#u8) prefixLength afterBytes,
  86     state_visible10 before front tail (1#u8) prefixLength beforeBytes] at observed
  87   have scalar := congrArg (fun x : U8 => x.val) (Option.some.inj observed)
  88   contradiction
  89 
  90 /-- Construct the post-copy for ANY supplied 165-byte initialized pre-copy.
  91 Program owner, lamports, mint, token owner, amount, delegate, native reserve,
  92 delegated amount and close authority are retained byte for byte. There is no
  93 hypothesis of a configuration difference. Mint freeze authorization and actual
  94 Token execution are source-semantics facts discussed in the record, not a
  95 fabricated realization of an opaque emitted call. -/
  96 theorem freeze_copy_exists10 (before : account_write.AccountCopyV1)
  97     (front tail : List U8)
  98     (prefixLength : front.length = 108) (tailLength : tail.length = 56)
  99     (beforeBytes : before.copied_data.deref.val = freezeData10 front tail (1#u8)) :
 100     ∃ after : account_write.AccountCopyV1,
 101       after.copied_owner = before.copied_owner ∧
 102       after.copied_lamports = before.copied_lamports ∧
 103       after.copied_data.deref.val = freezeData10 front tail (2#u8) ∧
 104       configurationBytes after ≠ configurationBytes before := by
 105   have bound : (freezeData10 front tail (2#u8)).length ≤ Usize.max := by
 106     have old := before.copied_data.deref.property
 107     rw [beforeBytes] at old
 108     simpa only [freezeData10,List.length_append,List.length_singleton] using old
 109   let after : account_write.AccountCopyV1 :=
 110     { before with copied_data := alloc.vec.Vec.from (freezeData10 front tail (2#u8)) bound }
 111   have bytes : after.copied_data.deref.val = freezeData10 front tail (2#u8) := by
 112     simp only [after, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.from_val]
 113   exact ⟨after,rfl,rfl,bytes,
 114     freeze_changes_configuration10 before after front tail prefixLength tailLength beforeBytes bytes⟩
 115 
 116 set_option pp.fullNames true
 117 set_option pp.piBinderNames true
 118 #check @state_visible10
 119 #check @freeze_changes_configuration10
 120 #check @freeze_copy_exists10
 121 #print axioms state_visible10
 122 #print axioms freeze_changes_configuration10
 123 #print axioms freeze_copy_exists10
 124 end AspisRefine.Pool.VaultConfig.FreezeGap10
 125 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
10ff46fd6e87ad1f9187065c1c411aaa530844b5ddfb7738b857692e35ed133b  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultFreezeGap10.lean
AspisRefine.Pool.VaultConfig.FreezeGap10.state_visible10 : ∀ (account : AspisX2.account_write.AccountCopyV1)
  (front tail : List Aeneas.Std.U8) (state : Aeneas.Std.U8) (prefixLength : front.length = 108)
  (bytes : ↑account.copied_data.deref = AspisRefine.Pool.VaultConfig.FreezeGap10.freezeData10 front tail state),
  (List.drop 100 (AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes account).2).head? = Option.some state
AspisRefine.Pool.VaultConfig.FreezeGap10.freeze_changes_configuration10 : ∀
  (before after : AspisX2.account_write.AccountCopyV1) (front tail : List Aeneas.Std.U8)
  (prefixLength : front.length = 108) (_tailLength : tail.length = 56)
  (beforeBytes : ↑before.copied_data.deref = AspisRefine.Pool.VaultConfig.FreezeGap10.freezeData10 front tail 1#u8)
  (afterBytes : ↑after.copied_data.deref = AspisRefine.Pool.VaultConfig.FreezeGap10.freezeData10 front tail 2#u8),
  AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes after ≠
    AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes before
AspisRefine.Pool.VaultConfig.FreezeGap10.freeze_copy_exists10 : ∀ (before : AspisX2.account_write.AccountCopyV1)
  (front tail : List Aeneas.Std.U8) (prefixLength : front.length = 108) (tailLength : tail.length = 56)
  (beforeBytes : ↑before.copied_data.deref = AspisRefine.Pool.VaultConfig.FreezeGap10.freezeData10 front tail 1#u8),
  ∃ after,
    after.copied_owner = before.copied_owner ∧
      after.copied_lamports = before.copied_lamports ∧
        ↑after.copied_data.deref = AspisRefine.Pool.VaultConfig.FreezeGap10.freezeData10 front tail 2#u8 ∧
          AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes after ≠
            AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes before
'AspisRefine.Pool.VaultConfig.FreezeGap10.state_visible10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultConfig.FreezeGap10.freeze_changes_configuration10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultConfig.FreezeGap10.freeze_copy_exists10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]

```
