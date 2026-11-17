# Round 3 exact sources and statements

These are conditional contract projections/local arithmetic lemmas, not a physical runtime instance.

## AspisVaultAmountEffect3.lean

```lean
   1 import AspisVaultConservationStatement1
   2 
   3 /-! VAULT-CONS G1. Adopted row, verbatim (P1-ACC-ROUND21-CUSTODY;
   4 also AspisVaultFreezeGap10:11-25):
   5 
   6 SPL-LEGACY-EXEC21:
   7 For the measured, deployed legacy Tokenkeg program, its successful instructions
   8 have the SPL Token state-transition semantics. In particular, for an existing,
   9 initialized, non-native token account whose token authority is the canonical
  10 Pool PDA (not a multisig or the system/incinerator special owner), a strict
  11 decrease in its amount at a token instruction is a Transfer/TransferChecked or
  12 Burn/BurnChecked from that account. Authority validation succeeds for its
  13 owner or its recorded delegate; for the delegate, the delegated allowance must
  14 cover the amount. For this non-multisig authority, validation requires the
  15 runtime signer privilege. Transfer to a distinct destination of the same mint
  16 subtracts the encoded amount from source and adds it to destination, with
  17 checked arithmetic; self-transfer does not create a strict debit. An error
  18 rolls back that instruction's changes. Token data cannot be changed directly
  19 by a different program (RUNTIME-CUSTODY21). The decoder and deployed Tokenkeg
  20 image must be linked to these semantics at release.
  21 
  22 Reference processor: solana-program/token at
  23 3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs.
  24 Transfer/Checked: 227-341, especially 307-320; MintTo/Checked: 521-582,
  25 566-580; Burn/Checked: 586-667,655-665; Close:671-709,1030-1045.
  26 Approve/Checked 344-391, Revoke 395-419, SetAuthority 423-517,
  27 Freeze/Thaw 713-753 preserve amount. InitializeAccount/2/3 83-142 reject
  28 an already initialized target; mint (27-60) / multisig (173-212) pack
  29 incompatible lengths. SyncNative 757-784 rejects a non-native target.
  30 GetAccountDataSize 789-801, InitializeImmutableOwner 805-813,
  31 AmountToUiAmount 818-833, UiAmountToAmount 837-852 write no amount.
  32 The program's Cargo.lock selects registry spl-token-interface 2.0.0,
  33 NOT its workspace interface 3.0.0. The selected decoder accepts suffixes.
  34 This is a successful-instruction projection, NOT a proof of the external
  35 Token implementation, physical receipt completeness or conservation. -/
  36 noncomputable section
  37 namespace AspisRefine.Pool.VaultCons
  38 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  39 attribute [local instance] Classical.propDecidable
  40 
  41 inductive AmountOp3 where
  42   | transfer (source destination : solana_pubkey.Pubkey) (amount : Nat)
  43   | mint (destination : solana_pubkey.Pubkey) (amount : Nat)
  44   | burn (source : solana_pubkey.Pubkey) (amount : Nat)
  45   | close (source : solana_pubkey.Pubkey)
  46   | unchanged
  47 
  48 def amountBytes3 (a : account_write.AccountCopyV1) : List U8 :=
  49   (a.copied_data.deref.val.drop 64).take 8
  50 
  51 /-- Existing Initialized, non-native raw legacy image. Successful execution
  52 supplies all additional parser/mint/authority checks; no clean-authority,
  53 no-burn, ancestry or custody exclusion is assumed. -/
  54 def NonNative3 (token : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1) : Prop :=
  55   a.copied_owner = token ∧ a.copied_data.deref.val.length = 165 ∧
  56   a.copied_data.deref.val[108]? = some (1#u8) ∧
  57   (a.copied_data.deref.val.drop 109).take 4 = List.replicate 4 (0#u8)
  58 
  59 /-- Decoder fallback on the COMPLETE successful domain. Suffixes are ignored
  60 by spl-token-interface 2.0.0 instruction.rs:477-576. Tags 0..24 exhaust this
  61 processor. Invalid/malformed instructions cannot have a successful instance.
  62 Unchanged includes SyncNative on some OTHER account; on this non-native target
  63 it rejects. Other account positions and aliases are settled by successful
  64 parsing/packing, not assumed distinct here. -/
  65 def fallbackOp3 (r : Receipt1) : Option AmountOp3 := do
  66   let tag ← r.1.data.slice.val.head?
  67   let t := tag.val
  68   let n := littleEndian1 ((r.1.data.slice.val.drop 1).take 8)
  69   if t = 3 ∨ t = 7 ∨ t = 8 ∨ t = 12 ∨ t = 14 ∨ t = 15 then
  70     if r.1.data.slice.val.length < (if t = 12 ∨ t = 14 ∨ t = 15 then 10 else 9)
  71       then none else
  72     if t = 3 ∨ t = 12 then do
  73       let source ← metaKey1 r.1 0
  74       let dest ← metaKey1 r.1 (if t = 12 then 2 else 1)
  75       pure (.transfer source dest n)
  76     else if t = 7 ∨ t = 14 then do
  77       let dest ← metaKey1 r.1 1
  78       pure (.mint dest n)
  79     else do
  80       let source ← metaKey1 r.1 0
  81       pure (.burn source n)
  82   else if t = 9 then do
  83     let source ← metaKey1 r.1 0
  84     pure (.close source)
  85   else if t ≤ 24 then pure .unchanged else none
  86 
  87 /-- Reuse round 1's exact decoder on its domain, and extend to the source's
  88 suffix-accepting domain. No round-1 definition is changed. -/
  89 def instructionOp3 (r : Receipt1) : Option AmountOp3 :=
  90   match decodedFlow1 r with
  91   | some (false, some source, dest, n) => some (.transfer source dest n)
  92   | some (true, _, dest, n) => some (.mint dest n)
  93   | some (false, none, dest, n) => some (.mint dest n) -- unreachable for decodedFlow1
  94   | _ => fallbackOp3 r
  95 
  96 /-- (credit,debit), before ancestry accounting. No truncated subtraction. -/
  97 def movement3 (key : solana_pubkey.Pubkey) : AmountOp3 → Nat × Nat
  98   | .transfer source dest n => if source = dest then (0,0) else
  99       (if dest = key then n else 0, if source = key then n else 0)
 100   | .mint dest n => (if dest = key then n else 0,0)
 101   | .burn source n => (0,if source = key then n else 0)
 102   | _ => (0,0)
 103 
 104 /-- Raw amount projection of one successful Token instruction. Closing the
 105 selected non-native account requires ZERO and deletes its data on Solana;
 106 none is NOT a surviving zero-balance 165-byte account. All other cases keep a
 107 u64 amount; unchanged/irrelevant cases also preserve the eight bytes. -/
 108 def RawEffect3 (op : AmountOp3) (key : solana_pubkey.Pubkey)
 109     (before after : account_write.AccountCopyV1) : Prop :=
 110   ∃ a : Nat, vaultAmount1 before = some a ∧ a < 2^64 ∧
 111     match op with
 112     | .close source => if source = key then
 113         a = 0 ∧ after.copied_data.deref.val = []
 114       else vaultAmount1 after = some a ∧ amountBytes3 after = amountBytes3 before
 115     | _ => ∃ b : Nat, vaultAmount1 after = some b ∧ b < 2^64 ∧
 116         b + (movement3 key op).2 = a + (movement3 key op).1 ∧
 117         (movement3 key op = (0,0) → amountBytes3 after = amountBytes3 before)
 118 
 119 /-- Only for the augmented numeric ledger: a deleted account has numeric zero.
 120 RawEffect3 retains deletion separately; vaultAmount1 remains unchanged. -/
 121 def ledgerValue3 (a : account_write.AccountCopyV1) : Nat := (vaultAmount1 a).getD 0
 122 
 123 end AspisRefine.Pool.VaultCons
 124 namespace AspisX2
 125 open AspisRefine.Pool.VaultCons AspisRefine.Payment
 126 /-- CONTRACT HYPOTHESIS projecting the adopted SPL-LEGACY-EXEC21 row.
 127 exec returns some ONLY for a successful committed-effect invocation; signers,
 128 metas/borrow identities, deployed program and complete occurrence linkage must
 129 be supplied by the later runtime instance. No D/W/U or final balance occurs.
 130 The scope is one instruction and the explicitly non-native Initialized domain.
 131 Errors/rollback and Frozen-input extension are outside this projection. -/
 132 def _root_.AspisContracts.SPL_LEGACY_EXEC21.amountEffect3
 133     (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
 134     (token : solana_pubkey.Pubkey) : Prop :=
 135   ∀ (r : Receipt1) (before after : PhysicalAccountState) (key : solana_pubkey.Pubkey), r.1.program_id = token →
 136     NonNative3 token (before key) → exec r.1 before = some after →
 137     ∃ op, instructionOp3 r = some op ∧ RawEffect3 op key (before key) (after key)
 138 end AspisX2
 139 end
```

## AspisVaultAmountAccounting3.lean

```lean
   1 import AspisVaultAmountEffect3
   2 
   3 /-! G1 only: arithmetic projections of the adopted one-instruction contract.
   4 G2 complete receipts, custody exclusion, composed conservation, deployment,
   5 NULLIFIER and double-spend are not established here. -/
   6 noncomputable section
   7 namespace AspisRefine.Pool.VaultCons
   8 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   9 attribute [local instance] Classical.propDecidable
  10 
  11 /-- (UNMATCHED CREDIT, UNMATCHED DEBIT). External transfer-outs are not W.
  12 A suffix-encoded transfer/mint is absent from decodedFlow1, hence ALL of its
  13 movement is exposed. Burn is always absent from that decoder. Close has zero
  14 numeric movement but is separately retained as destruction of the image. -/
  15 def unmatched3 (pool key : solana_pubkey.Pubkey) (r : Receipt1) (op : AmountOp3) : Nat × Nat :=
  16   match decodedFlow1 r with
  17   | some (false, some source, dest, n) =>
  18     (0, if source ≠ dest ∧ pool ∉ r.2 ∧ source = key then n else 0)
  19   | some _ => (0,0)
  20   | none => movement3 key op
  21 
  22 theorem effect_ledger3 (op : AmountOp3) (key : solana_pubkey.Pubkey)
  23     (before after : account_write.AccountCopyV1) (h : RawEffect3 op key before after) :
  24     ledgerValue3 after + (movement3 key op).2 =
  25       ledgerValue3 before + (movement3 key op).1 := by
  26   rcases h with ⟨a, ha, bound, h⟩
  27   cases op with
  28   | close source =>
  29     by_cases hs : source = key
  30     · simp only [hs, if_pos] at h
  31       rcases h with ⟨zero, bytes⟩
  32       have gone : vaultAmount1 after = none := by simp [vaultAmount1, bytes]
  33       simp [ledgerValue3, ha, gone, movement3, zero]
  34     · simp only [hs, if_neg] at h
  35       simp [ledgerValue3, ha, h.1, movement3]
  36   | transfer source dest n | mint dest n | burn source n | unchanged =>
  37     rcases h with ⟨b, hb, _, equation, _⟩
  38     simpa only [ledgerValue3, ha, hb, Option.getD_some] using equation
  39 
  40 /-- Pure decoder/accounting lemma. No token execution is assumed here. -/
  41 theorem movement_accounting3 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
  42     (op : AmountOp3) (program : r.1.program_id = token)
  43     (decoded : instructionOp3 r = some op) :
  44     (movement3 key op).1 = (contribution1 pool token key r).1 +
  45       (contribution1 pool token key r).2.2 + (unmatched3 pool key r op).1 ∧
  46     (movement3 key op).2 = (contribution1 pool token key r).2.1 +
  47       (unmatched3 pool key r op).2 := by
  48   cases hf : decodedFlow1 r with
  49   | none => simp [contribution1, program, hf, unmatched3]
  50   | some flow =>
  51     rcases flow with ⟨minted, source, dest, n⟩
  52     cases minted <;> cases source <;>
  53       simp only [instructionOp3, hf, Option.some.injEq] at decoded <;>
  54       subst op <;>
  55       simp [contribution1, program, hf, movement3, unmatched3] <;>
  56       split_ifs <;> simp_all <;> aesop
  57 
  58 /-- Principal one-occurrence theorem: the physical amount equation contains
  59 BOTH unmatched terms. No term is excluded by custody or silently put in U.
  60 The contract is the only amount-effect premise. -/
  61 theorem amount_projection3
  62     (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
  63     (pool token key : solana_pubkey.Pubkey)
  64     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
  65     (r : Receipt1) (before after : PhysicalAccountState)
  66     (program : r.1.program_id = token) (domain : NonNative3 token (before key))
  67     (success : exec r.1 before = some after) :
  68     ∃ op, instructionOp3 r = some op ∧ RawEffect3 op key (before key) (after key) ∧
  69       ledgerValue3 (after key) + (contribution1 pool token key r).2.1 +
  70         (unmatched3 pool key r op).2 =
  71       ledgerValue3 (before key) + (contribution1 pool token key r).1 +
  72         (contribution1 pool token key r).2.2 + (unmatched3 pool key r op).1 := by
  73   obtain ⟨op, decoded, effect⟩ := spl r before after key program domain success
  74   have raw := effect_ledger3 op key (before key) (after key) effect
  75   obtain ⟨credit, debit⟩ := movement_accounting3 pool token key r op program decoded
  76   exact ⟨op, decoded, effect, by omega⟩
  77 
  78 /-- Both Transfer tags, exact decoder domain. Pool ancestry matches D/W;
  79 external outgoing movement remains an explicit unmatched debit. Self-transfer
  80 and zero values are covered without a distinctness premise. -/
  81 theorem transfer_case3 (pool token key source dest : solana_pubkey.Pubkey)
  82     (r : Receipt1) (n : Nat)
  83     (decoded : decodedFlow1 r = some (false,some source,dest,n)) :
  84     instructionOp3 r = some (.transfer source dest n) ∧
  85     unmatched3 pool key r (.transfer source dest n) =
  86       (0, if source ≠ dest ∧ pool ∉ r.2 ∧ source = key then n else 0) := by
  87   simp [instructionOp3, unmatched3, decoded]
  88 
  89 /-- Both MintTo tags: all ancestry cases are U, with no unmatched term. -/
  90 theorem mint_case3 (pool token key dest : solana_pubkey.Pubkey)
  91     (r : Receipt1) (n : Nat)
  92     (decoded : decodedFlow1 r = some (true,none,dest,n)) :
  93     instructionOp3 r = some (.mint dest n) ∧
  94     unmatched3 pool key r (.mint dest n) = (0,0) := by
  95   simp [instructionOp3, unmatched3, decoded]
  96 
  97 /-- Both Burn tags, including amount zero, are UNMATCHED DEBITS.
  98 The same equation exposes noncanonical transfer/mint payloads via fallback. -/
  99 theorem unrecognized_case3 (pool token key : solana_pubkey.Pubkey)
 100     (r : Receipt1) (op : AmountOp3) (program : r.1.program_id = token)
 101     (absent : decodedFlow1 r = none) :
 102     contribution1 pool token key r = (0,0,0) ∧
 103     unmatched3 pool key r op = movement3 key op := by
 104   simp [contribution1, program, absent, unmatched3]
 105 
 106 theorem burn_case3 (pool key source : solana_pubkey.Pubkey) (r : Receipt1) (n : Nat)
 107     (absent : decodedFlow1 r = none) :
 108     unmatched3 pool key r (.burn source n) = (0, if source = key then n else 0) := by
 109   simp [unmatched3, absent, movement3]
 110 
 111 /-- Close is NOT assumed absent: it requires zero and yields a missing raw
 112 amount observation. Its unmatched numeric debit is zero, while its image
 113 invalidation remains explicit and must later be excluded by custody. -/
 114 theorem close_case3 (key : solana_pubkey.Pubkey) (before after : account_write.AccountCopyV1)
 115     (effect : RawEffect3 (.close key) key before after) :
 116     vaultAmount1 before = some 0 ∧ after.copied_data.deref.val = [] ∧
 117       vaultAmount1 after = none ∧ movement3 key (.close key) = (0,0) := by
 118   rcases effect with ⟨a, ha, _, rest⟩
 119   simp only [if_pos rfl] at rest
 120   rcases rest with ⟨zero, bytes⟩
 121   exact ⟨by simpa [zero] using ha, bytes, by simp [vaultAmount1, bytes], rfl⟩
 122 
 123 /-- Every remaining successful kind (and irrelevant account) preserves the
 124 actual eight amount bytes, not merely an integer with the same value. -/
 125 theorem unchanged_case3 (key : solana_pubkey.Pubkey) (before after : account_write.AccountCopyV1)
 126     (effect : RawEffect3 .unchanged key before after) :
 127     amountBytes3 after = amountBytes3 before ∧ vaultAmount1 after = vaultAmount1 before := by
 128   rcases effect with ⟨a, ha, _, b, hb, _, equation, bytes⟩
 129   have ba : b = a := by simpa [movement3] using equation
 130   exact ⟨bytes rfl, by simp [ha, hb, ba]⟩
 131 
 132 /-- A nonzero Burn violates the original unaugmented balance. This does not
 133 exclude Burn; it proves the need for the unmatched debit in amount_projection3. -/
 134 theorem burn_violates_unaugmented3 (before after : account_write.AccountCopyV1)
 135     (hb : vaultAmount1 before = some 1) (ha : vaultAmount1 after = some 0) :
 136     ledgerValue3 after + 0 ≠ ledgerValue3 before + 0 + 0 := by
 137   simp [ledgerValue3, hb, ha]
 138 
 139 /-- Matched Transfer/TransferChecked: exact amount vs contribution1, with
 140 only the external-debit term added. Pool ancestry makes that term zero. -/
 141 theorem transfer_amount3
 142     (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
 143     (pool token key source dest : solana_pubkey.Pubkey) (n : Nat)
 144     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 145     (r : Receipt1) (before after : PhysicalAccountState)
 146     (program : r.1.program_id = token) (domain : NonNative3 token (before key))
 147     (success : exec r.1 before = some after)
 148     (decoded : decodedFlow1 r = some (false,some source,dest,n)) :
 149     ledgerValue3 (after key) + (contribution1 pool token key r).2.1 +
 150       (if source ≠ dest ∧ pool ∉ r.2 ∧ source = key then n else 0) =
 151     ledgerValue3 (before key) + (contribution1 pool token key r).1 +
 152       (contribution1 pool token key r).2.2 := by
 153   obtain ⟨op, hop, _, equation⟩ := amount_projection3 exec pool token key spl r before after
 154     program domain success
 155   have known := (transfer_case3 pool token key source dest r n decoded).1
 156   have ident := Option.some.inj (known.symm.trans hop)
 157   subst op
 158   simpa [unmatched3, decoded] using equation
 159 
 160 /-- MintTo/MintToChecked: exact amount vs U, without an ancestry restriction. -/
 161 theorem mint_amount3
 162     (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
 163     (pool token key dest : solana_pubkey.Pubkey) (n : Nat)
 164     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 165     (r : Receipt1) (before after : PhysicalAccountState)
 166     (program : r.1.program_id = token) (domain : NonNative3 token (before key))
 167     (success : exec r.1 before = some after)
 168     (decoded : decodedFlow1 r = some (true,none,dest,n)) :
 169     ledgerValue3 (after key) + (contribution1 pool token key r).2.1 =
 170     ledgerValue3 (before key) + (contribution1 pool token key r).1 +
 171       (contribution1 pool token key r).2.2 := by
 172   obtain ⟨op, hop, _, equation⟩ := amount_projection3 exec pool token key spl r before after
 173     program domain success
 174   have known := (mint_case3 pool token key dest r n decoded).1
 175   have ident := Option.some.inj (known.symm.trans hop)
 176   subst op
 177   simpa [unmatched3, decoded] using equation
 178 
 179 /-- Burn/BurnChecked successful physical effect, never excluded here. -/
 180 theorem burn_amount3
 181     (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
 182     (token key source : solana_pubkey.Pubkey) (n : Nat)
 183     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 184     (r : Receipt1) (before after : PhysicalAccountState)
 185     (program : r.1.program_id = token) (domain : NonNative3 token (before key))
 186     (success : exec r.1 before = some after)
 187     (decoded : instructionOp3 r = some (.burn source n)) :
 188     ledgerValue3 (after key) + (if source = key then n else 0) =
 189       ledgerValue3 (before key) := by
 190   obtain ⟨op, hop, effect⟩ := spl r before after key program domain success
 191   have ident := Option.some.inj (decoded.symm.trans hop)
 192   subst op
 193   simpa [movement3] using effect_ledger3 (.burn source n) key (before key) (after key) effect
 194 
 195 set_option pp.fullNames true
 196 set_option pp.piBinderNames true
 197 #print amount_projection3
 198 #print axioms transfer_amount3
 199 #print axioms mint_amount3
 200 #print axioms burn_amount3
 201 #print axioms effect_ledger3
 202 #print axioms movement_accounting3
 203 #print axioms amount_projection3
 204 #print axioms transfer_case3
 205 #print axioms mint_case3
 206 #print axioms unrecognized_case3
 207 #print axioms burn_case3
 208 #print axioms close_case3
 209 #print axioms unchanged_case3
 210 #print axioms burn_violates_unaugmented3
 211 end AspisRefine.Pool.VaultCons
 212 end
```

## AspisVaultAmountWitness3.lean

```lean
   1 import AspisVaultAmountAccounting3
   2 
   3 /-! Satisfier and violator of the raw amount projection, not a measured Token
   4 runtime or an interpretation of opaque emitted SDK calls. Read-only success
   5 is admitted explicitly, so the satisfier does not reject every instruction.
   6 The identity interpreter on a positive mint violates the same contract. -/
   7 noncomputable section
   8 namespace AspisRefine.Pool.VaultCons
   9 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  10 attribute [local instance] Classical.propDecidable
  11 
  12 theorem littleEndian_bound3 (bs : List U8) : littleEndian1 bs < 256 ^ bs.length := by
  13   induction bs with
  14   | nil => simp [littleEndian1]
  15   | cons b bs ih =>
  16     have byte : b.val < 256 := UScalar.hBounds b
  17     simp only [littleEndian1, List.length_cons, pow_succ]
  18     omega
  19 
  20 /-- The per-account u64 bound is a consequence of the physical eight bytes;
  21 it is not an independent caller assumption. -/
  22 theorem observed_bound3 (a : account_write.AccountCopyV1) (size : a.copied_data.deref.val.length = 165) :
  23     ∃ n, vaultAmount1 a = some n ∧ n < 2^64 := by
  24   refine ⟨littleEndian1 (amountBytes3 a), ?_, ?_⟩
  25   · simp [vaultAmount1, size, amountBytes3]
  26   · have h := littleEndian_bound3 (amountBytes3 a)
  27     simpa [amountBytes3, List.length_take, List.length_drop, size] using h
  28 
  29 /-- AmountToUiAmount (23), exact minimal payload, is a read-only kind. This
  30 abstract interpretation models ONLY its amount effect, not validation or
  31 return-data computation. It is deliberately not offered as a physical instance. -/
  32 def readOnlyExec3 (ix : solana_instruction.Instruction) (before : PhysicalAccountState) :
  33     Option PhysicalAccountState :=
  34   if ix.data.slice.val.head? = some (23#u8) ∧ ix.data.slice.val.length = 9
  35     then some before else none
  36 
  37 theorem readOnly_op3 (r : Receipt1)
  38     (tag : r.1.data.slice.val.head? = some (23#u8)) (len : r.1.data.slice.val.length = 9) :
  39     instructionOp3 r = some .unchanged := by
  40   simp [instructionOp3, decodedFlow1, fallbackOp3, tag, len]
  41 
  42 /-- Full quantified CONTRACT satisfier, with real successful identity effects
  43 on tag 23, not an all-error/vacuous satisfier. -/
  44 theorem amountEffect_satisfier3 (token : solana_pubkey.Pubkey) :
  45     AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 readOnlyExec3 token := by
  46   intro r before after key program domain success
  47   unfold readOnlyExec3 at success
  48   split at success
  49   next guard =>
  50     have ident := Option.some.inj success
  51     subst after
  52     obtain ⟨a, ha, bound⟩ := observed_bound3 (before key) domain.2.1
  53     refine ⟨.unchanged, readOnly_op3 r guard.1 guard.2, a, ha, bound, a, ha, bound, ?_, ?_⟩
  54     · simp [movement3]
  55     · intro; rfl
  56   next => contradiction
  57 
  58 theorem satisfier_success3 (ix : solana_instruction.Instruction) (before : PhysicalAccountState)
  59     (tag : ix.data.slice.val.head? = some (23#u8)) (len : ix.data.slice.val.length = 9) :
  60     readOnlyExec3 ix before = some before := by simp [readOnlyExec3, tag, len]
  61 
  62 /-- Violator: an interpreter claiming successful MintTo(Checked) of one into
  63 the selected account while leaving its amount unchanged. No assumption of a
  64 wrong endpoint equation is used. The decoded instruction is the named case. -/
  65 theorem amountEffect_violator3 (token key : solana_pubkey.Pubkey)
  66     (r : Receipt1) (before : PhysicalAccountState)
  67     (program : r.1.program_id = token) (domain : NonNative3 token (before key))
  68     (decoded : decodedFlow1 r = some (true,none,key,1)) :
  69     ¬ AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (fun _ s => some s) token := by
  70   intro spl
  71   have equation := mint_amount3 (fun _ s => some s) token token key key 1 spl r before before
  72     program domain rfl decoded
  73   simp [contribution1, program, decoded] at equation
  74 
  75 /-- A physical amount-only witness with symbolic surrounding bytes. This
  76 proves 0→1 satisfies MintTo's raw projection; identity violates it. Native
  77 SyncNative's 0→1 witness is retained in the round-2 source receipt as the guard
  78 counterexample, and is deliberately not in NonNative3. -/
  79 theorem mint_raw_satisfier3 (key : solana_pubkey.Pubkey)
  80     (before after : account_write.AccountCopyV1)
  81     (zero : vaultAmount1 before = some 0) (one : vaultAmount1 after = some 1) :
  82     RawEffect3 (.mint key 1) key before after := by
  83   refine ⟨0, zero, by norm_num, 1, one, by norm_num, ?_, ?_⟩
  84   · simp [movement3]
  85   · simp [movement3]
  86 
  87 set_option pp.fullNames true
  88 set_option pp.piBinderNames true
  89 #print axioms littleEndian_bound3
  90 #print axioms observed_bound3
  91 #print axioms readOnly_op3
  92 #print axioms amountEffect_satisfier3
  93 #print axioms satisfier_success3
  94 #print axioms amountEffect_violator3
  95 #print axioms mint_raw_satisfier3
  96 end AspisRefine.Pool.VaultCons
  97 end
```

## SPL_LEGACY_EXEC21_amountEffect3.lean

```lean
   1 import AspisVaultAmountEffect3
   2 /-! Adopted SPL-LEGACY-EXEC21, verbatim:
   3 
   4 For the measured, deployed legacy Tokenkeg program, its successful instructions
   5 have the SPL Token state-transition semantics. In particular, for an existing,
   6 initialized, non-native token account whose token authority is the canonical
   7 Pool PDA (not a multisig or the system/incinerator special owner), a strict
   8 decrease in its amount at a token instruction is a Transfer/TransferChecked or
   9 Burn/BurnChecked from that account. Authority validation succeeds for its
  10 owner or its recorded delegate; for the delegate, the delegated allowance must
  11 cover the amount. For this non-multisig authority, validation requires the
  12 runtime signer privilege. Transfer to a distinct destination of the same mint
  13 subtracts the encoded amount from source and adds it to destination, with
  14 checked arithmetic; self-transfer does not create a strict debit. An error
  15 rolls back that instruction's changes. Token data cannot be changed directly
  16 by a different program (RUNTIME-CUSTODY21). The decoder and deployed Tokenkeg
  17 image must be linked to these semantics at release.
  18 
  19 Source reference: solana-program/token, commit
  20 3d53b934b90d5b5d5716553fbcbf63aa20a07c70, program/src/processor.rs:
  21 Transfer/Checked 227-341; MintTo/Checked 521-582; Burn/Checked 586-667;
  22 CloseAccount 671-709 plus Solana delete_account 1041-1045 (resize to zero).
  23 InitializeMint/2 27-80, InitializeAccount/2/3 83-171,
  24 InitializeMultisig/2 173-224, Approve/Checked 344-391, Revoke 395-419,
  25 SetAuthority 423-517, Freeze/Thaw 713-753, SyncNative 757-784,
  26 GetAccountDataSize 789-801, InitializeImmutableOwner 805-813,
  27 AmountToUiAmount 818-833, UiAmountToAmount 837-852.
  28 All 25 legacy wire tags and their domains are enumerated in the Round 3 record.
  29 
  30 Keyed facade: the Prop definition lives in AspisVaultAmountEffect3, inside
  31 namespace AspisX2 with the emitted names, above the contracts directory to
  32 avoid read-only X21 re-key overlays shadowing a new contracts directory.
  33 This is a raw successful-instruction projection, not a physical deployment
  34 instance, new axiom, assumed D/W/U equality, custody exclusion or G2 result.
  35 -/
  36 #print AspisContracts.SPL_LEGACY_EXEC21.amountEffect3
  37 #print axioms AspisContracts.SPL_LEGACY_EXEC21.amountEffect3
```

