# Round 4 complete statements and source

Status: target not yet established. Round 1 is superseded as an accounting target; retained here verbatim for before/after audit.

## AspisVaultConservationStatement1.lean

```lean
   1 import AspisVaultTransactionSequence13
   2 
   3 /-! VAULT-CONS round 1: a specification, NOT a conservation theorem.
   4 Receipts below are raw observations. Their complete physical/source linkage is
   5 an open obligation; no contract or hypothesis asserting conservation is added.
   6 The target is not asserted for arbitrary, invented receipt lists. -/
   7 noncomputable section
   8 namespace AspisRefine.Pool.VaultCons
   9 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  10 open AspisRefine.Pool.VaultConfig.Split11
  11 open AspisRefine.Pool.VaultConfig.Sequence13
  12 attribute [local instance] Classical.propDecidable
  13 
  14 /-- Mathematical little-endian decoding, with no machine-word arithmetic. -/
  15 def littleEndian1 : List U8 → Nat
  16   | [] => 0
  17   | b :: bs => b.val + 256 * littleEndian1 bs
  18 
  19 /-- Amount is independent of Initialized/Frozen. Short/long images are outside
  20 this observation's domain, rather than silently decoding a missing byte as 0. -/
  21 def vaultAmount1 (a : account_write.AccountCopyV1) : Option Nat :=
  22   if a.copied_data.deref.val.length = 165 then
  23     some (littleEndian1 ((a.copied_data.deref.val.drop 64).take 8))
  24   else none
  25 
  26 /-- Raw successful, committed-effect instruction observation: instruction and
  27 ALL invoking ancestors. Occurrences are positional list entries (duplicates
  28 are retained). Excluding rolled-back child effects needs runtime linkage. -/
  29 abbrev Receipt1 := solana_instruction.Instruction × List solana_pubkey.Pubkey
  30 
  31 /-- Raw AccountMeta lookup; not an AccountInfo name or a token authority. -/
  32 def metaKey1 (ix : solana_instruction.Instruction) (n : Nat) : Option solana_pubkey.Pubkey :=
  33   (ix.accounts.slice.val[n]?).map (fun m => m.pubkey)
  34 
  35 /-- Exact legacy Transfer (3), TransferChecked (12), MintTo (7), MintToChecked
  36 (14) wire shape. MintTo's account 0 is the mint, not a debited token account.
  37 Instruction success supplies mint/decimals/authority checks in later proofs. -/
  38 def decodedFlow1 (r : Receipt1) : Option (Bool × Option solana_pubkey.Pubkey × solana_pubkey.Pubkey × Nat) := do
  39   let ix := r.1
  40   let tag ← ix.data.slice.val.head?
  41   let checked := tag = 12#u8 ∨ tag = 14#u8
  42   if ix.data.slice.val.length ≠ (if checked then 10 else 9) then none else do
  43     let amount := littleEndian1 ((ix.data.slice.val.drop 1).take 8)
  44     if tag = 3#u8 ∨ tag = 12#u8 then
  45       let source ← metaKey1 ix 0
  46       let destination ← metaKey1 ix (if tag = 12#u8 then 2 else 1)
  47       some (false, some source, destination, amount)
  48     else if tag = 7#u8 ∨ tag = 14#u8 then
  49       let destination ← metaKey1 ix 1
  50       some (true, none, destination, amount)
  51     else none
  52 
  53 /-- (D,W,U). D/W are Pool-ancestry transfers, pending source attribution to
  54 actual deposit/withdrawal plans; MintTo always belongs to U. Self-transfers
  55 contribute zero. Unattributed debits are NOT subtracted from U or hidden here:
  56 excluding them is a required conservation proof obligation. -/
  57 def contribution1 (pool token key : solana_pubkey.Pubkey) (r : Receipt1) : Nat × Nat × Nat :=
  58   if r.1.program_id ≠ token then (0,0,0) else
  59   match decodedFlow1 r with
  60   | none => (0,0,0)
  61   | some (minted,source,destination,amount) =>
  62     if minted then (0,0,if destination = key then amount else 0)
  63     else if source = some destination then (0,0,0)
  64     else if pool ∈ r.2 then
  65       (if destination = key then amount else 0,
  66        if source = some key then amount else 0,0)
  67     else (0,0,if destination = key then amount else 0)
  68 
  69 def totals1 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat × Nat × Nat :=
  70   rs.foldl (fun a r => let b := contribution1 pool token key r
  71     (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) (0,0,0)
  72 
  73 /-- No truncated Nat subtraction and no wraparound. Existential amounts must
  74 be exactly the two raw physical amount observations. -/
  75 def Balance1 (pool token key : solana_pubkey.Pubkey)
  76     (before after : PhysicalAccountState) (rs : List Receipt1) : Prop :=
  77   ∃ a b : Nat, vaultAmount1 (before key) = some a ∧ vaultAmount1 (after key) = some b ∧
  78     b + (totals1 pool token key rs).2.1 =
  79       a + (totals1 pool token key rs).1 + (totals1 pool token key rs).2.2
  80 
  81 /-- Receipts are indexed POSITIONALLY by transaction and root, so repeated
  82 identical observations cannot collapse into one map entry. -/
  83 abbrev Observations1 := List (List (List Receipt1))
  84 
  85 def transactionBalances1 (pool token key : solana_pubkey.Pubkey) :
  86     List ObservedTransaction13 → Observations1 → Prop
  87   | [], [] => True
  88   | t :: ts, rs :: rss =>
  89       rs.length = t.2.length ∧
  90       List.Forall₂ (fun r receipts => Balance1 pool token key r.1.pre r.1.post receipts) t.2 rs ∧
  91       Balance1 pool token key t.1.before t.1.after rs.flatten ∧
  92       transactionBalances1 pool token key ts rss
  93   | _, _ => False
  94 
  95 /-- ONE target predicate: the accepted round-13 operational domain, plus the
  96 amount claim at every root, every transaction and the complete interval.
  97 This definition does not prove the predicate inhabited. Raw receipt linkage,
  98 D/W source attribution and amount semantics remain explicit record obligations.
  99 No conservation conclusion is used as a premise or adopted runtime contract. -/
 100 def VaultConservationStatement1 (pool system token mint pda key : solana_pubkey.Pubkey)
 101     (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
 102     (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
 103   Initial11 token mint pda initial ∧ Canonical11 pool pda ∧ token ≠ system ∧
 104   (∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t) ∧
 105   Transactions13 ts before after ∧ before key = initial ∧
 106   transactionBalances1 pool token key ts observations ∧
 107   Balance1 pool token key before after observations.flatten.flatten
 108 
 109 set_option pp.fullNames true
 110 set_option pp.piBinderNames true
 111 #print VaultConservationStatement1
 112 #print Balance1
 113 #print axioms littleEndian1
 114 #print axioms vaultAmount1
 115 #print axioms decodedFlow1
 116 #print axioms contribution1
 117 #print axioms totals1
 118 #print axioms Balance1
 119 #print axioms transactionBalances1
 120 #print axioms VaultConservationStatement1
 121 end AspisRefine.Pool.VaultCons
 122 end
```

## AspisVaultConservationStatement4.lean

```lean
   1 import AspisVaultAmountEffect3
   2 
   3 /-! Round 4 corrects the round-1 accounting specification (now superseded).
   4 Processor dependency: registry spl-token-interface 2.0.0 instruction.rs:497-513
   5 and 527-542: amount is the first eight bytes after the tag; checked forms also
   6 require a decimals byte; trailing bytes are ignored. instructionOp3 already
   7 implements this complete prefix domain, with decodedFlow1 as an exact-length
   8 fast path and fallbackOp3 for the rest. This projection keeps precisely its
   9 Transfer/TransferChecked and MintTo/MintToChecked cases. Burn/Close are NOT
  10 credits and remain visible to the classification theorem. No external decoder
  11 refinement or G2 receipt linkage is claimed. -/
  12 noncomputable section
  13 namespace AspisRefine.Pool.VaultCons
  14 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  15 open AspisRefine.Pool.VaultConfig.Split11
  16 open AspisRefine.Pool.VaultConfig.Sequence13
  17 attribute [local instance] Classical.propDecidable
  18 
  19 def decodedFlow4 (r : Receipt1) :
  20     Option (Bool × Option solana_pubkey.Pubkey × solana_pubkey.Pubkey × Nat) :=
  21   match instructionOp3 r with
  22   | some (.transfer source dest n) => some (false, some source, dest, n)
  23   | some (.mint dest n) => some (true, none, dest, n)
  24   | _ => none
  25 
  26 /-- (D,W,U). D/W are Pool-ancestry transfers, pending source attribution to
  27 actual deposit/withdrawal plans; MintTo always belongs to U. Self-transfers
  28 contribute zero. Unattributed debits are NOT subtracted from U or hidden here:
  29 excluding them is a required conservation proof obligation. -/
  30 def contribution4 (pool token key : solana_pubkey.Pubkey) (r : Receipt1) : Nat × Nat × Nat :=
  31   if r.1.program_id ≠ token then (0,0,0) else
  32   match decodedFlow4 r with
  33   | none => (0,0,0)
  34   | some (minted,source,destination,amount) =>
  35     if minted then (0,0,if destination = key then amount else 0)
  36     else if source = some destination then (0,0,0)
  37     else if pool ∈ r.2 then
  38       (if destination = key then amount else 0,
  39        if source = some key then amount else 0,0)
  40     else (0,0,if destination = key then amount else 0)
  41 
  42 def totals4 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat × Nat × Nat :=
  43   rs.foldl (fun a r => let b := contribution4 pool token key r
  44     (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) (0,0,0)
  45 
  46 /-- No truncated Nat subtraction and no wraparound. Existential amounts must
  47 be exactly the two raw physical amount observations. -/
  48 def Balance4 (pool token key : solana_pubkey.Pubkey)
  49     (before after : PhysicalAccountState) (rs : List Receipt1) : Prop :=
  50   ∃ a b : Nat, vaultAmount1 (before key) = some a ∧ vaultAmount1 (after key) = some b ∧
  51     b + (totals4 pool token key rs).2.1 =
  52       a + (totals4 pool token key rs).1 + (totals4 pool token key rs).2.2
  53 
  54 /-- Receipts are indexed POSITIONALLY by transaction and root, so repeated
  55 identical observations cannot collapse into one map entry. -/
  56 -- Observations1 is reused unchanged from round 1.
  57 
  58 def transactionBalances4 (pool token key : solana_pubkey.Pubkey) :
  59     List ObservedTransaction13 → Observations1 → Prop
  60   | [], [] => True
  61   | t :: ts, rs :: rss =>
  62       rs.length = t.2.length ∧
  63       List.Forall₂ (fun r receipts => Balance4 pool token key r.1.pre r.1.post receipts) t.2 rs ∧
  64       Balance4 pool token key t.1.before t.1.after rs.flatten ∧
  65       transactionBalances4 pool token key ts rss
  66   | _, _ => False
  67 
  68 /-- ONE target predicate: the accepted round-13 operational domain, plus the
  69 amount claim at every root, every transaction and the complete interval.
  70 This definition does not prove the predicate inhabited. Raw receipt linkage,
  71 D/W source attribution and amount semantics remain explicit record obligations.
  72 No conservation conclusion is used as a premise or adopted runtime contract. -/
  73 def VaultConservationStatement4 (pool system token mint pda key : solana_pubkey.Pubkey)
  74     (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
  75     (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
  76   Initial11 token mint pda initial ∧ Canonical11 pool pda ∧ token ≠ system ∧
  77   (∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t) ∧
  78   Transactions13 ts before after ∧ before key = initial ∧
  79   transactionBalances4 pool token key ts observations ∧
  80   Balance4 pool token key before after observations.flatten.flatten
  81 
  82 set_option pp.fullNames true
  83 set_option pp.piBinderNames true
  84 #print decodedFlow4
  85 #print VaultConservationStatement4
  86 #print axioms VaultConservationStatement4
  87 end AspisRefine.Pool.VaultCons
  88 end
```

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

## AspisVaultAmountClassification4.lean

```lean
   1 import AspisVaultConservationStatement4
   2 import AspisVaultAmountAccounting3
   3 
   4 /-! One successful-instruction classification. No receipt completeness, custody
   5 exclusion, history conservation, deployment, NULLIFIER or double-spend proof. -/
   6 noncomputable section
   7 namespace AspisRefine.Pool.VaultCons
   8 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   9 attribute [local instance] Classical.propDecidable
  10 
  11 /-- Processor-prefix case, including arbitrary suffixes; decimals are only
  12 required to be present, with validation left to successful execution. -/
  13 theorem transfer_prefix4 (r : Receipt1) (source dest : solana_pubkey.Pubkey)
  14     (tag : r.1.data.slice.val.head? = some (3#u8))
  15     (length : 9 ≤ r.1.data.slice.val.length)
  16     (src : metaKey1 r.1 0 = some source)
  17     (dst : metaKey1 r.1 1 = some dest) :
  18     decodedFlow4 r = some (false,some source,dest,
  19       littleEndian1 ((r.1.data.slice.val.drop 1).take 8)) := by
  20   by_cases exactLength : r.1.data.slice.val.length = 9
  21   · simp [decodedFlow4, instructionOp3, decodedFlow1, tag, exactLength, src, dst]
  22   · have notShort : ¬ r.1.data.slice.val.length < 9 := by omega
  23     simp [decodedFlow4, instructionOp3, decodedFlow1, fallbackOp3, tag, exactLength, notShort, src, dst]
  24 
  25 /-- Processor-prefix case, including arbitrary suffixes; decimals are only
  26 required to be present, with validation left to successful execution. -/
  27 theorem transferChecked_prefix4 (r : Receipt1) (source dest : solana_pubkey.Pubkey)
  28     (tag : r.1.data.slice.val.head? = some (12#u8))
  29     (length : 10 ≤ r.1.data.slice.val.length)
  30     (src : metaKey1 r.1 0 = some source)
  31     (dst : metaKey1 r.1 2 = some dest) :
  32     decodedFlow4 r = some (false,some source,dest,
  33       littleEndian1 ((r.1.data.slice.val.drop 1).take 8)) := by
  34   by_cases exactLength : r.1.data.slice.val.length = 10
  35   · simp [decodedFlow4, instructionOp3, decodedFlow1, tag, exactLength, src, dst]
  36   · have notShort : ¬ r.1.data.slice.val.length < 10 := by omega
  37     simp [decodedFlow4, instructionOp3, decodedFlow1, fallbackOp3, tag, exactLength, notShort, src, dst]
  38 
  39 /-- Processor-prefix case, including arbitrary suffixes; decimals are only
  40 required to be present, with validation left to successful execution. -/
  41 theorem mint_prefix4 (r : Receipt1) (dest : solana_pubkey.Pubkey)
  42     (tag : r.1.data.slice.val.head? = some (7#u8))
  43     (length : 9 ≤ r.1.data.slice.val.length)
  44     (dst : metaKey1 r.1 1 = some dest) :
  45     decodedFlow4 r = some (true,none,dest,
  46       littleEndian1 ((r.1.data.slice.val.drop 1).take 8)) := by
  47   by_cases exactLength : r.1.data.slice.val.length = 9
  48   · simp [decodedFlow4, instructionOp3, decodedFlow1, tag, exactLength, dst]
  49   · have notShort : ¬ r.1.data.slice.val.length < 9 := by omega
  50     simp [decodedFlow4, instructionOp3, decodedFlow1, fallbackOp3, tag, exactLength, notShort, dst]
  51 
  52 /-- Processor-prefix case, including arbitrary suffixes; decimals are only
  53 required to be present, with validation left to successful execution. -/
  54 theorem mintChecked_prefix4 (r : Receipt1) (dest : solana_pubkey.Pubkey)
  55     (tag : r.1.data.slice.val.head? = some (14#u8))
  56     (length : 10 ≤ r.1.data.slice.val.length)
  57     (dst : metaKey1 r.1 1 = some dest) :
  58     decodedFlow4 r = some (true,none,dest,
  59       littleEndian1 ((r.1.data.slice.val.drop 1).take 8)) := by
  60   by_cases exactLength : r.1.data.slice.val.length = 10
  61   · simp [decodedFlow4, instructionOp3, decodedFlow1, tag, exactLength, dst]
  62   · have notShort : ¬ r.1.data.slice.val.length < 10 := by omega
  63     simp [decodedFlow4, instructionOp3, decodedFlow1, fallbackOp3, tag, exactLength, notShort, dst]
  64 
  65 /-- The residual contains ONLY debits: Burn at every ancestry and non-Pool
  66 outgoing transfers. Close is numeric zero but remains explicit in RawEffect3. -/
  67 def unmatchedDebit4 (pool key : solana_pubkey.Pubkey) (r : Receipt1) : AmountOp3 → Nat
  68   | .transfer source dest n =>
  69       if source ≠ dest ∧ source = key ∧ pool ∉ r.2 then n else 0
  70   | .burn source n => if source = key then n else 0
  71   | _ => 0
  72 
  73 /-- No unmatched credit remains after the prefix correction. -/
  74 theorem movement_accounting4 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
  75     (op : AmountOp3) (program : r.1.program_id = token)
  76     (decoded : instructionOp3 r = some op) :
  77     (movement3 key op).1 = (contribution4 pool token key r).1 +
  78       (contribution4 pool token key r).2.2 ∧
  79     (movement3 key op).2 = (contribution4 pool token key r).2.1 +
  80       unmatchedDebit4 pool key r op := by
  81   cases op <;>
  82     simp [decodedFlow4, contribution4, decoded, program, movement3, unmatchedDebit4]
  83   all_goals (split_ifs <;> simp_all <;> aesop)
  84 
  85 inductive AmountClass4 where
  86   | D | W | U | unmatchedDebit
  87   deriving DecidableEq
  88 
  89 /-- Source-defined class, independent of endpoint residuals. Positive distinct
  90 transfers use the full ancestry. All MintTo credits are U. Burn, Close and
  91 anything else are unmatchedDebit. Unchanged/zero/irrelevant cases are harmless
  92 in that last branch; the principal theorem requires an actual observation change. -/
  93 def classOf4 (pool key : solana_pubkey.Pubkey) (r : Receipt1) : AmountOp3 → AmountClass4
  94   | .transfer source dest n =>
  95       if source = dest ∨ n = 0 then .unmatchedDebit
  96       else if dest = key then (if pool ∈ r.2 then .D else .U)
  97       else if source = key ∧ pool ∈ r.2 then .W else .unmatchedDebit
  98   | .mint dest n => if dest = key ∧ n ≠ 0 then .U else .unmatchedDebit
  99   | _ => .unmatchedDebit
 100 
 101 /-- Meaning of each class in the four-component one-instruction ledger.
 102 The unmatched class retains destruction separately via RawEffect3. -/
 103 def ClassLedger4 (c : AmountClass4) (d w u x : Nat) : Prop :=
 104   match c with
 105   | .D => 0 < d ∧ w = 0 ∧ u = 0 ∧ x = 0
 106   | .W => d = 0 ∧ 0 < w ∧ u = 0 ∧ x = 0
 107   | .U => d = 0 ∧ w = 0 ∧ 0 < u ∧ x = 0
 108   | .unmatchedDebit => d = 0 ∧ w = 0 ∧ u = 0
 109 
 110 theorem class_ledger4 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
 111     (op : AmountOp3) (program : r.1.program_id = token)
 112     (decoded : instructionOp3 r = some op) :
 113     ClassLedger4 (classOf4 pool key r op)
 114       (contribution4 pool token key r).1 (contribution4 pool token key r).2.1
 115       (contribution4 pool token key r).2.2 (unmatchedDebit4 pool key r op) := by
 116   cases op <;>
 117     simp [classOf4, ClassLedger4, contribution4, decodedFlow4, decoded, program, unmatchedDebit4] <;>
 118     split_ifs <;> simp_all <;> omega
 119 
 120 theorem class_unique4 (c : AmountClass4) (d w u x : Nat)
 121     (h : ClassLedger4 c d w u x) : ∃! k, ClassLedger4 k d w u x := by
 122   refine ⟨c,h,?_⟩
 123   intro k hk
 124   cases c <;> cases k <;> simp_all [ClassLedger4]
 125 
 126 /-- Zero raw movement preserves the amount observation unless the selected
 127 account is closed. This separates numeric zero from deletion. -/
 128 theorem zero_movement_observation4 (op : AmountOp3) (key : solana_pubkey.Pubkey)
 129     (before after : account_write.AccountCopyV1) (effect : RawEffect3 op key before after)
 130     (zero : movement3 key op = (0,0)) (notClose : op ≠ .close key) :
 131     vaultAmount1 after = vaultAmount1 before := by
 132   obtain ⟨a,ha,_,rest⟩ := effect
 133   cases op with
 134   | close source =>
 135     have ne : source ≠ key := by intro h; subst source; exact notClose rfl
 136     simp only [ite_eq_right ne] at rest
 137     exact rest.1.trans ha.symm
 138   | transfer source dest n | mint dest n | burn source n | unchanged =>
 139     obtain ⟨b,hb,_,equation,_⟩ := rest
 140     rw [zero] at equation
 141     have same : b = a := by simpa using equation
 142     simp [ha,hb,same]
 143 
 144 /-- An actual changed observation in the unmatched class is a positive
 145 unmatched debit OR CloseAccount on the selected key. No custody exclusion. -/
 146 theorem unmatched_changed4 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
 147     (op : AmountOp3) (before after : account_write.AccountCopyV1)
 148     (program : r.1.program_id = token) (decoded : instructionOp3 r = some op)
 149     (effect : RawEffect3 op key before after)
 150     (changed : vaultAmount1 after ≠ vaultAmount1 before)
 151     (unmatched : classOf4 pool key r op = .unmatchedDebit) :
 152     0 < unmatchedDebit4 pool key r op ∨ op = .close key := by
 153   by_cases close : op = .close key
 154   · exact Or.inr close
 155   · left
 156     have ledger := class_ledger4 pool token key r op program decoded
 157     rw [unmatched] at ledger
 158     obtain ⟨d,w,u⟩ := ledger
 159     obtain ⟨credit,debit⟩ := movement_accounting4 pool token key r op program decoded
 160     by_contra h
 161     have x : unmatchedDebit4 pool key r op = 0 := by omega
 162     have zero : movement3 key op = (0,0) := by
 163       apply Prod.ext <;> simp_all
 164     exact changed (zero_movement_observation4 op key before after effect zero close)
 165 
 166 /-- CLASSIFICATION, not conservation. Exact prefix decoding and the unchanged
 167 adopted amountEffect3 contract give a unique ledger class and an equation with
 168 NO unmatched credit. Missing observation after Close is not silently zeroed:
 169 RawEffect3 is retained alongside the augmented numeric ledger. -/
 170 theorem amount_change_classification4
 171     (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
 172     (pool token key : solana_pubkey.Pubkey)
 173     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 174     (r : Receipt1) (before after : PhysicalAccountState)
 175     (program : r.1.program_id = token) (domain : NonNative3 token (before key))
 176     (success : exec r.1 before = some after)
 177     (changed : vaultAmount1 (after key) ≠ vaultAmount1 (before key)) :
 178     ∃ op, instructionOp3 r = some op ∧ RawEffect3 op key (before key) (after key) ∧
 179       vaultAmount1 (after key) ≠ vaultAmount1 (before key) ∧
 180       ClassLedger4 (classOf4 pool key r op)
 181         (contribution4 pool token key r).1 (contribution4 pool token key r).2.1
 182         (contribution4 pool token key r).2.2 (unmatchedDebit4 pool key r op) ∧
 183       (classOf4 pool key r op = .unmatchedDebit →
 184         0 < unmatchedDebit4 pool key r op ∨ op = .close key) ∧
 185       (∃! c, ClassLedger4 c (contribution4 pool token key r).1
 186         (contribution4 pool token key r).2.1 (contribution4 pool token key r).2.2
 187         (unmatchedDebit4 pool key r op)) ∧
 188       ledgerValue3 (after key) + (contribution4 pool token key r).2.1 +
 189         unmatchedDebit4 pool key r op =
 190       ledgerValue3 (before key) + (contribution4 pool token key r).1 +
 191         (contribution4 pool token key r).2.2 := by
 192   obtain ⟨op, decoded, effect⟩ := spl r before after key program domain success
 193   have ledger := class_ledger4 pool token key r op program decoded
 194   obtain ⟨credit,debit⟩ := movement_accounting4 pool token key r op program decoded
 195   have raw := effect_ledger3 op key (before key) (after key) effect
 196   exact ⟨op,decoded,effect,changed,ledger,unmatched_changed4 pool token key r op (before key) (after key) program decoded effect changed,class_unique4 _ _ _ _ _ ledger,by omega⟩
 197 
 198 set_option pp.fullNames true
 199 set_option pp.piBinderNames true
 200 #print amount_change_classification4
 201 #print axioms transfer_prefix4
 202 #print axioms transferChecked_prefix4
 203 #print axioms mint_prefix4
 204 #print axioms mintChecked_prefix4
 205 #print axioms movement_accounting4
 206 #print axioms class_ledger4
 207 #print axioms class_unique4
 208 #print axioms zero_movement_observation4
 209 #print axioms unmatched_changed4
 210 #print axioms amount_change_classification4
 211 end AspisRefine.Pool.VaultCons
 212 end
```

