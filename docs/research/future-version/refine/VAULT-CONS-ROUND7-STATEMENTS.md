# Round 7 full statements and audit

Status: target not yet established. Local results and an interface countermodel; no receipt-only endpoint theorem.

## Complete numbered source

```lean
   1 import AspisVaultTraceComplete6
   2 import AspisVaultAmountWitness3
   3 
   4 /-! Round 7 statement audit. These are local reduction/obstruction results,
   5 not a receipt-only endpoint theorem or a physical Token interpreter.
   6 
   7 RUNTIME-CUSTODY21, verbatim (AspisVaultFreezeGap10):
   8 For every instruction and nested invocation in the transaction, account data
   9 writes are permitted only to the account's owning program and through runtime
  10 writable privileges. CPI privileges cannot be escalated.
  11 
  12 The necessary owner-only DATA-write condition below is used only to test the
  13 proposed implication. It does not model owner assignment, writable privileges,
  14 or the full SPL processor. No new contract is installed. The synthetic
  15 interpreter explicitly is NOT a real Token implementation: it demonstrates
  16 information omitted by amountEffect3, not a counterexample to adopted full
  17 SPL semantics. Existing contracts and theorem statements are unchanged. -/
  18 noncomputable section
  19 namespace AspisRefine.Pool.VaultCons.Write7
  20 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Trace6
  21 open AspisRefine.Pool.VaultConfig.Split11
  22 attribute [local instance] Classical.propDecidable
  23 
  24 /-- Combined raw WRITE/child effects in one successful Token scope have the
  25 same endpoints as that scope's G1 effect. No claim about individual writes
  26 having the entire instruction delta is made. -/
  27 theorem combined_token_writes7 (writes : Writes6) (exec : Exec6)
  28     (token key : solana_pubkey.Pubkey)
  29     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
  30     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  31     (signers ancestors : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
  32     (body : Execution21)
  33     (raw : Raw6 writes exec (.call ix infos signers before after true body))
  34     (program : ix.program_id = token) (domain : NonNative3 token (before key)) :
  35     EffectFold6 writes body before after ∧
  36     ∃ op, instructionOp3 (ix,ancestors) = some op ∧
  37       RawEffect3 op key (before key) (after key) := by
  38   have folded := endpoint_fold6 writes exec body raw.2.1
  39   rw [raw.2.2.1,raw.2.2.2] at folded
  40   exact ⟨folded,spl (ix,ancestors) before after key program domain raw.1⟩
  41 
  42 /-- Necessary local consequence of the adopted owner-only DATA-write rule.
  43 Here program is the immediate executing program, not an ancestor or root. -/
  44 def OwnerOnlyData7 (program : solana_pubkey.Pubkey)
  45     (before after : PhysicalAccountState) : Prop :=
  46   ∀ key, program ≠ (before key).copied_owner →
  47     (after key).copied_data = (before key).copied_data
  48 
  49 /-- Thread the immediate executing program through the raw syntax. Failed
  50 bodies are included in this diagnostic condition; rollback still uses post. -/
  51 def OwnerTrace7 (program : solana_pubkey.Pubkey) : Execution21 → Prop
  52   | .atom b a => OwnerOnlyData7 program b a
  53   | .seq a b => OwnerTrace7 program a ∧ OwnerTrace7 program b
  54   | .call ix _ _ _ _ _ body => OwnerTrace7 ix.program_id body
  55 
  56 /-- The local owner-only implication is valid WHEN ownership is known at
  57 this exact raw WRITE. Root-boundary ownership is a different proposition. -/
  58 theorem foreign_write_amount7 (program token key : solana_pubkey.Pubkey)
  59     (before after : PhysicalAccountState) (rule : OwnerOnlyData7 program before after)
  60     (owner : (before key).copied_owner = token) (foreign : program ≠ token) :
  61     vaultAmount1 (after key) = vaultAmount1 (before key) := by
  62   have same := rule key (by rw [owner]; exact foreign)
  63   simp only [vaultAmount1,same]
  64 
  65 /-- Replace ONLY program owners. All amount/configuration data bytes remain
  66 unchanged. This is abstract data, not a permitted runtime owner assignment. -/
  67 def ownerImage7 (owner : solana_pubkey.Pubkey) (state : PhysicalAccountState) : PhysicalAccountState :=
  68   fun key => { state key with copied_owner := owner }
  69 
  70 /-- AmountToUiAmount's G1 projection cannot distinguish its real read-only
  71 execution from this synthetic wholesale owner replacement. Non-Token calls
  72 are unconstrained by G1, and return the supplied endpoint. -/
  73 def ownerExec7 (token replacement : solana_pubkey.Pubkey)
  74     (endpoint : PhysicalAccountState) : Exec6 := fun ix before =>
  75   if ix.program_id = token then
  76     if ix.data.slice.val.head? = some (23#u8) ∧ ix.data.slice.val.length = 9
  77     then some (ownerImage7 replacement before) else none
  78   else some endpoint
  79 
  80 /-- FULL quantified amountEffect3 satisfier, not merely one selected effect.
  81 This proves that G1 contains no post-owner restriction. -/
  82 theorem ownerExec_amountEffect7 (token replacement : solana_pubkey.Pubkey)
  83     (endpoint : PhysicalAccountState) :
  84     AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (ownerExec7 token replacement endpoint) token := by
  85   intro r before after key program domain success
  86   simp only [ownerExec7,program,ite_true] at success
  87   split at success
  88   next guard =>
  89     cases Option.some.inj success
  90     obtain ⟨a,observed,bound⟩ := observed_bound3 (before key) domain.2.1
  91     refine ⟨.unchanged,readOnly_op3 r guard.1 guard.2,a,observed,bound,
  92       a,?_,bound,?_,?_⟩
  93     · exact observed
  94     · simp [movement3]
  95     · intro; rfl
  96   next => contradiction
  97 
  98 /-- Root boundary ownership can be identical while the raw WRITE predecessor
  99 has a different owner. The middle image is produced by the G1 satisfier above. -/
 100 theorem boundary_owner_not_prefix7 (token foreign key : solana_pubkey.Pubkey)
 101     (before after : PhysicalAccountState)
 102     (distinct : foreign ≠ token)
 103     (entry : (before key).copied_owner = token)
 104     (exit : (after key).copied_owner = token) :
 105     (before key).copied_owner = (after key).copied_owner ∧
 106     (ownerImage7 foreign before key).copied_owner ≠ token := by
 107   exact ⟨entry.trans exit.symm,distinct⟩
 108 
 109 /-- One Token child, followed by a direct raw write in the foreign caller.
 110 The Token child changes owners only. The caller's raw WRITE may change amount.
 111 No assertion that this tree is real validator execution is made. -/
 112 def ownershipGap7 (tokenIx foreignIx : solana_instruction.Instruction)
 113     (infos : Slice solana_account_info.AccountInfo) (foreign : solana_pubkey.Pubkey)
 114     (before after : PhysicalAccountState) : Execution21 :=
 115   .call foreignIx infos [] before after true
 116     (.seq (.call tokenIx infos [] before (ownerImage7 foreign before) true
 117       (.atom before (ownerImage7 foreign before)))
 118       (.atom (ownerImage7 foreign before) after))
 119 
 120 /-- Even the complete raw-tree relation plus the owner-only DATA-write rule
 121 and the full quantified G1 contract permit the synthetic tree. The omitted
 122 full SPL owner-transition semantics, not new trust, must exclude it. -/
 123 theorem ownership_gap_valid7 (token foreign : solana_pubkey.Pubkey)
 124     (tokenIx foreignIx : solana_instruction.Instruction)
 125     (infos : Slice solana_account_info.AccountInfo) (before after : PhysicalAccountState)
 126     (tokenProgram : tokenIx.program_id = token)
 127     (foreignProgram : foreignIx.program_id = foreign) (distinct : foreign ≠ token)
 128     (tag : tokenIx.data.slice.val.head? = some (23#u8))
 129     (length : tokenIx.data.slice.val.length = 9) :
 130     AspisContracts.RUNTIME_CUSTODY21.traceComplete6 (fun _ _ => True)
 131       (ownerExec7 token foreign after)
 132       (ownershipGap7 tokenIx foreignIx infos foreign before after)
 133       (ownershipGap7 tokenIx foreignIx infos foreign before after) ∧
 134     OwnerTrace7 foreign (ownershipGap7 tokenIx foreignIx infos foreign before after) := by
 135   constructor
 136   · refine ⟨rfl,?_,?_,rfl,rfl⟩
 137     · simp [Invoke6,ownerExec7,foreignProgram,distinct]
 138     · refine ⟨?_,True.intro,rfl⟩
 139       exact ⟨by simp [Invoke6,ownerExec7,tokenProgram,tag,length],True.intro,rfl,rfl⟩
 140   · constructor
 141     · intro key _; rfl
 142     · intro key impossible
 143       exact False.elim (impossible (foreignProgram.trans rfl))
 144 
 145 /-- G1's existing Initialized/non-native domain is met by the ONLY Token
 146 scope whenever it is met at entry. No Frozen coverage is asserted. -/
 147 theorem ownership_gap_domain7 (token foreign key : solana_pubkey.Pubkey)
 148     (tokenIx foreignIx : solana_instruction.Instruction)
 149     (infos : Slice solana_account_info.AccountInfo) (before after : PhysicalAccountState)
 150     (tokenProgram : tokenIx.program_id = token)
 151     (foreignProgram : foreignIx.program_id = foreign) (distinct : foreign ≠ token)
 152     (domain : NonNative3 token (before key)) :
 153     AmountDomain6 token key (ownershipGap7 tokenIx foreignIx infos foreign before after) := by
 154   simp [ownershipGap7,AmountDomain6,tokenProgram,foreignProgram,distinct,domain]
 155 
 156 /-- Raw amount projection is blind to arbitrary post-owner replacement for
 157 EVERY opcode, not just the read-only satisfier. -/
 158 theorem rawEffect_owner_blind7 (op : AmountOp3) (key owner : solana_pubkey.Pubkey)
 159     (before after : account_write.AccountCopyV1) :
 160     RawEffect3 op key before { after with copied_owner := owner } ↔
 161       RawEffect3 op key before after := by
 162   rfl
 163 
 164 /-- A receipt-only G1 step, with no raw WRITE alternative. Non-Token
 165 receipts contribute identity; Token receipts contribute their decoded effect.
 166 This is a relational fold and retains deletion as none. -/
 167 def ReceiptStep7 (token key : solana_pubkey.Pubkey) (r : Receipt1)
 168     (input output : Option Nat) : Prop :=
 169   if r.1.program_id = token then
 170     ∃ op b a, instructionOp3 r = some op ∧ RawEffect3 op key b a ∧
 171       vaultAmount1 b = input ∧ vaultAmount1 a = output
 172   else output = input
 173 
 174 def ReceiptFold7 (token key : solana_pubkey.Pubkey) :
 175     List Receipt1 → Option Nat → Option Nat → Prop
 176   | [], input, output => output = input
 177   | r :: rs, input, output => ∃ mid, ReceiptStep7 token key r input mid ∧
 178       ReceiptFold7 token key rs mid output
 179 
 180 /-- An unchanged G1 operation is identity on the amount observation. -/
 181 theorem unchanged_step7 (token key : solana_pubkey.Pubkey) (r : Receipt1)
 182     (input output : Option Nat)
 183     (kind : r.1.program_id ≠ token ∨ instructionOp3 r = some .unchanged)
 184     (step : ReceiptStep7 token key r input output) : output = input := by
 185   by_cases program : r.1.program_id = token
 186   · obtain ⟨op,b,a,decoded,effect,bin,aout⟩ := (if_pos program).mp step
 187     have readonly : instructionOp3 r = some .unchanged := kind.resolve_left (by simpa [program])
 188     have equal := Option.some.inj (decoded.symm.trans readonly)
 189     subst op
 190     obtain ⟨n,bn,_,m,am,_,balance,_⟩ := effect
 191     have nm : m = n := by simpa [movement3] using balance
 192     rw [← bin,← aout,bn,am,nm]
 193   · exact (if_neg program).mp step
 194 
 195 /-- A list of read-only or non-Token receipts cannot change amount. -/
 196 theorem readonly_fold7 (token key : solana_pubkey.Pubkey) (rs : List Receipt1)
 197     (readonly : ∀ r ∈ rs, r.1.program_id ≠ token ∨ instructionOp3 r = some .unchanged)
 198     (input output : Option Nat) (fold : ReceiptFold7 token key rs input output) : output = input := by
 199   induction rs generalizing input with
 200   | nil => exact fold
 201   | cons r rs ih =>
 202     obtain ⟨mid,first,tail⟩ := fold
 203     exact (ih (fun s mem => readonly s (List.mem_cons_of_mem _ mem)) mid tail).trans
 204       (unchanged_step7 token key r input mid (readonly r List.mem_cons_self) first)
 205 
 206 /-- Exact round-6 vault receipt traversal of the synthetic tree contains
 207 only the foreign parent and read-only Token child (if their metas touch key).
 208 The filter is unchanged; order and multiplicity are not replaced by a set. -/
 209 theorem gap_receipts_readonly7 (token foreign key : solana_pubkey.Pubkey)
 210     (tokenIx foreignIx : solana_instruction.Instruction)
 211     (infos : Slice solana_account_info.AccountInfo) (before after : PhysicalAccountState)
 212     (tokenProgram : tokenIx.program_id = token)
 213     (foreignProgram : foreignIx.program_id = foreign) (distinct : foreign ≠ token)
 214     (tag : tokenIx.data.slice.val.head? = some (23#u8))
 215     (length : tokenIx.data.slice.val.length = 9) :
 216     ∀ r ∈ receipts6 key (ownershipGap7 tokenIx foreignIx infos foreign before after),
 217       r.1.program_id ≠ token ∨ instructionOp3 r = some .unchanged := by
 218   intro r member
 219   obtain ⟨o,member,eq⟩ := List.mem_map.mp member
 220   have rawMember := (List.mem_filter.mp member).1
 221   simp only [ownershipGap7,occurrences6,ite_true,List.append_nil,List.cons_append,
 222     List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at rawMember
 223   rcases rawMember with rfl | rfl
 224   · subst r
 225     exact Or.inl (foreignProgram.trans_ne distinct)
 226   · subst r
 227     exact Or.inr (readOnly_op3 _ tag length)
 228 
 229 /-- Explicit obstruction to the proposed inference FROM THE CURRENT RAW/G1
 230 PROJECTIONS. All G1 steps in the exact vault receipt list are identity, while
 231 the foreign raw WRITE can have any supplied different endpoint amount.
 232 Together with ownership_gap_valid7, ownership_gap_domain7, and
 233 ownerExec_amountEffect7 this is a nonvacuous interface countermodel.
 234 It is NOT an actual SPL/runtime counterexample or a release finding. -/
 235 theorem gap_not_receipt_fold7 (token foreign key : solana_pubkey.Pubkey)
 236     (tokenIx foreignIx : solana_instruction.Instruction)
 237     (infos : Slice solana_account_info.AccountInfo) (before after : PhysicalAccountState)
 238     (tokenProgram : tokenIx.program_id = token)
 239     (foreignProgram : foreignIx.program_id = foreign) (distinct : foreign ≠ token)
 240     (tag : tokenIx.data.slice.val.head? = some (23#u8))
 241     (length : tokenIx.data.slice.val.length = 9)
 242     (changed : vaultAmount1 (after key) ≠ vaultAmount1 (before key)) :
 243     ¬ ReceiptFold7 token key
 244       (receipts6 key (ownershipGap7 tokenIx foreignIx infos foreign before after))
 245       (vaultAmount1 (before key)) (vaultAmount1 (after key)) := by
 246   intro fold
 247   exact changed (readonly_fold7 token key _
 248     (gap_receipts_readonly7 token foreign key tokenIx foreignIx infos before after
 249       tokenProgram foreignProgram distinct tag length) _ _ fold)
 250 
 251 /-- Root13's accepted operational package does not inspect the raw child
 252 body either. This retains ALL its source/runtime premises; it does not
 253 manufacture an actual successful source call or a validator instance.
 254 Consequently its boundary conclusions alone cannot exclude ownershipGap7. -/
 255 theorem root_body_irrelevant7 (pool token mint pda key : solana_pubkey.Pubkey)
 256     (initial : account_write.AccountCopyV1)
 257     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
 258     (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
 259     (success : Bool) (first second : Execution21) (events : List Step11) :
 260     VaultConfig.Sequence13.Root13 pool token mint pda key initial
 261       (.call ix infos signers before after success first) events →
 262     VaultConfig.Sequence13.Root13 pool token mint pda key initial
 263       (.call ix infos signers before after success second) events := by
 264   intro source
 265   cases source with
 266   | terminal => apply VaultConfig.Sequence13.Root13.terminal <;> assumption
 267   | handler => apply VaultConfig.Sequence13.Root13.handler <;> assumption
 268   | nonPool => apply VaultConfig.Sequence13.Root13.nonPool <;> assumption
 269 
 270 set_option pp.fullNames true
 271 set_option pp.piBinderNames true
 272 #check @root_body_irrelevant7
 273 #check @combined_token_writes7
 274 #check @foreign_write_amount7
 275 #check @ownerExec_amountEffect7
 276 #check @boundary_owner_not_prefix7
 277 #check @ownership_gap_valid7
 278 #check @ownership_gap_domain7
 279 #check @rawEffect_owner_blind7
 280 #check @unchanged_step7
 281 #check @readonly_fold7
 282 #check @gap_receipts_readonly7
 283 #check @gap_not_receipt_fold7
 284 #print axioms root_body_irrelevant7
 285 #print axioms combined_token_writes7
 286 #print axioms foreign_write_amount7
 287 #print axioms ownerExec_amountEffect7
 288 #print axioms boundary_owner_not_prefix7
 289 #print axioms ownership_gap_valid7
 290 #print axioms ownership_gap_domain7
 291 #print axioms rawEffect_owner_blind7
 292 #print axioms unchanged_step7
 293 #print axioms readonly_fold7
 294 #print axioms gap_receipts_readonly7
 295 #print axioms gap_not_receipt_fold7
 296 end AspisRefine.Pool.VaultCons.Write7
 297 end
```

## Final elaborated statements and axioms

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
2bdf4fdbfd1a143172724594343809e6ae3e1465194e164014f93d5b0d2ce64f  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultWriteReduction7.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultWriteReduction7.lean:186:48: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultWriteReduction7.lean:187:80: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp [program]

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultWriteReduction7.lean:193:11: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultWriteReduction7.lean:212:5: warning: Variable name `tokenProgram` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _tokenProgram

Note: This linter can be disabled with `set_option linter.unusedVariables false`
AspisRefine.Pool.VaultCons.Write7.root_body_irrelevant7 : ∀ (pool token mint pda key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (ix : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  (before after : AspisX2.PhysicalAccountState) (success : Bool) (first second : AspisRefine.Payment.Execution21)
  (events : List AspisRefine.Pool.VaultConfig.Split11.Step11),
  AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial
      (AspisRefine.Payment.Execution21.call ix infos signers before after success first) events →
    AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial
      (AspisRefine.Payment.Execution21.call ix infos signers before after success second) events
AspisRefine.Pool.VaultCons.Write7.combined_token_writes7 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (token key : solana_pubkey.Pubkey)
  (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token) (ix : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (signers ancestors : List solana_pubkey.Pubkey)
  (before after : AspisX2.PhysicalAccountState) (body : AspisRefine.Payment.Execution21)
  (raw :
    AspisRefine.Pool.VaultCons.Trace6.Raw6 writes exec
      (AspisRefine.Payment.Execution21.call ix infos signers before after Bool.true body))
  (program : ix.program_id = token) (domain : AspisRefine.Pool.VaultCons.NonNative3 token (before key)),
  AspisRefine.Pool.VaultCons.Trace6.EffectFold6 writes body before after ∧
    ∃ op,
      AspisRefine.Pool.VaultCons.instructionOp3 (ix, ancestors) = Option.some op ∧
        AspisRefine.Pool.VaultCons.RawEffect3 op key (before key) (after key)
AspisRefine.Pool.VaultCons.Write7.foreign_write_amount7 : ∀ (program token key : solana_pubkey.Pubkey)
  (before after : AspisX2.PhysicalAccountState)
  (rule : AspisRefine.Pool.VaultCons.Write7.OwnerOnlyData7 program before after)
  (owner : (before key).copied_owner = token) (foreign : program ≠ token),
  AspisRefine.Pool.VaultCons.vaultAmount1 (after key) = AspisRefine.Pool.VaultCons.vaultAmount1 (before key)
AspisRefine.Pool.VaultCons.Write7.ownerExec_amountEffect7 : ∀ (token replacement : solana_pubkey.Pubkey)
  (endpoint : AspisX2.PhysicalAccountState),
  AspisContracts.SPL_LEGACY_EXEC21.amountEffect3
    (AspisRefine.Pool.VaultCons.Write7.ownerExec7 token replacement endpoint) token
AspisRefine.Pool.VaultCons.Write7.boundary_owner_not_prefix7 : ∀ (token foreign key : solana_pubkey.Pubkey)
  (before after : AspisX2.PhysicalAccountState) (distinct : foreign ≠ token) (entry : (before key).copied_owner = token)
  (exit : (after key).copied_owner = token),
  (before key).copied_owner = (after key).copied_owner ∧
    (AspisRefine.Pool.VaultCons.Write7.ownerImage7 foreign before key).copied_owner ≠ token
AspisRefine.Pool.VaultCons.Write7.ownership_gap_valid7 : ∀ (token foreign : solana_pubkey.Pubkey)
  (tokenIx foreignIx : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (before after : AspisX2.PhysicalAccountState)
  (tokenProgram : tokenIx.program_id = token) (foreignProgram : foreignIx.program_id = foreign)
  (distinct : foreign ≠ token) (tag : (↑tokenIx.data.slice).head? = Option.some 23#u8)
  (length : (↑tokenIx.data.slice).length = 9),
  AspisContracts.RUNTIME_CUSTODY21.traceComplete6 (fun x x_1 => True)
      (AspisRefine.Pool.VaultCons.Write7.ownerExec7 token foreign after)
      (AspisRefine.Pool.VaultCons.Write7.ownershipGap7 tokenIx foreignIx infos foreign before after)
      (AspisRefine.Pool.VaultCons.Write7.ownershipGap7 tokenIx foreignIx infos foreign before after) ∧
    AspisRefine.Pool.VaultCons.Write7.OwnerTrace7 foreign
      (AspisRefine.Pool.VaultCons.Write7.ownershipGap7 tokenIx foreignIx infos foreign before after)
AspisRefine.Pool.VaultCons.Write7.ownership_gap_domain7 : ∀ (token foreign key : solana_pubkey.Pubkey)
  (tokenIx foreignIx : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (before after : AspisX2.PhysicalAccountState)
  (tokenProgram : tokenIx.program_id = token) (foreignProgram : foreignIx.program_id = foreign)
  (distinct : foreign ≠ token) (domain : AspisRefine.Pool.VaultCons.NonNative3 token (before key)),
  AspisRefine.Pool.VaultCons.Trace6.AmountDomain6 token key
    (AspisRefine.Pool.VaultCons.Write7.ownershipGap7 tokenIx foreignIx infos foreign before after)
AspisRefine.Pool.VaultCons.Write7.rawEffect_owner_blind7 : ∀ (op : AspisRefine.Pool.VaultCons.AmountOp3)
  (key owner : solana_pubkey.Pubkey) (before after : AspisX2.account_write.AccountCopyV1),
  AspisRefine.Pool.VaultCons.RawEffect3 op key before
      { copied_owner := owner, copied_lamports := after.copied_lamports, copied_data := after.copied_data } ↔
    AspisRefine.Pool.VaultCons.RawEffect3 op key before after
AspisRefine.Pool.VaultCons.Write7.unchanged_step7 : ∀ (token key : solana_pubkey.Pubkey)
  (r : AspisRefine.Pool.VaultCons.Receipt1) (input output : Option ℕ)
  (kind :
    r.1.program_id ≠ token ∨
      AspisRefine.Pool.VaultCons.instructionOp3 r = Option.some AspisRefine.Pool.VaultCons.AmountOp3.unchanged)
  (step : AspisRefine.Pool.VaultCons.Write7.ReceiptStep7 token key r input output), output = input
AspisRefine.Pool.VaultCons.Write7.readonly_fold7 : ∀ (token key : solana_pubkey.Pubkey)
  (rs : List AspisRefine.Pool.VaultCons.Receipt1)
  (readonly :
    ∀ r ∈ rs,
      r.1.program_id ≠ token ∨
        AspisRefine.Pool.VaultCons.instructionOp3 r = Option.some AspisRefine.Pool.VaultCons.AmountOp3.unchanged)
  (input output : Option ℕ) (fold : AspisRefine.Pool.VaultCons.Write7.ReceiptFold7 token key rs input output),
  output = input
AspisRefine.Pool.VaultCons.Write7.gap_receipts_readonly7 : ∀ (token foreign key : solana_pubkey.Pubkey)
  (tokenIx foreignIx : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (before after : AspisX2.PhysicalAccountState)
  (tokenProgram : tokenIx.program_id = token) (foreignProgram : foreignIx.program_id = foreign)
  (distinct : foreign ≠ token) (tag : (↑tokenIx.data.slice).head? = Option.some 23#u8)
  (length : (↑tokenIx.data.slice).length = 9),
  ∀
    r ∈
      AspisRefine.Pool.VaultCons.Trace6.receipts6 key
        (AspisRefine.Pool.VaultCons.Write7.ownershipGap7 tokenIx foreignIx infos foreign before after),
    r.1.program_id ≠ token ∨
      AspisRefine.Pool.VaultCons.instructionOp3 r = Option.some AspisRefine.Pool.VaultCons.AmountOp3.unchanged
AspisRefine.Pool.VaultCons.Write7.gap_not_receipt_fold7 : ∀ (token foreign key : solana_pubkey.Pubkey)
  (tokenIx foreignIx : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (before after : AspisX2.PhysicalAccountState)
  (tokenProgram : tokenIx.program_id = token) (foreignProgram : foreignIx.program_id = foreign)
  (distinct : foreign ≠ token) (tag : (↑tokenIx.data.slice).head? = Option.some 23#u8)
  (length : (↑tokenIx.data.slice).length = 9)
  (changed :
    AspisRefine.Pool.VaultCons.vaultAmount1 (after key) ≠ AspisRefine.Pool.VaultCons.vaultAmount1 (before key)),
  ¬AspisRefine.Pool.VaultCons.Write7.ReceiptFold7 token key
      (AspisRefine.Pool.VaultCons.Trace6.receipts6 key
        (AspisRefine.Pool.VaultCons.Write7.ownershipGap7 tokenIx foreignIx infos foreign before after))
      (AspisRefine.Pool.VaultCons.vaultAmount1 (before key)) (AspisRefine.Pool.VaultCons.vaultAmount1 (after key))
'AspisRefine.Pool.VaultCons.Write7.root_body_irrelevant7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultCons.Write7.combined_token_writes7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Write7.foreign_write_amount7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Write7.ownerExec_amountEffect7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Write7.boundary_owner_not_prefix7' depends on axioms: [propext, solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Write7.ownership_gap_valid7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Write7.ownership_gap_domain7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Write7.rawEffect_owner_blind7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Write7.unchanged_step7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Write7.readonly_fold7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Write7.gap_receipts_readonly7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Write7.gap_not_receipt_fold7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```
