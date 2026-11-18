# Round 7: corrected statement retained exactly

The full expanded round-6 premise census remains
[BORROW-FIX-ROUND6-20261118-evidence/PREMISES.md](../BORROW-FIX-ROUND6-20261118-evidence/PREMISES.md).
No premise is added, removed or weakened in layer2_proved7. All inputs in the
following inherited definitions are P physical/domain statements. The source
and trust interpretation duties for deriving them are Layer 1 duties in LAYER1.md.

The failed data clause is backed by OWNER-DECISIONS-20261118 item 10
(future-version bebf747e077): “A failed transaction changes nothing, except
that the fee is still taken from the account that pays it, and, if the
transaction used a durable nonce, that nonce account is advanced. No other
account changes, and no account changes owner. (The fee payer and a nonce
account are always System-owned accounts.)” On the selected Token-owned
vault domain it can be neither fee payer nor nonce account.

The committed-call-success clause is backed by RuntimeErrorAborts, owner item 9
(future-version a03e93b9580): “if an invoked program ends in an error, the
transaction fails; control does not return to the calling program.”
RuntimeAtomic6 is superseded and is not applied. AspisStateRuntime6 is untouched.

## Full inherited definitions, exactly as consumed

The Scope4/TokenEffects4 predicates use the original AmountOp3, instructionOp3,
RawEffect3 and movement3, with full alternatives in AspisVaultAmountEffect3.lean
and the retained round-6 SOURCE-INPUTS.md. Account data width is exact 165;
missing/closed data is not reinterpreted as a surviving zero amount.

```lean
def Frames4 (pool token key : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom b a => (a key).copied_data = (b key).copied_data
  | .seq a b => Frames4 pool token key ancestors a ∧ Frames4 pool token key ancestors b
  | .call ix _ _ _ _ success body =>
      success = true → ix.program_id ≠ token →
      (ix.program_id = pool → ancestors = []) →
      Frames4 pool token key (ancestors ++ [ix.program_id]) body

/-- Physical endpoint linkage, independent of source functions and outcomes. -/
def Endpoints4 (pool token : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => a.post = b.pre ∧ Endpoints4 pool token ancestors a ∧ Endpoints4 pool token ancestors b
  | .call ix _ _ b a success body =>
      success = true → ix.program_id ≠ token →
      (ix.program_id = pool → ancestors = []) →
      body.pre = b ∧ body.post = a ∧ Endpoints4 pool token (ancestors ++ [ix.program_id]) body

/-- Direct physical nested rejection. No global stack-height observation.
The actual tree path, including non-Pool ancestors, determines nesting. -/
def Nested4 (pool token : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => Nested4 pool token ancestors a ∧ Nested4 pool token ancestors b
  | .call ix _ _ _ _ success body =>
      (ix.program_id = pool → ancestors ≠ [] → success = false) ∧
      (success = true → ix.program_id ≠ token →
        Nested4 pool token (ancestors ++ [ix.program_id]) body)

/-- Selected successful Token occurrence, its own before and after.
This is amountEffectAt's physical consequent specialized to the selected vault;
there is no exec function, no source success equation and no alternate before.
The post width excludes treating a closed account as a surviving zero. -/
def TokenEffects4 (pool token key : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => TokenEffects4 pool token key ancestors a ∧ TokenEffects4 pool token key ancestors b
  | .call ix _ _ b a success body =>
      (ix.program_id = token → success = true →
        NonNative3 token (b key) ∧ (a key).copied_data.deref.val.length = 165 ∧
        ∃ op, instructionOp3 (ix,ancestors) = some op ∧ RawEffect3 op key (b key) (a key)) ∧
      (success = true → ix.program_id ≠ token →
        (ix.program_id = pool → ancestors = []) →
        TokenEffects4 pool token key (ancestors ++ [ix.program_id]) body)

/-- Physical classification of this occurrence, before any summation.
Pool instructions have source-allowed transfer/unchanged opcodes. A foreign
Token occurrence has zero raw debit: this is the one-execution custody/signer
exclusion obligation, NOT an assumed root or transaction balance equation. -/
def Scope4 (pool token key : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => Scope4 pool token key ancestors a ∧ Scope4 pool token key ancestors b
  | .call ix _ _ _ _ success body =>
      (ix.program_id = token → success = true → ∀ op,
        instructionOp3 (ix,ancestors) = some op →
        (pool ∈ ancestors → (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged) ∧
        (pool ∉ ancestors → (movement3 key op).2 = 0)) ∧
      (success = true → ix.program_id ≠ token →
        (ix.program_id = pool → ancestors = []) →
        Scope4 pool token key (ancestors ++ [ix.program_id]) body)

/-- All premises are local physical statements. No invariant/conservation
conclusion is stored. Failed transaction flow is empty, never its attempted log. -/
def PhysicalTransaction4 (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  (t.1.entry key).copied_data = (t.1.before key).copied_data ∧
  if t.1.committed then
    t.1.instructions = t.2.map Prod.fst ∧
    Thread21 t.1.instructions t.1.entry t.1.tentative ∧
    rss = t.2.map (fun r => scopedReceipts16 token [] r.1) ∧
    ∀ r ∈ t.2, r.1.RootSuccess ∧ Endpoints4 pool token [] r.1 ∧
      Frames4 pool token key [] r.1 ∧ Nested4 pool token [] r.1 ∧
      TokenEffects4 pool token key [] r.1 ∧ Scope4 pool token key [] r.1
  else rss = []

/-- Exactly the old physical solvency conclusion, with unchanged observers,
sequenceSum17, deposits16 and debits16. Failed transactions may now occur. -/
def SolvencyConclusion4 (pool token key : solana_pubkey.Pubkey)
    (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
  ∃ aBase aEnd : Nat,
    vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
    aBase + sequenceSum17 (deposits16 pool token key) observations ≤
      aEnd + sequenceSum17 (debits16 pool token key) observations

def AllCallsSucceeded : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => AllCallsSucceeded a ∧ AllCallsSucceeded b
  | .call _ _ _ _ _ success body => success = true ∧ AllCallsSucceeded body

/-- Rollback relation projected on selected account DATA, permitting fee/nonce effects. -/
def PhysicalTransaction (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  PhysicalTransaction4 pool token key t rss ∧
  (t.1.committed = false →
    (t.1.rolledBack key).copied_data = (t.1.before key).copied_data) ∧
  (t.1.committed = true → ∀ e ∈ t.1.instructions, AllCallsSucceeded e)

def Layer2Statement : Prop :=
  ∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (ts : List ObservedTransaction13) (observations : Observations1)
    (before after : PhysicalAccountState),
    initial.copied_data.deref.val.length = 165 →
    before key = initial → Transactions13 ts before after →
    List.Forall₂ (PhysicalTransaction pool token key) ts observations →
    SolvencyConclusion4 pool token key observations before after

```

The `Layer2Statement` alias above is the complete statement of
AspisRefine.BorrowFix7Proof.layer2_proved7. Before/after: every binder,
quantifier, physical carrier and the entire conclusion is identical to corrected
round 6. The difference is a proof, not a new security contract.

The final B has SDK key bytes as its only external Prop antecedent, existentially
chooses eight distinct keys, and universally quantifies ten AccountInfo slices.
There is no slice length/key hypothesis: NONE of these physical predicates reads
a supplied AccountInfo. Full B/teeth/helper statements with all binders and line
numbers are in STATEMENTS.md. No Rc/RefCell inhabitation is asserted. S2-ENTRY's
prose supplies actual handles; their inhabitation remains an opaque emitted-type
fact, not a new contract or a Lean construction here.
