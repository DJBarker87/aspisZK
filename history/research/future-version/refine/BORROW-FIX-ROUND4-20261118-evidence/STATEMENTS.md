# Round 4 exact source and statement appendix
All paths below are additions. Line numbers belong to the source bytes hashed here. Full statements include every binder and definition used to interpret the local interface. No complete runtime refinement is claimed.

## docs/research/future-version/lean/refine/AspisVaultPhysicalStatement4.lean
SHA256 cb837375f6f51b0af6ce28e68a1d17b973233bf3eeba24586b77d82c98ea278c
```lean
   1  import AspisVaultSequenceSolvency17
   2
   3  /-! Round 4, A only. Physical Layer 2 statement, NOT a proved solvency theorem.
   4  The lead's Layer 1 / Layer 2 / join architecture is a proposal to the owner.
   5  No emitted external FUNCTION occurs in these definitions. The old amount
   6  observer, receipt decoder and D/W/U sums and their carriers are unchanged.
   7  The unconditional changing-transfer satisfier must precede any proof. -/
   8  noncomputable section
   9  namespace AspisRefine.BorrowFix4
  10  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  11  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  12  open AspisRefine.Pool.VaultCons.Sequence17
  13  open AspisRefine.Pool.VaultConfig.Sequence13
  14  attribute [local instance] Classical.propDecidable
  15
  16  /-- Selected vault data frames; atoms describe direct writes, not callees.
  17  Token calls are summarized once. Failed scopes suppress tentative descendants.
  18  A nested Pool scope is handled ONLY by Nested4, never by assuming its body safe. -/
  19  def Frames4 (pool token key : solana_pubkey.Pubkey)
  20      (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  21    | .atom b a => (a key).copied_data = (b key).copied_data
  22    | .seq a b => Frames4 pool token key ancestors a ∧ Frames4 pool token key ancestors b
  23    | .call ix _ _ _ _ success body =>
  24        success = true → ix.program_id ≠ token →
  25        (ix.program_id = pool → ancestors = []) →
  26        Frames4 pool token key (ancestors ++ [ix.program_id]) body
  27
  28  /-- Physical endpoint linkage, independent of source functions and outcomes. -/
  29  def Endpoints4 (pool token : solana_pubkey.Pubkey)
  30      (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  31    | .atom _ _ => True
  32    | .seq a b => a.post = b.pre ∧ Endpoints4 pool token ancestors a ∧ Endpoints4 pool token ancestors b
  33    | .call ix _ _ b a success body =>
  34        success = true → ix.program_id ≠ token →
  35        (ix.program_id = pool → ancestors = []) →
  36        body.pre = b ∧ body.post = a ∧ Endpoints4 pool token (ancestors ++ [ix.program_id]) body
  37
  38  /-- Direct physical nested rejection. No global stack-height observation.
  39  The actual tree path, including non-Pool ancestors, determines nesting. -/
  40  def Nested4 (pool token : solana_pubkey.Pubkey)
  41      (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  42    | .atom _ _ => True
  43    | .seq a b => Nested4 pool token ancestors a ∧ Nested4 pool token ancestors b
  44    | .call ix _ _ _ _ success body =>
  45        (ix.program_id = pool → ancestors ≠ [] → success = false) ∧
  46        (success = true → ix.program_id ≠ token →
  47          Nested4 pool token (ancestors ++ [ix.program_id]) body)
  48
  49  /-- Selected successful Token occurrence, its own before and after.
  50  This is amountEffectAt's physical consequent specialized to the selected vault;
  51  there is no exec function, no source success equation and no alternate before.
  52  The post width excludes treating a closed account as a surviving zero. -/
  53  def TokenEffects4 (pool token key : solana_pubkey.Pubkey)
  54      (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  55    | .atom _ _ => True
  56    | .seq a b => TokenEffects4 pool token key ancestors a ∧ TokenEffects4 pool token key ancestors b
  57    | .call ix _ _ b a success body =>
  58        (ix.program_id = token → success = true →
  59          NonNative3 token (b key) ∧ (a key).copied_data.deref.val.length = 165 ∧
  60          ∃ op, instructionOp3 (ix,ancestors) = some op ∧ RawEffect3 op key (b key) (a key)) ∧
  61        (success = true → ix.program_id ≠ token →
  62          (ix.program_id = pool → ancestors = []) →
  63          TokenEffects4 pool token key (ancestors ++ [ix.program_id]) body)
  64
  65  /-- Physical classification of this occurrence, before any summation.
  66  Pool instructions have source-allowed transfer/unchanged opcodes. A foreign
  67  Token occurrence has zero raw debit: this is the one-execution custody/signer
  68  exclusion obligation, NOT an assumed root or transaction balance equation. -/
  69  def Scope4 (pool token key : solana_pubkey.Pubkey)
  70      (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  71    | .atom _ _ => True
  72    | .seq a b => Scope4 pool token key ancestors a ∧ Scope4 pool token key ancestors b
  73    | .call ix _ _ _ _ success body =>
  74        (ix.program_id = token → success = true → ∀ op,
  75          instructionOp3 (ix,ancestors) = some op →
  76          (pool ∈ ancestors → (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged) ∧
  77          (pool ∉ ancestors → (movement3 key op).2 = 0)) ∧
  78        (success = true → ix.program_id ≠ token →
  79          (ix.program_id = pool → ancestors = []) →
  80          Scope4 pool token key (ancestors ++ [ix.program_id]) body)
  81
  82  /-- All premises are local physical statements. No invariant/conservation
  83  conclusion is stored. Failed transaction flow is empty, never its attempted log. -/
  84  def PhysicalTransaction4 (pool token key : solana_pubkey.Pubkey)
  85      (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  86    (t.1.entry key).copied_data = (t.1.before key).copied_data ∧
  87    if t.1.committed then
  88      t.1.instructions = t.2.map Prod.fst ∧
  89      Thread21 t.1.instructions t.1.entry t.1.tentative ∧
  90      rss = t.2.map (fun r => scopedReceipts16 token [] r.1) ∧
  91      ∀ r ∈ t.2, r.1.RootSuccess ∧ Endpoints4 pool token [] r.1 ∧
  92        Frames4 pool token key [] r.1 ∧ Nested4 pool token [] r.1 ∧
  93        TokenEffects4 pool token key [] r.1 ∧ Scope4 pool token key [] r.1
  94    else rss = []
  95
  96  /-- Exactly the old physical solvency conclusion, with unchanged observers,
  97  sequenceSum17, deposits16 and debits16. Failed transactions may now occur. -/
  98  def SolvencyConclusion4 (pool token key : solana_pubkey.Pubkey)
  99      (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
 100    ∃ aBase aEnd : Nat,
 101      vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
 102      aBase + sequenceSum17 (deposits16 pool token key) observations ≤
 103        aEnd + sequenceSum17 (debits16 pool token key) observations
 104
 105  /-- A statement to be proved AFTER the unconditional joint satisfier and teeth.
 106  Initial width is the amount observer's physical post-initialization domain;
 107  canonicality/custody/entry reads are Layer 1 duties for deriving Scope4/frames,
 108  not opaque-function hypotheses on a sequence. -/
 109  def Layer2Statement4 : Prop :=
 110    ∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 111      (ts : List ObservedTransaction13) (observations : Observations1)
 112      (before after : PhysicalAccountState),
 113      initial.copied_data.deref.val.length = 165 →
 114      before key = initial → Transactions13 ts before after →
 115      List.Forall₂ (PhysicalTransaction4 pool token key) ts observations →
 116      SolvencyConclusion4 pool token key observations before after
 117
 118  #print Layer2Statement4
 119  #print PhysicalTransaction4
 120  #print axioms Layer2Statement4
 121  end AspisRefine.BorrowFix4
 122  end
```

## docs/research/future-version/lean/refine/AspisVaultPhysicalPreflight4.lean
SHA256 a86b32aec3c95025ee153394b52115a720fe0b139d0a3287725c46679eedc6d9
```lean
   1  import AspisVaultPhysicalStatement4
   2
   3  /-! B preflight diagnostic, NOT a Layer 2 solvency proof or a joint satisfier.
   4  A changing physical transfer requires two distinct values of the emitted opaque
   5  key type. The interface declares that TYPE but does not prove its cardinality.
   6  The singleton test is a logical diagnostic, not an assertion about real Pubkeys.
   7  No emitted external FUNCTION is used in any statement or proof below. -/
   8  noncomputable section
   9  namespace AspisRefine.BorrowFix4
  10  open Aeneas Aeneas.Std AspisX2
  11  open AspisRefine.Pool.VaultCons
  12
  13  /-- Necessary subcase of the requested deposit/withdrawal witness. It has no
  14  emitted function or computation-success hypothesis. Its existence is NOT proved. -/
  15  def ChangingTransfer4 : Prop :=
  16    ∃ (src dst key : solana_pubkey.Pubkey) (n : Nat)
  17      (before after : account_write.AccountCopyV1),
  18      RawEffect3 (.transfer src dst n) key before after ∧
  19        vaultAmount1 after ≠ vaultAmount1 before
  20
  21  /-- Apply the old round-4 physical lemma; do not re-prove its byte accounting. -/
  22  theorem changing_transfer_requires_distinct4
  23      (src dst key : solana_pubkey.Pubkey) (n : Nat)
  24      (before after : account_write.AccountCopyV1)
  25      (raw : RawEffect3 (.transfer src dst n) key before after)
  26      (changed : vaultAmount1 after ≠ vaultAmount1 before) : src ≠ dst := by
  27    intro equal
  28    subst dst
  29    exact changed (zero_movement_observation4 (.transfer src src n) key before after raw
  30      (by simp [movement3]) (by simp))
  31
  32  /-- Any unconditional satisfier of the named changing-transfer subcase must
  33  in particular prove this carrier cardinality fact, not assume it as a binder. -/
  34  theorem changing_witness_requires_two_keys4 (witness : ChangingTransfer4) :
  35      ∃ x y : solana_pubkey.Pubkey, x ≠ y := by
  36    obtain ⟨src,dst,key,n,b,a,raw,changed⟩ := witness
  37    exact ⟨src,dst,changing_transfer_requires_distinct4 src dst key n b a raw changed⟩
  38
  39  /-- Test the bare carrier's singleton interpretation. This hypothesis is a
  40  DIAGNOSTIC test domain, never a premise of the requested positive theorem.
  41  No assertion that the actual key type is singleton is made. -/
  42  theorem singleton_carrier_stop4
  43      (singleton : ∀ x y : solana_pubkey.Pubkey, x = y) : ¬ ChangingTransfer4 := by
  44    intro witness
  45    obtain ⟨x,y,different⟩ := changing_witness_requires_two_keys4 witness
  46    exact different (singleton x y)
  47
  48  #print ChangingTransfer4
  49  #print axioms ChangingTransfer4
  50  #print axioms changing_transfer_requires_distinct4
  51  #print axioms changing_witness_requires_two_keys4
  52  #print axioms singleton_carrier_stop4
  53  end AspisRefine.BorrowFix4
  54  end
```
