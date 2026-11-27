import AspisVaultSequenceSolvency17

/-! Round 4, A only. Physical Layer 2 statement, NOT a proved solvency theorem.
The lead's Layer 1 / Layer 2 / join architecture is a proposal to the owner.
No emitted external FUNCTION occurs in these definitions. The old amount
observer, receipt decoder and D/W/U sums and their carriers are unchanged.
The unconditional changing-transfer satisfier must precede any proof. -/
noncomputable section
namespace AspisRefine.BorrowFix4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17
open AspisRefine.Pool.VaultConfig.Sequence13
attribute [local instance] Classical.propDecidable

/-- Selected vault data frames; atoms describe direct writes, not callees.
Token calls are summarized once. Failed scopes suppress tentative descendants.
A nested Pool scope is handled ONLY by Nested4, never by assuming its body safe. -/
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

/-- A statement to be proved AFTER the unconditional joint satisfier and teeth.
Initial width is the amount observer's physical post-initialization domain;
canonicality/custody/entry reads are Layer 1 duties for deriving Scope4/frames,
not opaque-function hypotheses on a sequence. -/
def Layer2Statement4 : Prop :=
  ∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (ts : List ObservedTransaction13) (observations : Observations1)
    (before after : PhysicalAccountState),
    initial.copied_data.deref.val.length = 165 →
    before key = initial → Transactions13 ts before after →
    List.Forall₂ (PhysicalTransaction4 pool token key) ts observations →
    SolvencyConclusion4 pool token key observations before after

#print Layer2Statement4
#print PhysicalTransaction4
#print axioms Layer2Statement4
end AspisRefine.BorrowFix4
end
