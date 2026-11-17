# STATE round 4 — stop at incomplete physical operation coverage

Status: target not yet established.

To zk-73, 17 November 2026. The requested conditional single-call marker
post-state theorem is **not delivered**. The 209-byte endpoint remains
unexcluded by the two exact proposed interfaces. Per the round-4 stop rule,
this pass stops at that obstruction. MARKER-SIZE is neither assumed nor derived.

Merged `future-version` first, fast-forwarding branch `aspis/state-20261117`
from `567ddbd7815` to `af518e34caa`. Read the prior prompts at
`/Users/dominic/aspis-lead-infra/prompts/state-{1,2,3}.txt` and their common rules.

## Exactly which hypotheses fail to exclude 209 bytes

**RuntimeCpi_children28 — proposed (P1-ACC), unadopted:** its only conclusion
is equality of immediate children. Since `directCalls22 (.atom before after) = []`,
a trailing atom does not change that equality, even with the exact nonempty
terminal log retained.

**RuntimePersistence-WriteOccurrence29 — proposed (P1-ACC), unadopted:** its
first conjunct identifies `ReachedSuccessfulWrite` with existence of `WriteStep`;
its second constrains those steps only. Neither says every physical atom is
such a step, or that every other step preserves accounts. Neither identifies
the last write's observation with the selected root's exit. Its boundary record
explicitly leaves exhaustive source-operation coverage and account-preserving
pure steps to a source bridge.

Concretely, retain a successful body's exact CPI children and actual reached
write observations. Replace its body `b` by `.seq b (.atom b.post a)` and its
root's tentative endpoint by `a`. The definitions give:

```text
directCalls22 (.seq b (.atom b.post a))
  = directCalls22 b ++ [] = directCalls22 b
(.seq b (.atom b.post a)).pre = b.pre
(.seq b (.atom b.post a)).post = a
```

The added sequence has matching internal endpoints. All existing CPI frames,
returned copies and reached-write observations can stay unchanged, so the
`copyOneState` and `poolWriteData` facts at those occurrences do not constrain
`a`. SourceCall21 retains its source-success equation. A single committed root
can thread to `a` under the open atom/invoke interpretation. Choosing the
round-3 `sizedState program 209 ...` for `a` preserves the size obstruction.
The extra atom need not be a direct-write boundary, so neither proposal rejects
it. The missing obligation is operational coverage, not a new runtime permission
to resize a marker.

This is a **structural interface argument**, not a freshly compiled joint
countermodel. The original round-3 empty-child witness does **not** automatically
satisfy children28: it is excluded when the source log is nonempty. What
survives is the arbitrary trailing endpoint after retaining the exact children.
No claim is made that this suffix is reached by Rust or admitted by actual
validator semantics. The proposed write relations must still be tied to actual
execution, exactly as P1-ACC requires; they are not instantiated as empty or
synthetic satisfiers here. No compiled source resize witness or joint actual
runtime satisfiability result is claimed.

## Exact proposed hypotheses

The following sections reproduce the proposals without strengthening or
restating their formulas. They remain proposed (P1-ACC), unadopted.

### RuntimeCpi_children28

Copied verbatim from the Lean contract:

```lean
def _root_.AspisContracts.RuntimeCpi.children28 {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime : R)
    (frames : CallRecord R → FrameData) (root : Execution21) : Prop :=
  ∀ answer after log,
    pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent
      (runtime,[]) = .ok (answer,(after,log)) →
    rootChildren root = log.map (frameCall frames)
```

FrameData is data, not a validity assertion. The Pool log omits the separate
verifier-host CPI; P1-ACC's instrumentation/adoption caveat remains unchanged.

### RuntimePersistence-WriteOccurrence29

Copied verbatim, including its domain and qualifications:

Use the existing `Occurrence25.State`, `Observation`, and `Outcome`. Supply,
independently from validator/source execution, the following two relations:

```text
ReachedSuccessfulWrite : List Nat -> Nat -> AccountInfo -> Usize -> Usize ->
  Slice U8 -> Occurrence25.State -> Prop
WriteStep : List Nat -> Nat -> AccountInfo -> Usize -> Usize -> Slice U8 ->
  Occurrence25.State -> Occurrence25.Observation -> Prop
```

`ReachedSuccessfulWrite parent k account start stop bytes before` denotes an
actual reached boundary occurrence which returned `Ok ()`; it is not defined
as existence of a `WriteStep`, nor as satisfaction of the formula below. `k` is
the current immediate-CPI cursor. It is not a write index. These relations must
be tied to actual execution, not chosen as synthetic satisfiers.

For the same `writePost : WriteDataPostState` used by
`AspisContracts.AccountWriteBoundary.poolWriteData writePost`, the proposed row
is exactly the conjunction of:

```text
(forall parent k account start stop bytes before,
  ReachedSuccessfulWrite parent k account start stop bytes before <->
    exists out, WriteStep parent k account start stop bytes before out)

and

(forall parent k account start stop bytes before out,
  WriteStep parent k account start stop bytes before out ->
    account_write.write_account_data_v1 account start stop bytes =
      .ok (.Ok ()) and
    out.result = .ok .unit and
    out.after.accounts =
      writePost account start stop bytes before.accounts and
    out.after.returnData = before.returnData and
    out.segment = [] and out.cursor = k and out.actions = [])
```

Here all account, scalar and slice types and the write function are the pinned
AspisX2 types/names; `parent : List Nat`, `k : Nat`. Equality of `accounts` is
pointwise equality of the complete physical state, not just copied bytes. The
successful-only domain is explicit because the requested theorem concerns a
committed successful root. This proposal makes no assertion about a failed
borrow, an outer Aeneas abort, or divergence. Those cases require separate
clauses before use on a rejected prefix. Range/size/borrow obligations remain
caller proofs; they are not inserted into this row as assumed conclusions.

Existing `poolWriteData` then supplies the byte replacement, length preservation
at checked bounds, owner/lamports preservation, and other-account frame at THAT
occurrence. No second byte-copy semantics is introduced. The source proof must
still construct the exact reached write occurrences and their source order,
combine them with invoke occurrences, and identify the resulting physical
continuation with the selected validator root's body endpoints. In particular,
this proposed primitive clause alone does not rule out an extra unconstrained
silent transition. Exhaustive source-operation coverage and account-preserving
pure steps must be proved in that bridge, rather than assumed as a whole-handler
runtime row. This proposal is deliberately not claimed sufficient by itself.


## Theorems as printed by #check (historical, reused)

There is no round-4 post-state theorem to print. This is the unchanged round-28
source-log theorem, from its recorded #check output:

```text
@AspisRefine.Pool.Logged28.terminal_log_exact : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (out : List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.pair_forest.process_pair_forest_terminal_v1 (AspisRefine.Pool.Logged28.logged inst) program accounts data
        slot rent (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), s, out)),
  ∃ inputs layout ready plan created middle master marker payer system planned,
    AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisX2.pair_forest.prepare_terminal_marker_v1 (AspisRefine.Pool.Logged28.logged inst) program accounts inputs
            rent (r, []) =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (layout, ready, plan, created), middle) ∧
        AspisX2.processor.create_pair_forest_nullifier_marker_if_needed_v1 (AspisRefine.Pool.Logged28.logged inst)
              (r, []) program master (AspisRefine.Pool.terminalMarkerSeeds inputs) marker payer system planned rent =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (ready, created), middle) ∧
          AspisRefine.Pool.Logged28.MarkerLog inst program master (AspisRefine.Pool.terminalMarkerSeeds inputs) marker
              payer system rent (r, []) middle created ∧
            AspisRefine.Pool.Logged28.SettlementLog inst middle (s, out) plan
```

It supplies the exact Pool-runtime log: marker creation records followed by
the optional settlement record, including the zero-call creation branch. It
supplies neither direct-write occurrences nor coverage of non-CPI atoms. That
exact scope is used above; no marker effect is inferred from the list alone.

For comparison, this is the unchanged round-3 countermodel statement with its
original open semantics. The two proposed rows are NOT hypotheses of this old
theorem, and it is not relabelled as a joint countermodel:

```text
AspisRefine.State.terminal_source_size_countermodel : ∀ (r : AspisRefine.Payment.PaymentRun19)
  (success : AspisRefine.Payment.HandlerSuccess19 r),
  ∃ t inputs layout payload image account,
    AspisRefine.Payment.TransactionRealisation21 (fun x x_1 => True) (fun x x_1 x_2 x_3 x_4 x_5 x_6 => True)
        (fun x x_1 x_2 x_3 => True) r t ∧
      t.committed = Bool.true ∧
        t.instructions.length = 1 ∧
          AspisX2.pair_forest.load_terminal_inputs_v1 r.program r.accounts r.data =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
            inputs.request.public.nullifier = Aeneas.Std.Result.ok payload.nullifier ∧
              AspisX2.aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok image) ∧
                r.accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
                  AspisX2.account_write.write_account_data_v1 account 0#usize
                        AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                        image.to_slice =
                      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
                    (t.entry account.key).copied_owner = r.program ∧
                      (↑(t.entry account.key).copied_data.deref).length = 208 ∧
                        (t.after account.key).copied_owner = r.program ∧
                          (↑(t.after account.key).copied_data.deref).length = 209
```

## Every assertion premise and its status

The reused terminal_log_exact has exactly these assertion premises:

**CLONE — reused**, with its full definition:

```lean
def _root_.AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone : Prop :=
  ∀ a b back, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone a =
    .ok (b,back) → b = a
```

**SOURCE-LOGGED-SUCCESS — reused**, a successful emitted observation:

```lean
h : pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent
  (r,[]) = .ok (.Ok (),(s,out))
```

All other parameters are typed data. Existence of the logged evaluation for a
successful original run is the reused `handler_success_logged` corollary,
not an extra fidelity assumption.

The reused round-3 theorem has exactly one assertion premise:
**SOURCE-TERMINAL — reused**:

```lean
success : HandlerSuccess19 r
-- Full expansion:
pair_forest.process_pair_forest_terminal_v1
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  r.program r.accounts r.data r.slot r.rent r.before = .ok (.Ok (),r.after)
```

The candidate positive target additionally names **RuntimeCpi_children28** and
**RuntimePersistence-WriteOccurrence29**, both **proposed (P1-ACC)**, exactly as
printed above. Neither is adopted or silently strengthened here.
**New assertion premises: none. New runtime trust rows: none.** There is no
positive theorem with an omitted inventory of boundary premises. Creation's
local size/owner facts and local byte replacement do not close the endpoint gap.

## Validation, satisfiability and violators

`STATE-ROUND4-REUSE.json` freshly checks SHA256s of 16 unchanged Lean sources
against their named historical clean exit-0 compile receipts. In particular:

| Module | Historical attempt | SHA256 |
| --- | --- | --- |
| AspisPoolTerminalLog28 | P1-ACC-r28-terminal-1 | c83e34e087097fdf64febc360e4a97a7c2a94d95af568145a48278e2cc9dcf89 |
| contracts.RuntimeCpi_children28 | P1-ACC-r28-children-2 | 8b7c707f83afbc998d6f3736e70fae8edc20866db5cb38840708e66a6cfb2c53 |
| AspisStateRealisationSizeFinding | STATE1-r3-size-finding-05 | ca26ce6509118613b89ef07672d4055c6543ec314c6648ce29be3a2c6b7f95c1 |

The clone contract is additionally hash-checked against P1-ACC-ROUND28-INPUTS.json,
which cites its X20 round-5 receipt; that compressed receipt is not re-audited.

Historical resource measurements and axioms inventories remain historical
records; emitted externals remain undischarged. No unchanged Lean module was
compiled, and no new Lean file was added. No fresh compile or axioms audit is
claimed. The report's #check blocks are copied from the landed statements.

The reused `children28_satisfier` is a synthetic list/tree satisfier;
`children28_erased_violator` excludes an erased root when the log is nonempty.
Neither excludes a trailing atom. Round 2's `byte_write_row_satisfiable` and
`lost_write_violates_row` concern the write function's own boundary, not coverage
of physical atoms. There is no new joint satisfiability/violator package for
the two proposals. P1-ACC round 29 has no Lean declaration of WriteOccurrence29.

This documentation-only stop ran no host build, emission, Rust test, Aeneas
replay or unchanged regression. No wallet/account keys were created, modified
or removed. The source worktrees were left read only.

## What remains

First derive exhaustive physical operation coverage of this same successful
terminal source run: exact CPI children, actual reached ordered writes,
account-preserving pure steps, and equality of their continuation endpoint with
the committed single root's exit. The proposals do not state that bridge. It
must be source refinement, not a desired-marker hypothesis.

Then derive owner and exactly 208 bytes through classification, creation via
copyOneState and the CPI semantics, and all intervening effects; establish the
encoder's nonzero/decode properties; and compose the marker write to that
endpoint. A transaction-wide endpoint additionally needs single-root scope or
preservation through later roots.

Explicitly out of scope: **preservation across the other handlers and rollback;
dispatcher composition; sequence induction**. Also unchanged: **one note, one
nullifier** (campaign extraction plus commitment binding, zk-11), **vault
conservation** (P1-ACC CUSTODY-TRACE20, not duplicated), and **deposit correctness**.
