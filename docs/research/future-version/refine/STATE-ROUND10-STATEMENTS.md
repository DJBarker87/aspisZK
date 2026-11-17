# STATE round 10 — System funding-owner gap

17 November 2026. To zk-73. **Status: target not yet established.**

The explicit round-10 stop condition fired. The adopted System projection does
**not** state that successful Transfer, CreateAccount or CreateAccountWithSeed
funding requires a System-owned funding account. No payer-exclusion or
successful-root marker-preservation theorem is claimed. AS8I token
initialisation, the remaining WRITE bounds/target exclusions and composition
were not continued after this finding.

The branch `aspis/state-20261117` first fast-forwarded `future-version` from
`16f14f63e70` to `622b7d4abac`. All nine inherited STATE briefs were read.

## Exact missing clause — NEW, UNADOPTED, not assumed

The occurrence-local proposal is
`AspisContracts.RuntimeCpi.poolSystemFundingOwner10`. Its entire statement is:

```lean
def AspisContracts.RuntimeCpi.poolSystemFundingOwner10 {R : Type}
    (call : CallRecord R) (before : PhysicalAccountState) : Prop :=
  ∀ system payer target config,
    solana_sdk_ids.system_program.id = .ok system →
    systemCall5 (instruction call) payer target config true →
    System5.success call →
    (before payer).copied_owner = system
```

Here the existing `systemCall5` and `System5.success` are imported unchanged
from [RuntimeCpi_poolSystem.lean](../lean/refine/contracts/RuntimeCpi_poolSystem.lean).
The debit-true constructors identify exactly the three funding operations;
the success predicate covers raw unsigned/signed invocations and the five copy
wrapper forms. `before` denotes this occurrence's physical predecessor state.
No marker-address property, signing-key premise or PDA premise occurs.

This is a proposed clause for actual runtime occurrences. It is not a global
assertion that the stateless emitted invoke's success implies this property
for every arbitrary physical state. The realiser must connect the selected
invocation and predecessor state before this clause can be used. Neither that
connection nor adoption is supplied here.

The adopted row is reused without modification or restatement. Its
`systemFields5` constrains owner/data changes at the **target** and gives
lamports footprints. It contains no corresponding System-owner requirement
on the **payer**. The existing no-op alternative in its target constraint
does not supply one.

## Checked gap results

[AspisStateSystemFundingGap10.lean](../lean/refine/AspisStateSystemFundingGap10.lean)
contains these checked declarations; exact fully qualified `#check` output,
the printed proposal and all `#print axioms` output are preserved verbatim in
[STATE-ROUND10-CHECKS.md](STATE-ROUND10-CHECKS.md).

- `joint_satisfier`: the unchanged adopted row with its existing identity
  effects is compatible with the proposal on a concrete state whose accounts
  have the System owner. It applies to any supplied call, including a supplied
  successful funding occurrence; it fabricates no opaque invoke success.
- `funding_owner_violator`: a supplied actual successful funding call with a
  non-System-owned predecessor payer violates exactly the proposed clause.
- `adopted_projection_countermodel`: for the same supplied occurrence and
  predecessor, the unchanged adopted row has its identity interpretation,
  the full local `systemFields5` holds, and the proposed owner clause fails.
  Thus the existing field projection does not exclude this interpretation.

The last two statements explicitly retain the System ID observation, builder
provenance, opaque invoke success and non-System owner observation. They are
boundary gap results, **not** a successful emitted Pool marker-mutation
witness or a demonstration that deployed System accepts such funding.

## Exact printed proposal and theorem statements

```text
def AspisContracts.RuntimeCpi.poolSystemFundingOwner10 : {R : Type} →
  (call : AspisRefine.Pool.Logged28.CallRecord R) → (before : AspisX2.PhysicalAccountState) → Prop :=
fun {R} call before =>
  ∀ (system payer target : solana_pubkey.Pubkey) (config : Bool),
    AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system →
      AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config Bool.true →
        AspisRefine.Pool.VaultConfig.System5.success call → (before payer).copied_owner = system
@AspisRefine.State.SystemFundingGap10.joint_satisfier : ∀ {R : Type} (call : AspisRefine.Pool.Logged28.CallRecord R)
  (system : solana_pubkey.Pubkey) (template : AspisX2.account_write.AccountCopyV1)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system),
  AspisContracts.RuntimeCpi.poolSystem AspisRefine.Pool.Faithful31.identityUnsigned
      AspisRefine.Pool.Faithful31.identitySigned ∧
    AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call
      (AspisRefine.State.SystemFundingGap10.systemOwnedState10 system template)
@AspisRefine.State.SystemFundingGap10.funding_owner_violator : ∀ {R : Type}
  (call : AspisRefine.Pool.Logged28.CallRecord R) (before : AspisX2.PhysicalAccountState)
  (system payer target : solana_pubkey.Pubkey) (config : Bool)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config Bool.true)
  (ok : AspisRefine.Pool.VaultConfig.System5.success call) (foreignOwner : (before payer).copied_owner ≠ system),
  ¬AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before
@AspisRefine.State.SystemFundingGap10.adopted_projection_countermodel : ∀ {R : Type}
  (call : AspisRefine.Pool.Logged28.CallRecord R) (before : AspisX2.PhysicalAccountState)
  (system payer target : solana_pubkey.Pubkey) (config : Bool)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config Bool.true)
  (ok : AspisRefine.Pool.VaultConfig.System5.success call) (foreignOwner : (before payer).copied_owner ≠ system),
  AspisContracts.RuntimeCpi.poolSystem AspisRefine.Pool.Faithful31.identityUnsigned
      AspisRefine.Pool.Faithful31.identitySigned ∧
    AspisX2.systemFields5 system payer target config Bool.true before before ∧
      ¬AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before
```

## Premise statuses

| Item | Status in this round |
| --- | --- |
| `AspisContracts.RuntimeCpi.poolSystem` | Reused adopted System field projection, unchanged; its existing `System5.satisfier` is applied. Receipt `VAULT-CONFIG-r5-system-01`. |
| `AspisContracts.RuntimeCpi.poolTokenTransferChecked` | Reused adopted Token projection available from the merge; unchanged and unused after the stop. Receipt `VAULT-r4-token-03`. |
| `poolSystemFundingOwner10` | **NEW UNADOPTED proposal**; defined, printed and tested, never installed as an axiom or assumed to conclude preservation. |
| `RuntimeFaithfulPool6` | Adopted, unchanged and unused. |
| `RuntimeAtomic6` | **Named UNADOPTED hypothesis with the owner**, unchanged and unused. No unconditional rollback or call-error frame is asserted. |
| Entry owner equation (`EntryOwner8` / P1-ACC round 34) | Named unadopted, pending the soundness lead's round 34; unchanged and unused. |
| System ID / builder / invoke success / owner observations | Explicit local inputs of the violator and counterinterpretation; not claims that those observations arise together in an emitted root. |

No new trust premise is assumed. No new axiom, frozen Rust change, emission
change, wallet operation or marker mutation witness was introduced.

## Validation and reuse

Only the new gap module was compiled, through `fv_slot.sh`, budget 60,
8 GiB cap and no swap, in the X20 environment. Attempt
`STATE1-r10-funding-gap-02`: exit 0, wall `0:01.74`, peak RSS `4678028` kB.
Attempt 01 is also retained; a comment-only correction changed eight invocation
forms to seven before the final byte-matching compile.
Source SHA256:
`33ce094f7f94abfb0eb474a05b4dd82f5142d58ee56981d578ba7742427372df`.
The literal expanded `LEAN_PATH`, exact command, limits and full receipt are in
[STATE-ROUND10-COMPILES.json](STATE-ROUND10-COMPILES.json).

The new axiom inventory is a subset of the successful System receipt; no
`sorryAx` or external discharge. The record validator rejected planted wrong
hash, nonzero exit, `sorryAx`, nonliteral path and unknown-axiom records before
accepting the real record. See [STATE-ROUND10-AXIOMS.json](STATE-ROUND10-AXIOMS.json).

Unchanged dependencies were not recompiled. The System source hash is
`257094915bd514b08cd31f382285e5a58853645118d15e1266487e0fc3ee8d7c`, matching
`VAULT-CONFIG-ROUND5-COMPILES.json`. Its imported object hash on the host is
`9ad8243f978f14e267b0e99ff96d9ef9ab53ab1176ab25be674c62bb4640ce15`.
The transitive reuse record remains `VAULT-CONFIG-ROUND5-REUSE.json`.
Round-9 completed pieces retain `STATE-ROUND9-COMPILES.json` and
`STATE-ROUND9-REUSE.json`; none was replayed.

## Exact next steps

1. Resolve the missing successful-funding owner clause and its link to the
   actual occurrence/predecessor state. Only then derive payer exclusion for
   seeded markers using Pool ownership and a justified Pool/System program-ID
   distinction. For a failure branch, use a justified call-error frame or the
   separately **unadopted** `RuntimeAtomic6` hypothesis; the current success-only
   System footprint supplies no failure semantics.
2. Complete AS8I InitializeAccount3 extraction and its marker exclusion using
   the appropriate adopted Token semantics; finish AS8I/AS8C/AS8D WRITE
   predecessor bounds and target exclusions. Keep ASQ8 bounds from round 9;
   bounds alone do not discharge target exclusion.
3. Prove preservation for every entry in each of the four computed logs, fold
   it, and apply `RuntimeFaithfulPool6` at the successful processor root.

Sequence induction, NULLIFIER composition / one note–one nullifier, vault
conservation and deposit correctness remain outside this deliverable. This
round does not duplicate MARKER-SIZE or the VAULT-CONFIG semantics.
