# Round 9 — source coverage and transaction scope audit

**The requested Round 9 deliverable is not established.** The AS8I, AS8C and AS8D root configuration equalities and the successful transaction configuration theorem remain open. The new results below do not substitute for those equalities. EntryOwner and RuntimeAtomic6 remain named and pending. Conservation and the deployment observation are out of scope.

This is the Round 9 append by continuation to [VAULT-CONFIG-20261117.md](VAULT-CONFIG-20261117.md), using the accepted rounds 4–8 new-files-only convention. The original record is unchanged. Read its round 8 lead review, commit `ac3885c10c973b53dae319f453e6228140b2acfd`: the complete conditional terminal invariant is accepted, while the other handlers and transaction composition are next. Merged `origin/future-version` first, fast-forward from `ac3885c10c9` to `2a2ad3bacd5`.

## Statement audit and exact results

The named all-processor row is **not in contracts/** in this merged tree. Its unchanged definition is [AspisStateRuntime6.lean:28](../lean/refine/AspisStateRuntime6.lean#L28), `AspisContracts.RuntimeFaithfulPool6`. It uses the account endpoint `Faithful31.Endpoint` imported from [contracts/RuntimeFaithful31.lean](../lean/refine/contracts/RuntimeFaithful31.lean). It says that a RootSuccess root's post equals the ordered account fold for each successful computed `processTrace5` log. It does not supply primitive callee effects or constrain non-Pool roots. The definition is cited, never redefined; the retired configuration-effect row is not substituted for it.

New source: [AspisVaultTransactionScope9.lean](../lean/refine/AspisVaultTransactionScope9.lean), namespace `AspisRefine.Pool.VaultConfig.Scope9`. Full numbered source, complete statements and final axiom output are in [ROUND9-STATEMENTS](VAULT-CONFIG-ROUND9-STATEMENTS.md).

- **dispatcher_source9**, line 14: for all program/accounts/data/log, an actual `dispatchTrace5 ... [] = .ok (.Ok (.Ok ()),log)` implies `∃ kind, Write6.SourceLog solana program accounts kind log`. This inverts the actual dispatch and propagates the successful handler equation. It covers AS8I, AS8C, AS8D and ASQ8 without assuming a classification or a safe log.
- **processor_source9**, line 36: the same conclusion from `processTrace5 ... [] = .ok (.Ok (),log)`, including the actual processor prefix. These are local source coverage theorems. They prove no physical preservation and take no runtime contract or configuration premise.
- **append_root_thread9**, line 61: for any threaded prefix `Thread21 roots before middle` and any root with `root.pre = middle` and `root.post = final`, the appended list threads from before to final. This is a carrier theorem, with precisely the threading/endpoint premises shown; it is not a refinement.
- **arbitrary_roots_gap9**, line 78: for ANY supplied successful threaded prefix, supplied base and a public owner different from the base owner, there exists a committed transaction which retains the whole prefix, has BEFORE=ENTRY=the supplied base, threads all roots, has every RootSuccess, satisfies RuntimeAtomic6, and has unequal configurationBytes after/before. The construction appends one root whose selected key's owner changes. Its statement is conditional on availability of a distinct owner; it does not derive distinctness of opaque Pubkeys.

The last theorem is an **interface countermodel, not a validator execution or an on-chain finding**. It supplies neither source success nor custody validity for the appended root. It does not refute any of the four handler invariants. It identifies why arbitrary-root composition cannot follow from Pool endpoint rows and threading alone, even if preprocessing is identity. Every prefix root is retained verbatim; its existing source/runtime/EntryOwner/primitive facts remain unchanged, but are not asserted for the appended root. The supplied base can be a clean post-AS8I deployment-checked image: the construction does not alter it or require an unconfigured base. Pending RuntimeAtomic6 imposes no successful-transaction constraint.

A source-covered sequence of Pool roots is a different, potentially provable statement. A truly arbitrary transaction additionally needs actual source/validator realization and configuration effects for non-Pool roots, using the named custody/Token/PDA boundaries; the endpoint definition alone supplies none. A question about the intended root domain was left with the user. No restriction to Pool-only roots, preservation callback, replacement model, new runtime row, or successful-transaction equality premise has been silently introduced. The BEFORE/ENTRY issue identified in accepted round 2 also remains for comparisons to transaction.before unless actual preprocessing semantics is supplied; this new countermodel sets them equal to isolate the other-root issue.

## Hypotheses and limits

The two classification theorems have only their actual emitted successful trace equation, an allowed source precondition. The append lemma has only actual threading and endpoint identification. The countermodel has only successful threaded prefix evidence and a distinct owner witness. It assumes no configuration conclusion or new trust contract. Its RuntimeAtomic6 occurrence is an output, proved vacuously for commitment, not an adoption. EntryOwner is not used or discharged. Round 8's terminal theorem, rounds 3–6 primitives/source facts, and the STATE runtime definitions are imported unchanged and reused; they have not become an all-handler invariant through this import.

Round 1's deployment check remains the recorded checklist, not a performed observation: canonical addresses/bumps, legacy Token ownership, expected mint, canonical authority PDA, no delegate, zero delegated amount, no close authority, non-native, amount zero at AS8I, and physical correspondence of the observation. No new chain query or deployment check was performed or claimed.

## X21 evidence

[ROUND9-COMPILES](VAULT-CONFIG-ROUND9-COMPILES.json) retains both attempts, exact commands, committed source revision and SHA256, expanded LEAN_PATH, exit, wall, RSS, swaps, limits, admission and complete stdout/stderr. Both targeted the single new module, serially through `FV_CAP_G=8 bash W/fv_slot.sh ... 300 bash W/p0/vault/round9-run.sh`, after an immediate `test ! -e W/p0/HOLD`. Lean flags: `-j1 -M7000 -DElab.async=false`. MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0.

| Receipt under W/receipts | Source revision | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---:|---:|---:|
| VAULT-CONFIG-r9-scope-01 | 4762d71141d | 1 | 2.92 s | 4,704,136 | 0 |
| VAULT-CONFIG-r9-scope-02 | 253121e48e6 | 0 | 2.65 s | 4,728,376 | 0 |

The first draft failed trace inversion and two ordinary structural elaboration steps. The successful source separates dispatcher/processor inversion, adds classical key equality to the witness and supplies the induction premise explicitly. The failed compiler-generated axiom output is retained only as failed evidence. No memory kill, raised cap, full regression or package build occurred. Final source SHA256: `2f11e2e2188baabdc68d51336ea3ada23762750edfa8051356821e7a451feb3a`.

[ROUND9-AXIOMS](VAULT-CONFIG-ROUND9-AXIOMS.json) audits all four final theorem sets: only propext, Classical.choice, Quot.sound and 72 pinned external declarations; no unmapped or forbidden axiom. Four dispatcher-only constants beyond round 8's closure were checked directly against sealed X21 FunsExternal and exact Pool trust-map rows: slice/array equality (CoreArraySliceOps HM-D), runtime_stack_height_v1 (RuntimeStackHeight), Clock get (RuntimeClockSlotBinding), and TRANSACTION_LEVEL_STACK_HEIGHT (SdkConstant). The audit lists every external and its row. These source-classification theorems assume no behavioral content of the opaque constants.

Fresh overlay: the previous lane overlay was retained at `W/p0/vault/quarantine/objs-x21-before-round9`; a new `W/p0/vault/objs-x21` references its accepted dependency objects by symlinks. No object tree was copied and no key or host file deleted. LEAN_PATH is exactly:

```text
W/state-rekey/objs-x21:W/p0/rekey/objs-x21:W/p0/vault/objs-x21:$(cat W/x21env/env/lean_path_joint.txt)
```

The first two overlays are read-only; the fresh lane overlay precedes x21env/joint/out. [ROUND9-REUSE](VAULT-CONFIG-ROUND9-REUSE.json) freshly checks all 1,087 local dependency source/object pairs: no missing object or located host-source mismatch. All 1,086 dependencies shared with round 8 match its source/object hashes; the sealed X21 program files and accepted re-key guard pairs match. Prior receipts are cited there, not claimed rerun. Pool raw Funs/Types hashes freshly match `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` / `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`: emission 4d5140e0925, Rust pin 25693841f3e. Total lane footprint measured 118,146,394 bytes. Pool-dependent credit is requested only for successful-source classification, not for the unproved requested invariant.

Landing review `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version` at `a07c425d9d1` exited 0. [ROUND9-LANDING](VAULT-CONFIG-ROUND9-LANDING.json) retains its tool hash and full output: 1/1 current-source clean X21 compile, no forbidden constructs or raised limits, new files only, no outside-path changes or conflicts. This checks landing evidence, not the unproved Round 9 invariant.

## Handoff

Established: actual successful dispatcher/processor logs classify into the four existing source-handler log constructors; a fully threaded arbitrary-root interface countermodel isolates the missing non-Pool-root constraint while retaining any successful prefix and the supplied base. No handler configuration equality or transaction invariant was proved this round. Assumptions: only source trace equations for classification; threading/success and a distinct owner for the structural diagnostic. Existing runtime and primitive contracts remain unchanged. EntryOwner and RuntimeAtomic6 stay named and pending.

Validation: two capped X21 attempts, final one exit 0; four final axiom sets audited; compile-free dependency/emission guards refreshed; round 8 and re-key object evidence reused. Remaining work: AS8I-after-initialization, AS8C and AS8D physical CPI/WRITE folds; actual source/root realization and all-root coverage; BEFORE/ENTRY preprocessing linkage for a transaction.before claim. Next deliverable remains the requested complete other-handler and transaction invariant, with the root domain made explicit. Conservation and the deployment observation remain out of scope.

Status: target not yet established.
