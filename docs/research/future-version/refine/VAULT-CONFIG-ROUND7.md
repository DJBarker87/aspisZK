# Round 7 — terminal WRITE suffix, incomplete successful-root deliverable

Status: target not yet established. **The one requested deliverable is not complete.** This round proves the actual successful terminal log's WRITE suffix preserves the entire vault account, and connects that suffix to the adopted terminal endpoint. It does not prove the configuration invariant through the CPI prefix or through all four handlers. It does not claim to discharge round 6's entire physical predecessor ownership/length obligation.

This is the **Round 7 append by continuation** to [VAULT-CONFIG-20261117.md](VAULT-CONFIG-20261117.md), following rounds 4–6's convention under the new-files-only rule. The existing record is unchanged. Merged `origin/future-version` first, fast-forward from `ce9d621622f` to `b8c96dbddfc`. Before review, merged the subsequent upstream `32bc2eca729def6e424794bcf0cd8bbc6caf1ecb`; its RR additions do not alter this module or its import closure. Re-collected the same dependency hashes without another Lean compile. No existing tracked source, Rust, emitted Lean, library or model was changed by the lane. The re-key is complete and the X21 environment works; neither is reported as a blocker.

## Exact established statements

Full numbered source, all definitions in the new module, and final elaborated checks/axiom outputs are in [ROUND7-STATEMENTS](VAULT-CONFIG-ROUND7-STATEMENTS.md). The numbered source supplies the complete statement where Lean's pretty-printer elides a term. New namespace: `AspisRefine.Pool.VaultConfig.Fold7`.

1. [AspisVaultTerminalWrite7.lean](../lean/refine/AspisVaultTerminalWrite7.lean):19, `checked_suffix_vault7`: for arbitrary unsigned/signed/verifier/write interpretations, `poolWriteData`, a physical entry, a checked WRITE-only suffix, and source key exclusion at each member, `fold ... before suffix vault = before vault`. This is a list induction advancing the actual physical state after each WRITE. It applies the WRITE boundary only with bounds at that recursive predecessor. The bounds and exclusion are intermediate helper premises, not newly proposed runtime rows. The next theorem discharges both from the actual computed terminal log.
2. Same file:43, `terminal_write_suffix7`: for the **concrete emitted Solana runtime**, an actual successful empty-start combined terminal log `out`, the existing named boundary contracts below, exact pending `EntryOwner`, Token-owned vault and distinct program identities, root success, and adopted `RuntimeFaithful31`, it produces `prior` and `suffix` such that:

   ```lean
   out = prior ++ suffix
   prior.all (fun e => !e.isWrite) = true
   fold unsigned signed verifier writePost root.pre out vaultKey =
     fold unsigned signed verifier writePost root.pre prior vaultKey
   root.post vaultKey =
     fold unsigned signed verifier writePost root.pre prior vaultKey
   ```

   Additionally, for **every actual WRITE occurrence**, selected by `out = priorWrite ++ WRITE ... :: tail`, it proves ordered bounds, exact byte-count agreement and the physical bound at `fold ... root.pre priorWrite`; owner and length of **every key** are unchanged by that WRITE; and its full vault copy is unchanged. Bounds come from STATE's source-derived `terminal_computed_write_bounds9`; key exclusion comes from round 6's `every_write_ne_vault`, instantiated with `.terminal ... h`. No bounds, key exclusion, per-step configuration preservation, or whole-fold preservation is a premise of this source-facing theorem. The suffix induction includes both AppendOne WRITEs.
3. Same file:132, `failed_configuration_bytes7`: for `transaction`, named **pending** `runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction`, `transaction.committed = false`, and any key, `configurationBytes (transaction.after key) = configurationBytes (transaction.before key)`. This is a direct consequence of the already-defined rollback formula; no source-success premise or returned failed log is required.

The full-copy terminal equality implies the corresponding `configurationBytes` equality **with the physical CPI-prefix endpoint**. It does **not** replace that endpoint by `root.pre`. This is a conditional source/physical WRITE-suffix result, not the requested full source-to-model configuration refinement, transaction-history result, conservation result or composed security theorem.

## Hypotheses and exact remaining obligations

`terminal_write_suffix7` retains the following existing contracts, with the same interpretations used by `Faithful31.fold`:

- `eqRow : SdkTypeModels.poolPubkeyEq`: interpret emitted Pubkey owner comparisons.
- `clone : S2TrustedSdkBorrow.poolAccountInfoClone` and `metas : SdkInstructionBuilders.poolAccountMeta`: actual cloned AccountInfo and instruction-meta provenance.
- `createBoundary : RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute`, `createVisible : ...copyOneState createExecute signed`, and `createFrame : ...copyOneFrame createExecute signed`: source copy-wrapper, physical copied-state and frame correspondence for marker creation.
- `createMeta`, `allocateMeta`, `assignMeta`, `transferMeta`: respectively the existing `createWithSeedWritable`, `allocateWithSeedWritable`, `assignWithSeedWritable`, `transferWritable` SDK contracts, used by the imported predecessor-bounds proof to frame intervening creation effects.
- `unsignedFrame : RuntimeCpi.poolInvokeUnsignedFrame unsigned` and `signedFrame : ...poolInvokeSignedFrame signed`: frame the actual invocation effects.
- `verifierBoundary : RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke` and `verifierFrame : RuntimeCpi.poolInvokeFrame invoke verifier`: read-only verifier correspondence used by the imported physical-bound proof.
- `boundary : RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute` and `frame : RuntimeCpi.poolFrame execute signed`: withdrawal settlement copy and frame correspondence.
- `writeBoundary : AccountWriteBoundary.poolWriteData writePost`: actual checked physical byte writes and unaddressed-account frame.
- `borrow : S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (root.pre key).copied_data.deref)`: entry borrow interpretation; no source length is silently substituted for a later physical length.
- `runtimeFaithful31 : AspisContracts.RuntimeFaithful31 ... root`: the **adopted terminal account-fold endpoint clause**, not the older same-named configuration-effect proposal.

These are named pre-existing library/runtime trust boundaries, not new assumptions introduced to carry configuration preservation. The complete statements, including all interpretation parameters, are in STATEMENTS. The remaining non-contract premises select the brief's domain: actual successful computation `h`, `root.RootSuccess`, observed successful System identity `systemId`, physical entry Token ownership `vaultOwner`, and distinct Pool/System/Token identities `poolDistinct` and `systemDistinct`. Arbitrary typed values are parameters, not factual premises. No platform-width, distinct-account, clean-byte, CPI-prefix preservation or deployment-observation premise is added to this suffix theorem.

The entry-owner hypothesis remains named `entryOwner : Primitive3.EntryOwner accounts root`, **pending**, with exactly the P1-ACC round 34 wording:

```lean
∀ (i : Aeneas.Std.Usize) (a : AspisX2.solana_account_info.AccountInfo),
  Aeneas.Std.Slice.index_usize accounts i = .ok a →
    (root.pre a.key).copied_owner = a.owner
```

`RuntimeAtomic6` also remains named and pending as directed in this round. Its definition is not changed, and imported commentary is not treated as adoption. No new trust row is proposed or installed.

Still unproved for this deliverable:

- The complete actual CPI-prefix configuration invariant: System builder/success provenance at each occurrence, TransferChecked instruction and physical clean-vault domain at its occurrence (or a frame proof when the key is outside the token operation), and the read-only verifier step, composed using rounds 4 and 5's primitive lemmas. No new successful-root theorem consumes the Token4/System5 contracts in this round. Initialization's possible InitializeAccount3 branch also needs an actual source/base exclusion for an already-configured selected vault, or an appropriate frame argument; the old SafeIx predicate alone permits tag 18 and is not TransferChecked provenance.
- Physical source/read-back length and owner correspondence for AS8I, AS8C and AS8D at every WRITE predecessor. For ASQ8, the physical range bounds are now instantiated and WRITE owner/length **preservation** is established, but this theorem does not identify every writer's physical predecessor owner with Pool or its exact source/read-back owner. Original AccountInfo owner admission and preservation are not that identification.
- The other-handler root result under **adopted `RuntimeFaithfulPool6`**, and the final assertion `configurationBytes (root.post vault) = configurationBytes (root.pre vault)` across every successful handler. No endpoint equation is being used as a substitute for the missing induction through effects.

These are proof gaps, not a semantic counterexample or an environment failure. The requested one deliverable remains open; this component is recorded to avoid attributing more closure to the landing than its statements establish. **Out of scope: conservation; the deployment observation.**

## X21 validation and receipts

[ROUND7-COMPILES](VAULT-CONFIG-ROUND7-COMPILES.json) contains every attempt's exact target, committed source revision/hash, expanded LEAN_PATH, command, exit, wall time, peak RSS, swaps, cgroup limits/admission and full stdout/stderr/axiom output. All target only `AspisVaultTerminalWrite7.lean`, the smallest changed module; no package build or unchanged regression was run.

| Attempt under `W/receipts/` | Exit | Wall | Peak RSS KiB | Swaps | Result |
|---|---:|---:|---:|---:|---|
| VAULT-CONFIG-r7-terminal-writes-01 | 1 | 1.72 s | 4,688,872 | 0 | Reserved Lean binder `prefix`; retained parser failure |
| VAULT-CONFIG-r7-terminal-writes-02 | 0 | 1.89 s | 4,703,376 | 0 | Source-facing terminal suffix and predecessor result |
| VAULT-CONFIG-r7-terminal-writes-03 | 0 | 1.87 s | 4,703,336 | 0 | Final endpoint and named pending rollback additions |

Final compiled source revision: `dc2c55fbcd67f78e3cade957765d302f38917e5e`. Final source SHA256: `2b9b4315af3a668a3bae11204d276605cb3fed18cce0800f357f99487492b63c`. Every launch checked `W/p0/HOLD` absent immediately before `FV_CAP_G=8 bash W/fv_slot.sh ...`; all run `lean -j1 -M7000 -DElab.async=false`, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, serially. No memory kill, cap increase or repeated unchanged successful compile occurred. Uploads used `.next` and rename. The final lane footprint is 107,718,453 bytes; existing X20 files were left alone and not referenced as the lane overlay. No wallet or key operation occurred.

The exact path is:

```text
W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : $(cat env/x21/lean_path_joint.txt)
```

Both re-key overlays were read only. `W/p0/vault/objs-x21` was freshly created, never seeded by copying, and is ahead of `x21env/joint/out`. X21 path-file SHA256 is `f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d`. Raw source hashes match the current pin record: Pool Funs `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`, Types `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8` from emission `4d5140e0925`, pin `25693841f3e5e57814811a6a05ccb14d4147b957`; verifier Funs/Types retain `7f1be3f7…` / `83070dda…`. These fresh source/immutable-object hash checks were collected **after** the focused compiles; they are not represented as pre-launch hash evidence.

[ROUND7-REUSE](VAULT-CONFIG-ROUND7-REUSE.json) records all 1,074 refinement-local dependency source hashes and currently resolved object paths/hashes. All objects exist. It directly matches 144 sources against accessible host source copies; 930 host source copies were not located by the collector, so those are recorded with null rather than represented as fresh source/object validations. Separately, all 141 relevant accepted source/object pairs from the accepted X21 re-key final guard match exactly, and all 55 sealed program files match that guard. Earlier unchanged library/model objects and their evidence are reused by reference through [REKEY round 6](REKEY-X21-20261117.md), its accepted final guard and Round 2 reuse chain; this is not a new coherent closure replay.

Important reused X21 receipts, included in ROUND7-REUSE:

- `REKEY-X21-r6-039-1794944076162209338`: `AspisVaultEveryWrite6`, current source, exit 0.
- `STATEREKEY-r1-11-1794942428220211253`: `AspisStateRuntime6`, exit 0.
- `STATEREKEY-r2-TerminalBounds9-1794943968436144866`: `AspisStateTerminalBounds9`, exit 0, with its full compile/axioms receipt. The initial STATE result marked this module blocked; that earlier observation is retained as history and is not the accepted evidence. The round-2 source hash and physical object correspond to the imported theorem. This round uses the read-only STATE object, not the lower-priority re-key copy.

[ROUND7-AXIOMS](VAULT-CONFIG-ROUND7-AXIOMS.json) audits all three final theorems. Only `propext`, `Classical.choice`, `Quot.sound` and 68 pinned external constants occur. Every external is attributed by exact name to its declaration and trust rows through the accepted X21 re-key axiom map. No unmapped or forbidden axiom appears. The new source has no proof oracle, incomplete proof, changed model or increased elaboration limits. [Collector](VAULT-CONFIG-ROUND7-COLLECT.py) documents the compile-free evidence collection.

Landing review `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version` at `df721a83731` exited 0. [ROUND7-LANDING](VAULT-CONFIG-ROUND7-LANDING.json) retains its full output and tool hash. It reports new-files-only, no conflicts/outside-path changes, no unsound constructs or raised limits, 1/1 clean committed-source compile receipts, and 1/1 X21-environment compiles for Pool-dependent credit. Its separate legacy X20 counter is zero, as expected for this X21-only run. Pool-dependent credit is restricted to the exact terminal WRITE-suffix/endpoint component backed by these X21 receipts; no credit for the requested complete successful-transaction invariant is claimed.

## Handoff

Established: actual successful ASQ8 WRITEs, including both AppendOne writes, have checked bounds at their ordered physical predecessors, preserve every account's owner and length, and leave the full Token-owned vault unchanged under the exact pending entry-owner clause and distinct identities. Induction connects the entire terminal WRITE suffix to the adopted root endpoint, yielding root.post vault equal to the physical CPI-prefix endpoint. Failed configuration-byte identity follows separately from the named pending RuntimeAtomic6.

Assumptions retained: named existing SDK/read-back/frame/WRITE contracts; adopted RuntimeFaithful31; actual successful source/root occurrence; System identity, Token-owned entry and distinct identities; pending EntryOwner and pending RuntimeAtomic6. No new adoption or preservation premise. Validation ran three focused X21 attempts, two successful, final three-theorem axiom audits, receipt/hash collection and landing review; dependencies were reused. Remaining blocker: CPI-prefix configuration induction, all nonterminal predecessor owner/length correspondences and RuntimeFaithfulPool6 composition. Next deliverable remains the originally requested successful-root configuration invariant for all four handlers. Conservation and the deployment observation are out of scope.

Status: target not yet established.
