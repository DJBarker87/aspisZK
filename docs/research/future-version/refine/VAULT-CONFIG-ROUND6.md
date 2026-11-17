# Round 6 — every successful computed Pool WRITE: source facts

Status: target not yet established. **The requested physical all-WRITE instantiation is incomplete.** This landing proves source account/role provenance, checked **source-length** bounds, and vault-key exclusion for every WRITE in each successful computed handler log. It does not prove that each source length equals the physical predecessor length, or that every physical target is already Pool-owned at its WRITE. Consequently it does not claim that round 3's physical WRITE theorem has been instantiated at every occurrence. No preservation premise or proposed trust contract is substituted for that missing proof.

This is a new continuation file appending **Round 6**, respecting new-files-only. Read the accepted round-5 lead review in VAULT-CONFIG-20261117.md. Fetched and merged `origin/future-version` first, fast-forward to `37369519fba`; before landing, merged the then-current upstream `c9056f4d52f73a61149516ad9b81553f38f586e5`. The 1,030-module refinement-local import closure was freshly hash-checked; no reused dependency source changed between the final proof revision `389459cd05f4a9b7e4ca7653dd37d74f3cb21946` and the merge. Upstream's unrelated additions are not lane changes. The lane adds twelve Lean files and these records; it edits no pre-existing Rust, emitted Lean, library, protocol model or record.

## Exact source result and scope

The new namespace is `AspisRefine.Pool.VaultConfig.Write6`.

- `every_write_source`, [AspisVaultEveryWrite6.lean](../lean/refine/AspisVaultEveryWrite6.lean):52, quantifies over an arbitrary runtime implementation, program, account slice, handler kind and **computed successful log**, then every `WRITE account start stop bytes answer` member. It produces an input index and length, a source role tied to that index, the literal input-slice equality, original owner equal to Pool or System, all three checked source-range facts, `answer = Ok ()`, and the emitted WRITE-success equation. No WRITE-safety or ownership premise is supplied by a constructor or caller. `SourceLog` stores only one of four actual successful computation equations, with an initially empty log.
- `every_write_ne_vault`, same file:115, derives `account.key ≠ vault` for every such member from those source facts and round 3's input-key lemma. It works for **any** key physically Token-owned at the selected root's entry, including the canonical vault; no address-name assertion identifies a writer as the vault or excludes it. It retains the exact pending entry-owner clause, physical Token ownership, and distinct Pool/System/Token target identities. It uses neither a fold invariant nor an endpoint equality.
- The four handler theorems `initialize_source_facts`, `checkpoint_source_facts`, `deposit_source_facts`, and `terminal_source_facts` retain the concrete source selectors and length reads/shortcuts before the aggregate existential projection. Their complete statements and numbered source, plus every helper's statement and final axiom output, are in [ROUND6-STATEMENTS](VAULT-CONFIG-ROUND6-STATEMENTS.md). [ROUND6-INPUTS](VAULT-CONFIG-ROUND6-INPUTS.json) indexes all 41 theorem locations.

This is the successful-root domain of the adopted `RuntimeFaithful31` / `RuntimeFaithfulPool6` fold. No universal claim about rejected returned logs or Aeneas abort/divergence is made. If “EVERY computed log” includes rejected returned logs, that broader source obligation remains open as well; this record does not silently identify it with the successful-root result.

| Handler | WRITE targets, in source order | Source account positions |
|---|---|---|
| AS8I | master; eight lanes | master 0; lanes 1–8 |
| AS8C | checkpoint; master | checkpoint 9; master 0 |
| AS8D | lane; page | lane 1; page 2 or 3, selected by the computed preparation |
| ASQ8 | lane; page; marker | lane 2; page 3 or 4; marker 4 or 5, from the computed layout |

**Source correction:** AS8C writes a distinct **checkpoint**, not a master/lane/marker/root-history-page format. The pinned checkpoint image has 192 bytes; the master has 384, lanes 768, markers 208. The role enum preserves this fifth source kind instead of calling the checkpoint a root-history page. This does not alter any source, model or account layout.

All page variants are covered: 128-byte TwoRootPrefix, 96-byte OneRootPrefix, and **both** AppendOne WRITEs (root bytes followed by filled bytes). The proofs inspect actual WRITE constructors in the computed combined logs; they do not infer coverage from a textual call count. Pool and verifier prefixes contain their corresponding constructors only. AS8I's exact suffix has nine WRITEs; AS8C's has two; the deposit/terminal suffixes include the one-or-two page writes according to the computed page plan.

`Checked len start stop bytes` unfolds to:

```lean
start.val ≤ stop.val ∧
stop.val - start.val = bytes.val.length ∧
stop.val ≤ len.val
```

`range_facts` derives this from the emitted `write_range_fits_v1 = ok true`, reusing the width-generic no-wrap proof in `write_range_checked`. The initializer's add/sub index calculation is proved symbolically by `initialize_index`; `initialize_lane_index` separately proves bounded additions. No PlatformWord64 premise, large concrete reduction, changed model, raised heartbeat limit or new axiom is introduced. Intermediate repeated slice reads are joined by ordinary equality simplification after irrelevant monadic tails are cleared. The final initializer compile takes 29.18 seconds, rather than increasing the resource cap after unsuccessful proof attempts.

## Ownership and hypotheses

Original AccountInfo metadata must not be confused with a CPI read-back. Fresh targets may be System-owned at entry. `fresh_input_owner` proves the exact Pool-or-System alternative from the emitted fresh-PDA planner; `marker_input_owner` proves it from the marker classifier. Existing lane/master/page checks prove original Pool ownership. `checked_copy_owner` separately proves Pool ownership of a copy that passes the actual zeroed-copy check. The latter is a local source-helper theorem, not a universal physical-owner result at every log prefix.

The pending hypothesis is named `entryOwner : Primitive3.EntryOwner accounts root`; its existing definition is exactly P1-ACC round 34's formula, unchanged:

```lean
∀ (i : Aeneas.Std.Usize) (a : AspisX2.solana_account_info.AccountInfo),
  Aeneas.Std.Slice.index_usize accounts i = .ok a →
    (root.pre a.key).copied_owner = a.owner
```

It covers every input position, including duplicates, at the same selected root's physical entry after runtime preprocessing. It is pending, not adopted by this landing. It does not equate `transaction.before` with `root.pre` or assert preservation.

The complete top-level hypothesis inventory is:

1. `eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq`: the existing adopted Pubkey value-equality contract, required to interpret emitted owner comparisons. No other opaque function behavior is assumed by the new source extraction results.
2. `systemId`: the successful emitted `system_program.id` equation selecting the System identity. This is an actual source/target identity observation, not a WRITE footprint.
3. `source : SourceLog ...`: the actual successful computation equation for the selected handler. `member` selects a WRITE occurrence from its computed log. Both are the source-execution domain being refined.
4. For vault exclusion only: the exact pending `entryOwner`; `(root.pre vault).copied_owner = token`, the initialized Token-owned vault domain; `program ≠ token` and `system ≠ token`, the distinct canonical Pool/System/Token target-program identities. Their deployment-manifest linkage is a target fact, not derived from the generic emitted function's arbitrary `program_id` parameter. The key-exclusion theorem requires no distinct-account premise and no clean/delegate hypothesis.

Other parameters are typed values. Helper hypotheses are the explicit source call/guard equalities being inverted, or intermediate owner/index observations discharged by the handler/aggregate theorems. They are not additional premises on `every_write_source`. All complete definitions and quantifiers are printed in STATEMENTS; `SourceLog`, `RoleIndex` and `Checked` are included for statement audit. The only inductive fields in `SourceLog` are computation equations, not the conclusions requested here.

Classification: scalar/index/guard and owner-admission results are local source-helper theorems; the four handler results and `every_write_source` refine emitted source computations to their computed logs; `every_write_ne_vault` is the conditional source/physical-entry interface. None is a composed conservation, whole-fold configuration, deployment-image or protocol-security theorem.

## Physical bounds: exact remaining obligation

Round 3's `input_write_vault_unchanged` requires

```lean
stop.val ≤ (before writer.key).copied_data.deref.val.length
```

for the **same physical predecessor** to which `writePost` is applied. The new source results prove `stop.val ≤ len.val` and preserve the source length provenance: initializer `initialize_data_len_v1`, checkpoint's guarded source length, deposit `created_or_account_data_len_v1`, and terminal's read/read/created-or-read routes. A created-copy shortcut is not a fresh SDK read. The source bounds cannot be advertised as physical predecessor bounds merely by naming the source length `len`.

Remaining work is to identify those source/read-back lengths with the actual predecessor bytes, transport them across intervening CPIs and earlier length-preserving WRITEs, and instantiate round 3 at the exact occurrences. Likewise, a Pool-owner check on a returned copy must be connected to that occurrence's physical owner through the adopted copy/read-back boundary. No such correspondence is assumed in a new structure, contract or callback here. The newly merged STATE round-9 terminal result contains a physical terminal-bounds theorem; it was inspected after merge but is **not imported or newly validated** by this landing, and it does not close the three other handlers' physical length links.

**Out of scope: the fold induction; conservation.** No whole-fold preservation assertion is made. No false source execution or semantic counterexample was found; this is a missing physical correspondence proof, not a reported counterexample and not a change to the release target.

## Validation, receipts and reuse

[ROUND6-COMPILES](VAULT-CONFIG-ROUND6-COMPILES.json) retains all 43 focused attempts, their exact commands, source revisions/hashes, expanded X20 LEAN_PATH, exits, wall times, peak RSS, swaps, cgroup limits/admission and axiom output. Large failed diagnostics are excerpted with the full host receipt path, exact byte count and SHA256; final successful outputs are complete. Twenty-five attempts failed on local proof/import/syntax issues; none was a memory kill. Eighteen passed, including four missing committed dependency objects, two earlier partial versions, and the twelve final new sources. No unchanged regression or package-wide replay was run.

| Final new target | Receipt suffix (`VAULT-CONFIG-r6-`) | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---:|---:|---:|---:|
| AspisVaultWriteFacts6 | facts-06 | 0 | 2.32 s | 4700624 | 0 |
| AspisVaultWriteIndex6 | index-03 | 0 | 1.85 s | 4689296 | 0 |
| AspisVaultWriteOwnership6 | owners-01 | 0 | 1.90 s | 4689452 | 0 |
| AspisVaultWriteLogRanges6 | ranges-12 | 0 | 29.18 s | 4886588 | 0 |
| AspisVaultWriteInit6 | init-02 | 0 | 5.30 s | 4738920 | 0 |
| AspisVaultWritePages6 | pages-01 | 0 | 5.41 s | 4746908 | 0 |
| AspisVaultWriteLoads6 | loads-01 | 0 | 7.77 s | 4794408 | 0 |
| AspisVaultWriteCheckpoint6 | checkpoint-03 | 0 | 4.90 s | 4719120 | 0 |
| AspisVaultWriteInitializeHandler6 | initialize-02 | 0 | 4.06 s | 4712200 | 0 |
| AspisVaultWriteDeposit6 | deposit-03 | 0 | 2.59 s | 4724872 | 0 |
| AspisVaultWriteTerminal6 | terminal-02 | 0 | 2.52 s | 4710072 | 0 |
| AspisVaultEveryWrite6 | every-03 | 0 | 2.34 s | 4698520 | 0 |

All builds used `FV_CAP_G=8 bash W/fv_slot.sh`, serially, with `lean -j1 -M7000 -DElab.async=false`. HOLD was checked absent immediately before each launch. MemoryHigh was 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. One initializer job waited for fv_slot's host-load admission; it was not launched uncapped or alongside another lane job. Object seeds were referenced through the X20 roots, never copied; the retired overlay was absent from LEAN_PATH. Source uploads used `.next` followed by rename. Final lane footprint: 88,841,366 bytes.

Operational deviation: initial source inspection staged one copy at host `/tmp/vault-r6-pool-readonly.lean`, outside the lane. It has been moved, without deletion, to `W/p0/vault/quarantine/round6-pool-inspection.lean`; its hash is exactly the pinned Pool Funs hash. Original emissions were never changed. All compile sources/outputs remained under the lane; no wallet/key operation occurred.

The X20 path hash and all four pinned Funs/Types hashes were rechecked and matched the brief. [ROUND6-INPUTS](VAULT-CONFIG-ROUND6-INPUTS.json) records them, all new theorem locations and the freshly hashed 1,030-module local dependency closure. Existing foundational receipt chains are reused through VAULT-CONFIG-ROUND3/ROUND5-REUSE; missing X20 objects were compiled from committed sources only: StateRuntimeLogs5 (`dep-runtime-01`), StateWriteLogs5 (`dep-writes-01`), StateHandlerLogs5 (`dep-handler-01`) and StateMarkerAdmission (`dep-marker-01`). No emission rebuild, manifest replay, runtime/adversarial suite or conservation suite was requested or run.

[ROUND6-AXIOMS](VAULT-CONFIG-ROUND6-AXIOMS.json) records all 41 final theorem audits. The only logical axioms are propext, Classical.choice and Quot.sound. Every one of the 61 external axioms is checked against its X20 external declaration **and** its pinned Pool external-template name and mapped by exact Rust doc path to the corresponding row of the research `3dbb6b35d880` Pool trust map. Shared Pubkey/Hash/hashv declarations retain their shared X20 identity. No unmapped or forbidden final axiom remains. The equality row is the sole external behavior contract used; other external results are retained as source equations, not supplied with invented semantics.

Landing review is recorded in [ROUND6-LANDING](VAULT-CONFIG-ROUND6-LANDING.json). Full sources, elaborated checks and axiom outputs are in [ROUND6-STATEMENTS](VAULT-CONFIG-ROUND6-STATEMENTS.md). The compile-free [collector](VAULT-CONFIG-ROUND6-COLLECT.py) documents inventory generation.

## Handoff

Established: every successful computed AS8I/AS8C/AS8D/ASQ8 WRITE has an input-account/source-role witness, original Pool-or-System owner admission, emitted WRITE success and all checked source-range facts; every such target differs from a Token-owned vault key under the exact pending entry-owner clause and distinct target identities. AS8C's checkpoint is explicitly a separate source kind. All twelve final modules compile cleanly in X20 with 41 accepted axiom audits.

Retained assumptions: adopted Pubkey equality; actual successful source computation and System identity; for key exclusion, the exact pending entry-owner clause, Token-owned vault and distinct target program identities. No bounds/preservation callback was added. Validation run: focused compiles, statement/axiom/source-hash audits and landing review; unchanged dependencies reused. Remaining blocker: source/read-back lengths and ownership at physical WRITE predecessors, and broader rejected-log coverage if required. Next deliverable: close that physical correspondence and instantiate round 3 at every WRITE. The fold induction and conservation remain out of scope. Status: target not yet established.
