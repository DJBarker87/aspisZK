# For the landing lead: the one-payment privacy bound at the real payment

Branch codex/pv-satisfier-20261127. Source of the packaged result: the commit that records this note (its parent is the manifest commit 6dbf0a1258bb76144cfdea91c4fb5350c4e737f1, which holds every file named below; supersedes the earlier packaging at 3c18fed6fc6, whose SatPayment lacked an import). Composition record, target not established.

## Files (all under evidence/satisfier-20261127/)

- MANIFEST-ADD-SAT-66.tsv: 73 modules, exactly the local modules in the import closure of lean/SatBoundAudit.lean that are not in artefact/selection/SELECTION.tsv. Each has a successful receipt at its current bytes in CLEAN-LEDGER.tsv (clean replay, below); the older ledgers are no longer the evidence.
- ORDER-ADD-SAT-66.tsv: the same 73 modules in dependency order.
- Closure check (tools/manifest_final.py, mechanical): every import of every new module is a toolchain/Mathlib/Aeneas library, another new module, or a selected module whose bytes at its tip_path match the selection hash; 4,343 selected modules were reached, 0 problems. Closed: yes. closure-check.py on the manifest commit with root SatBoundAudit: 4,388 modules, MISSING 0, AMBIGUOUS 4 (the inherited pairs BinMerkle32Path, BinMerkleNodeCodec, EmptyRoots, Occupancy).
- NOT-IN-MANIFEST.tsv: the 26 other files in lean/ with the reason (probes, superseded audits, earlier-pass modules the final chain does not import).
- AUDIT-SAT-66.txt (exact Lean output of the audit, receipt j185) and AUDIT-SAT-66.tsv (declaration, logical axioms, opaque library constants, statement text). The audit file is lean/SatBoundAudit.lean: no `open`, full names.

## Headline declarations and expected axioms

All six print exactly the three logical axioms propext, Classical.choice, Quot.sound plus, for the four Satisfier declarations, the same eleven opaque translated-library constants, and no sorryAx.

| declaration | file | expected axioms |
|---|---|---|
| PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps | SatEpsFinal | logical three only |
| PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100 | SatEpsBound | logical three only |
| PTOP.Satisfier.Payment.privacy_one_spend_inhabited | SatCloseFinal | logical three + the eleven |
| PTOP.Satisfier.Payment.privacy_one_spend_plugs (conclusion True) | SatClosePlug | logical three + the eleven |
| PTOP.Satisfier.Payment.real_payment_privacy | SatBoundReal | logical three + the eleven |
| PTOP.Satisfier.Payment.real_payment_privacy_100 | SatBoundHundred | logical three + the eleven |

The eleven opaque constants (Aeneas function constants with no value law, inherited through the target's own definitions): alloc.collections.TryReserveError, alloc.vec.Vec.dedup, alloc.vec.Vec.reserve, alloc.vec.Vec.try_reserve_exact, core.num.U16.count_ones, core.num.U16.trailing_zeros, core.num.U32.reverse_bits, core.slice.Slice.sort_unstable, core.ops.range.RangeInclusive.contains, and the two core.option.Option try-trait constants (from_residual and branch).

## What the new declarations say

real_payment_privacy (lean/SatBoundReal.lean, receipt j183, 3.3 s) is a proof-valued def whose type is the conclusion of privacy_one_spend_final_eps at the payment's values with epsPole := 0: for every two-phase observer d with budgets Q1, Q2, the absolute difference between the real-game mass and the baseline mass is at most Q1/2^186 + (Q2+1256)/2^159 + 1/2^108 + 1/2^200 + 8*0 + 56/2^190. Its arguments are platform, std, trailing and d. Its type is inferred from the application (a second written statement was avoided); the first two shapes failed to type-check (j181: tactic-mode body left the type unresolved; j182: the type mentions proof terms that depend on a local `have`), the third compiled.

real_payment_privacy_100 (SatBoundHundred, receipt j184) has the same hypotheses and concludes the same difference is at most (Q1 + Q2 + 1)/2^100, by privacy_one_spend_eps_100 with epsPole = 0. This is a rational inequality about one expression. It is a one-spend bound for one observer, not a campaign or release claim.

## The three retained hypotheses (accepted as named trust-boundary assumptions)

I1.PlatformWord64 (numBits = 64), I2.StdRangeInclusiveContains (law of core.ops.range.RangeInclusive.contains), I3.StdU16TrailingZerosAdopted16Nov (law of core.num.U16.trailing_zeros; the terminal's selectors call it, so no proof can avoid it). They are rows the owner adopted earlier and the lead accepts them as named assumptions. They appear as explicit arguments; none is asserted as an axiom.

## Two caveats (from CLOSE-RESULT.md)

1. The payment's cells are tied to the native fixture by an exported binary and its checksum, not by a Lean proof of the client's execution. compiled-c1.bin has SHA-256 b96469345432d7692f1ff7004bcd6285bcc3adc79bd8d0f7ce512071e9a29973 (cert/r026, EXPORT.json lists every exported artefact with size and hash).
2. The finite facts are checked on bankCompilation, an auxiliary Lean value of type I1.Compilation that holds those cells. It is not asserted to be the native compiler's return value; the theorem is about Payment.pre.

Also unchanged: the wallet law is the permitted product law, not a property of the payment, and the implementation security target is not established.

## Generator

The Rust exporter is the small independent crate evidence/satisfier-20261127/gen (Cargo.toml, Cargo.lock, src/main.rs, vendored dependency sources under gen/vendor, hashes in RUST-VENDOR.tsv and RUST-SOURCES.tsv; close-pass Poseidon generator in gen/close). Regenerate the exported data on the build host with

    tools/run_rust.sh <label rNNN> export     (wrapper; runs tools/host_rust.py)

which executes, in a capped scope (MemoryHigh=3G, MemoryMax=4G, swap 0):

    cargo run --release --locked --offline -j 1 --manifest-path evidence/satisfier-20261127/gen/Cargo.toml -- $EXPORT <source revision>

then tools/fetch_export.py <label> <revision> retrieves and hash-checks the artefacts. The manifest-validation form is `-- --check $EXPORT`. Toolchain 1.94.1; details in BUILD-RECORD.md.

## Correction after the landing lead's clean build, and the clean replay

The landing lead's build failed at SatPayment (line 110, unknown identifier PTOP.Satisfier.F): SatPayment used SatFields without importing it, and the lane's earlier receipt had found SatFields through a stale object in the lane's own object directory. Fix: one added line, `import SatFields`, in lean/SatPayment.lean (sha256 36f1e783... to 363651da85ba85b7bdc4da4aaf86fb2315851549a54235a5f3edd04c9ab59a62). No statement or proof changed. IMPORT-FIXES.tsv records it; it is the only import fix, because the clean replay exposed no other. Source commit of all replayed bytes: 4362e3ea4821da870bc5264b08e5e77121e55854.

All 73 manifest modules were compiled in the order of ORDER-ADD-SAT-66.tsv in a fresh, empty object directory, with a search path made of that directory followed only by the selection and carried object directories (the same non-lane entries and order as BUILD-RECORD.md) and the library directories, and no directory of this lane's earlier outputs on the path. Result: 73 of 73 exit 0, 0 failed, 0 blocked; longest 105 s (limit 600 s); peak RSS at most 4.75 GiB; swap 0; per-module values in CLEAN-LEDGER.tsv; the path used is recorded as relative names in the replay (no host paths here). The audit output of SatBoundAudit from this clean directory is byte-identical to AUDIT-SAT-66.txt, so the statement texts and axiom lists, and AUDIT-SAT-66.tsv, are unchanged. Closure check on the manifest commit with root SatBoundAudit: 4,388 modules, MISSING 0, AMBIGUOUS 4 (same inherited pairs); manifest_final.py: 73 new modules, 4,343 selected reached, 0 problems. Tool: tools/clean_replay.py (runs on the build host, three compiles at a time, same scope caps).

## Validation that ran (before the correction)

Lean only, on the build host through tools/run.sh (turn.sh admission, MemoryHigh=5G, MemoryMax=6G, MemorySwapMax=0, 600 s limit, 62 GiB disk floor), five compiles j181 to j185 (two failed shapes, SatBoundReal, SatBoundHundred, SatBoundAudit); peak RSS at most 4.8 GiB, swap 0. All other module receipts were reused at unchanged bytes then; that reuse is superseded by the clean replay above. No Rust, SBF or Aeneas job ran. The landing lead's frozen replay of the 73 modules remains their own run.
