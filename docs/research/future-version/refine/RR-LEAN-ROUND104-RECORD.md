# Round 104 — deterministic-index interpreter law; requested deliverable incomplete

Status: target not yet established.

Merged origin/future-version first: 2ecf753c61f → 2da332ef8b8, fetch and merge exit 0. Client pin remains aee17fea8c4c1a015fe04de70cef1a283be2519e. Read /Users/dominic/ZK/AGENTS.md completely, Round55's thirteen obligations, and the Round103 lead review at RR-LEAN-ROUND21.md:7495. Two new Lean modules only. No existing Lean, Rust, emission, library or key changed. The requested master-record append is the only modification to an existing file.

## Exact claims

Full line-numbered statements and proofs are in RR-LEAN-ROUND104-STATEMENTS.md.

* AspisRR104IndexedPrefixLaw.lean:41 `AspisRR.Round104.indexedPrefixDisintegration` proves the Prop `IndexedPrefixDisintegration` (:30). For every output type O, deterministic natural query position i, program p, initial cache t and rational score on its complete view, lazyMean p t score equals the expectation of stopping before query i and then interpreting the actual residual under its actual pre-answer cache. The terminal-before-i branch retains its original score. The residual branch prepends the actual prefix log. All query occurrences, including cache hits, increment the index. There are no hypothesis premises, probability contracts, normalization assumptions, or acceptance/coverage premises. O/i/p/t/score are universally quantified data. The proof splits cached and fresh branches; it never divides by a zero-mass prefix.
* AspisRR104TracePrefixLaw.lean:31 `materialize_eval` proves, for every oracle H and chronological Trace SRun O, exact equality of both the query log and the entire observation of `materialize T` with `VisitTrace.run H T`. H/T are universally quantified data, not contracts. All four origins and completed invocation records, including their actual `after` suffixes, are retained. Completion suffixes are computed at the terminal observation; they are not made available to a prefix selector.
* AspisRR104TracePrefixLaw.lean:44 `trace_indexed_law` specializes the exact stopped interpreter law to arbitrary rational scores on the complete chronological observation. O/i/T/t/score are universally quantified data; no law, provider, honesty, budget or security-event hypothesis occurs. This applies to the existing game/experiment query tree without replacing it or dropping private data.

All three are mathematical interpreter/model lemmas. None is a source refinement, selected-root law, accepted-event inclusion or campaign coverage theorem. In particular, the stop result contains the residual program; no theorem here constructs the requested prefix-only chain/root/owner selector from the past data and current input. Neither `E_i`, its required accepted-event inclusion, nor the selector-count sum has been proved.

## Conditioning audit and remaining work

The exact deterministic-index disintegration is proved, not supplied as a new law hypothesis. Its full Lean Prop is `IndexedPrefixDisintegration`; it is discharged by `indexedPrefixDisintegration`. These results do not identify a law fact independent of, or inconsistent with, ConditionalTableLawFixed. No additional law was assumed, and no false-obligation/extra-law STOP ruling is claimed.

The requested one deliverable is incomplete. The remaining proof work is the actual prefix-only Q22 chain/root/owner selector, its agreement with Round103's existential earliest cut, the fixed-prefix scanner-bound specialization for that selector, the accepted reused-event inclusion off the charged events, and the paid-family plus ONE final-verifier-slot sum. A fixed-index interpreter identity alone does not establish these. Obligation9 therefore stays OPEN. Round103's earliest attachment, chain_overlap, prior_scanner_bound and kernel_one are reused unchanged; they are not being promoted to a campaign result. Obligation4 remains DONE at its accepted conditional authored operational-model scope.

Out of scope: obligations10–13, joins(2)/(3), the endpoint, and Rust conformance. Next concrete deliverable remains the user's same per-index selector/inclusion/sum; it is not replaced by these interpreter helpers.

## Validation

RR-LEAN-ROUND104-RECEIPTS.json preserves all six capped attempts, including four unsuccessful trace-law diagnostics, exact source hashes/revisions and commands, X20 paths, raw stdout/stderr and axiom audits, wall time, RSS, swap, admission and cgroup limits. Every recorded source hash was verified against its recorded committed revision. Final successful focused checks:

| Target | Receipt under W/receipts | Source revision | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---|---:|---:|---:|---:|
| AspisRR104IndexedPrefixLaw | rr-r104-prefix-law-1 | d1cc9ed549b | 0 | 2.36 s | 4438352 | 0 |
| AspisRR104TracePrefixLaw | rr-r104-trace-law-5 | 166b7818bda | 0 | 2.24 s | 4437040 | 0 |

Each launch checked W/p0/HOLD, used FV_CAP_G=8 bash W/fv_slot.sh with a fresh attempt name and a 180-second timeout, and ran lean -j1 -M7000 -DElab.async=false. One lane scope at a time, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0. The wrapper is W/p0/rr/rr50-compile.sh; the exact argv and source SHA256 appear in each receipt. LEAN_PATH is rr/objs-x20 followed by the exact rebuild-x20/final/lean_path_verifier_bind.txt roots, by reference. No retired overlay or copied object tree. No memory-pressure failure or raised cap.

The final three theorem audits report only [propext, Classical.choice, Quot.sound]. No emitted external axiom occurs. Failed diagnostic logs contain elaborator-generated sorryAx and are retained as failures; no successful final-source entry contains it. The first generic lemma compiled before its dependent trace module. Dependencies from rounds98/102/103 were reused. No package-wide/manifest, Rust, Aeneas, SBF, runtime, or unchanged regression replay was run. Landing review is recorded separately in RR-LEAN-ROUND104-LANDING.json and concerns hygiene only.
