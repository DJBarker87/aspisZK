# R-BIND round 1: port, impact, rebuild design

Internal research/future-version record only. Lead review boundary: **the dependent R33 rebuild has not started**. Status: target not yet established.

## Decision and layout check

Use the existing PIN2 model correction, including its fields **inside `R0P.Public`**. No new parser, suffix side channel, Rust change, emitted-Lean change, or Aeneas change was made. The 14 research sources are byte-identical in `lean/refine/bind/`; [provenance](r-bind/source-provenance.json) pins the research revision, paths and SHA256, and [port diffs](r-bind/port.diff.txt) records an empty diff for every file.

The pinned Rust is `3df10bfced17`, `crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs`. Reading `private_public`/`withdrawal_public` (1338–1374), `Public::semantic`, and `Public::public_bytes` (2181 onward) establishes the following exact suffix after `after.next_frontier`. [Verbatim excerpts](r-bind/layout-source-excerpts.txt) retain the code, alongside the unmodified model implementation.

| Bytes, in order | Rust | PIN2 model |
| --- | --- | --- |
| 32 bytes | `p.pool`, unchanged byte order | `encodeBytes32 c.pool = c.pool.val` |
| 32 bytes | `p.deployment_domain`, unchanged byte order | `encodeBytes32 c.deploymentDomain` |
| one byte | `u8::from(p.destination.is_some())` | `encodeDestination`: `none => [0]`, `some d => 1 :: d.val` |
| 32 bytes iff flag = 1 | destination unchanged byte order | the same `d.val` |
| end | `Ok(out)` immediately after the optional destination | `decodeAfter` requires `rest.isEmpty` |

The Rust constructors make destination `None` on transfer and `Some(public.destination_token_account)` on withdrawal. The model's `PublicOptionShape.check` requires the same variant/destination pairing; `readDestination` accepts only 0 and 1. Field bytes preceding this suffix remain the existing little-endian canonical-field encodings. No layout discrepancy was found by reading. This is a source layout comparison, **not** the emitted serializer equation.

Zero-based suffix offsets: transfer pool `[1455,1487)`, domain `[1487,1519)`, flag at 1519, end 1520; withdrawal pool `[1427,1459)`, domain `[1459,1491)`, flag at 1491, destination `[1492,1524)`, end 1524. Thus suffix sizes are respectively 65 and 97 bytes. Pool and deployment bytes are not field elements and impose no field-canonicality constraint.

## Focused port result

All 14 modules compiled unchanged under Lean 4.36.0-rc2. The source set comprises Core, PublicOptionShape, both public-byte codec modules, R1PublicCodecAgreement, PublicCodecAgreement, SemanticPublicWire, its RoundTrip/Sound/Injective/Surjective proofs, SemanticPublicByteBinding, SemanticPublicCodecComplete, and PIN2_PublicWireTeeth. There were **zero proof patches and zero statement edits relative to PIN2**.

The first compile was the smallest changed dependency, `R0P.Core`; each subsequent module had its focused predecessors compiled first. Each launch checked absence of `W/p0/HOLD`, used its own `FV_CAP_G=8 fv_slot.sh` attempt with no swap, and ran Lean `-j1 -M7000 -DElab.async=false`. Overlay: `W/p0/bind/objs`, then the verifier environment of record by reference. No object tree was copied. The emission hash/environment check passed all four pins before compilation. None of the field-abstraction modules was needed: this port imports no emitted code.

`BindPortAudit` separately prints the complete elaborated statements and axioms of 106 public theorem names. [Audit output](r-bind/host/audit-public.log) is authoritative for the port's full statements, including inferred typeclass parameters. Every audited theorem uses a subset of `propext`, `Classical.choice`, `Quot.sound`; no external contract, platform-width hypothesis, new axiom, sorry, or reduction axiom is present. These are model/codec theorems, not source-to-model refinement. The [source theorem index](r-bind/theorem-statements.json) supplies every theorem's full source statement and file:line, including private helpers. The model's generic field/typeclass assumptions, canonicality, length, parser-success and wire-shape premises are retained exactly as in PIN2; none is presented as discharged for arbitrary emitted runs.

[Compile receipts](r-bind/host/compile-receipts.json) retain target, command, source SHA256, exit, wall time, peak RSS, swaps, cgroup cap/admission and exact axiom output. The source revision before this lane is in provenance; the committed port files are identified by SHA256. An initial audit generator attempted to print private names and failed; the corrected public-name audit passed. Two baseline statement-inspection attempts failed on syntax/type inference; the final inspection passed. These were inspection harness errors, not source-port failures or memory failures; all failed receipts are retained.

## Exact R33 impact and cost

Roots: `AspisR33FailureBoundModel` (both named top bounds) and `AspisR33Correspondence` (R33 versus the old verifier, including `run_effective`, `run_agreement`, `old_accepts_new`, `new_accepts_old`, `prover_accepted_iff`). The actual baseline import graph has 7,457 modules in their union closure. Of these, **550** reach `R0P.Core`: Core itself, 12 direct importers, and 537 further transitive importers. The complete module list, direct/transitive classification, source paths, import edges and per-module timing references are in [impact.tsv](r-bind/host/impact.tsv); [impact.json](r-bind/host/impact.json) gives the counts and sorted list. No affected source was missing.

The direct importers are PublicOptionShape, R0P.Asset, R0P.CopyConstants, R0P.CoreExt, R0P.EmptyRoots, R0P.Occupancy, R0P.Path, R0P.PoseidonConstants, R0P.Positive, R0P.Positivity, R0P.Value, R1TraceValueDecode. Core is counted separately, not as its own direct importer. Thirteen of the 550 are already in the port set; PIN2_PublicWireTeeth is a new consumer outside that baseline closure. The remaining **537 dependent modules have not been rebuilt**.

The scan is reproducible with [impact.py](r-bind/impact.py). [Input hashes](r-bind/host/input-hashes.json) pin the import graph and receipt tables used. It uses the graph's actual imports, not a name-based guess or the older PIN2 closure. The old research impact-scan is a historical comparison only: its `deps_R0P.Core.txt` lists 10,585 modules in its different universe; 449 overlap the present affected closure. The [comparison](r-bind/historical-impact-comparison.json) records the 101 present modules absent from that old list, including later R33 work.

Historical cost: 463 affected modules have X6 per-module timing files from the cumulative X6b-p20 workspace, totaling **2,422.42 seconds**; 43 R33 modules have P0-ENV receipts, totaling **210.51 seconds**. The remaining 44 were marked reused in X6, without X6 per-module timing; their older X3/pass2 timing files total **288.07 seconds** and are explicitly marked **older-toolchain proxies** in the table. Total scheduling estimate: **2,921.00 seconds, about 48.7 minutes serial**, before repairs, admission delays, and the final coherent audit. This is an estimate, not a measured new-Public replay, and not 550 newly timed X6b-p20 compilations. Largest historical per-module RSS is 6,234,036 KiB; retain the 8 GiB/no-swap cap and investigate failures rather than raising it.

## Statement impact: carriers versus bound syntax

A compiled read-only inspection of the **baseline** closure finds **537 theorem statements directly containing the constant `R0P.Public` in their elaborated type**. This includes generated/auxiliary theorem constants. Their exact names and full types are in [impact-audit-types.log](r-bind/host/impact-audit-types.log), produced by `BindImpactAudit.lean`. This is the exact direct-type list; additional statements refer to Public indirectly through structures, relations, parsers, or experiments. It is not a count of required textual theorem edits. The baseline inspection excluded the bind overlay, and its old-environment object was moved to lane quarantine so it cannot seed the corrected rebuild. The separate lexical source inventory is supplementary and includes other carriers named Public; it is not the semantic classification.

Every one of these direct types must be re-elaborated over the enlarged carrier. This includes residual/trace theorems, extraction and returned-relation theorems, field maps, raw-public conversions, option-shape and wire-codec results. Old record constructors, destructuring proofs, and field-map constructions may require explicit handling of the three fields. Model-to-model maps must carry these raw bytes unchanged; they must not erase them. The statement-specific semantic changes introduced by PIN2 include canonical binding lengths and destination shape, constructors' extra fields, updated-record lemmas' length/destination premises, encoded/parsed lengths 1520/1524, and byte uniqueness including the binding tail. The [statement-delta ledger](r-bind/pin2-statement-deltas.json) gives the exact before/after source statements for all 39 changed or added theorem declarations relative to PIN2's release-originals (including private helpers and the five new teeth). These are historical PRE-binding → PIN2 changes; PIN2 → 4.36 has no statement changes. The compiled PIN2 statements are the specification, not a license to weaken downstream statements.

`LiteralTranscript.Public` remains a byte-bearing transcript carrier. Its name occurring in a theorem does not itself mean that theorem's carrier layout changed. However, `SelChecks.decoded : R0P.Public ...` and `publicParsed` now decode a complete bound statement. The relation, trace-witness extraction and failure event must use that same complete decoded statement. Residual families still do not read the new bytes: carrying/binding those bytes does not by itself establish settlement-authority correctness.

The source statements of `failure_bound40P_model` and `failure_le_per_query_model` should remain byte-identical: D, P, Q, the universal oracle-query bound hq, the per-query theorem's `Q ≤ 2^150`, the probability expression and every numerical constant/RHS stay unchanged. The definitions underneath `AspisR33.exp`/`failureMass` are recompiled over the corrected parser and carrier. This is a semantic model correction, so the old theorem objects are not evidence for the corrected event. The R33 correspondence statements should likewise keep their hypotheses and equalities: they compare two model executions that must both be rebuilt over the same corrected parser. No obstruction to those unchanged top statements has been proved in round 1; neither has their corrected replay been established. Any necessary statement change must be escalated with the exact before/after type, rather than silently adding a binding assumption.

## Rebuild after lead review

Use the pinned shared object sets only as **references**. Keep bind objects first on LEAN_PATH and topologically recompile all 550 affected baseline modules into the lane overlay, preserving the current 13 already validated source hashes. Port proof-only incompatibilities without silently changing the PIN2 statements. For an affected module, require every affected predecessor's corrected object and source hash before compiling it. Do not let a stale dependent object from X6 or P0-ENV satisfy an affected edge: the build driver needs an explicit affected-module success ledger. Unaffected dependencies remain referenced, never copied. Do not import the old-environment inspection object.

Stage direct record consumers and field maps first, then spend relation/extractor, parser consumers, R33 checks/acceptance/experiment/failure chain and correspondence. Verify preservation of pool/domain/destination in each Public map and whole-record equality. Compile the smallest failed module first; inspect symbolic shape before any concrete reduction. One capped scope at a time, fresh attempt names, HOLD check before every launch, footprint below 3 GB, replacements by temporary write plus rename and obsolete artifacts moved to lane quarantine. The final step is one coherent closure/axiom audit and one approved manifest replay, with complete receipts; do not rerun unrelated runtime/reproducible-build gates.

## Acceptance gates for the next round

These gates are **required, not claimed complete by this design**. The generic rejection theorems have compiled in round 1; the real-fixture accepted-run theorem and full emitted serializer equation have not.

1. **COMPILED ACCEPTED-RUN.** Use the actual recorded withdrawal settlement under `evidence/aspis-freeze-20261112/devnet/receipts/ASPIS_spend/`: `withdrawal-proof-plan.json`, `withdrawal-settle-recording.json`, and `withdrawal-settle.json`, plus the recorded pre-state checkpoint/frontier and proof-account afterstate needed to reconstruct `Public::semantic().transition`. The accepted transaction is `2x4Hy6bA8wcEMHHtYiv98RRvUi73aT2YZpfojbnba3jT1NvRMNiHwHnqRxcnnTiL6pXbBmGwhLGci4kFLfmyCa8J`, slot 521357198, recorded finalized with no error. The transfer counterpart is also inventoried. [Candidate provenance](r-bind/accepted-run-candidates.json) pins exact Git blobs/SHA256, request bytes, account lists, and settlement outcomes. Expected pool is `8Vst5yiuUKaBBDMSYxLyXdWGw9bYkD5pHKS7ZjVtZTGN`; expected domain is 32 repetitions of byte `05`; expected withdrawal destination is `DS6q8m2HspbTzagTA4KMbzsQMBpU13Aarjf2WYLpgVM9`. The transfer must have `destination = none`.

   Extract complete bytes independently using the pinned serializer's field order and documented request/transition codecs, retaining every input blob/hash and extraction offsets. The transaction instruction bytes themselves are not `public_bytes`; request bytes alone omit transition frontiers. Do not manufacture the fixture by encoding an arbitrary model Wire or merely assert that some real transaction exists. Compile a theorem `parsePublic recordedPublicBytes = some expectedPublic`, with explicit binding-field equations and `#print axioms`, using symbolic codec/round-trip lemmas for repeated frontier structure. Check the independently extracted bytes equal the emitted serializer output once that equation is available. This is a finite honest-run acceptance check, not arbitrary-input refinement or proof of the cryptographic bound. The historical freeze deployment's source/artifact pin must be distinguished from the 16-Nov pin when claiming the equation.

2. **Teeth.** Compile concrete mutations of the same extracted accepted bytes: append one byte; replace the destination flag by 2; encode a withdrawal with flag 0 and no destination; encode a transfer with flag 1 and 32 destination bytes. Each must parse to none. The port already proves generic `trailing_rejected`, `bad_destination_tag`, `withdrawal_without_destination_rejected`, and `transfer_with_destination_rejected`, plus old-layout rejection; use these named symbolic results rather than brute-force normalizing large concrete frontiers. For flag 2, compose `bad_destination_tag` with the decoder prefix steps (the existing theorem is about `readDestination`, not by itself the full parser).

3. **Emitted byte equation.** P2-SEM branch `974a0882977ef9b6db1e33e6cb75252d2d6daf79`, `P2-SEM-ROUND2.md`, currently proves `public_fields_loop_bytes` and `public_fields_bytes` for canonical fields under explicit vector-capacity bounds. Its record explicitly says the complete serializer/model-codec equation is still open. Reuse these results and any subsequently landed full equation after hash-checking sources and emission pins. Required endpoint: actual successful emitted `Public.public_bytes` returns exactly the corrected model's bytes, including binding tail, with canonicality/capacity caller obligations proved or explicitly propagated. No full emitted equation is assumed in the port or smuggled into a structure.

The next deliverable after lead review is the coherent affected-dependency overlay and compiled real-fixture acceptance check, followed by the byte-refinement join when P2-SEM supplies it. No claim about deployed acceptance-probability security is established here.

## Lead review (zk-11, 16 November 2026): rebuild APPROVED

Accepted:
- the byte-for-byte layout check (suffix layouts agree);
- the 14-module port with zero proof patches and zero statement edits relative to PIN2;
- the impact count (550 modules, about 49 min serial);
- the staged topological rebuild design, with its explicit affected-module success ledger. A stale X6 or P0-ENV object must never satisfy an affected edge.
The top statements failure_bound40P_model and failure_le_per_query_model, and the R33-NV correspondence statements, must stay byte-identical. Any required change stops the lane and comes to the lead with its exact before/after type.
Acceptance gates 1-3 above are binding as written. For gate 1, the fixture is from the freeze deployment (3d700effcab, 12 November). Record whether pair_forest_semantic_terminal.rs public_bytes and its callees are text-identical between 3d700effcab and the pin 3df10bfced17 (git diff over the function span). If they differ, the fixture still validates the corrected model parser on real deployed bytes, but the record must say which serializer produced them.
Resources: one capped scope at a time, as designed; the rebuild runs as a series of focused compiles, not a package-wide replay. Stop and review at 24 GiB or ten minutes without a new compiled target.
Status: target not yet established.

### Addendum to the lead review (zk-11, 16 November 2026)

Reporting requirement for round 2 (lead, after zk-73's review; binding). "Statements byte-identical" is true of the TEXT, not of the theorem: the same text now quantifies over an extended carrier and a corrected experiment. The round-2 record must therefore give:
(a) the before/after of `structure Public` (R0P/Core.lean) and of SelChecks.publicParsed / decodeAfter;
(b) this sentence, verbatim: "statement text identical; carrier R0P.Public extended by three fields; the experiment's public parse now accepts exactly the deployed layout; the theorem is the corrected one, not the old one";
(c) and (d): withdrawn by the lead (16 November 2026); see the superseding note below.
Never write "statements unchanged" without (b).

Superseding note (lead, 16 November 2026): pushed records give only (a) and (b).
