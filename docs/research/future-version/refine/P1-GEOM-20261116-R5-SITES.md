# Round 5 — duplicate-occurrence site search

Report only; no duplicate-binding theorem is claimed. Pinned Rust revision:
`3df10bfced17a0b4a4ef65c638c03291e0d46cc5`. Line numbers below are the pinned
verifier `AspisX1/Funs.lean`, SHA256
`7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3`
(checked against the host and the inspected local read-only copy).

Scope: every emitted verifier function consuming an opening occurrence,
all three merged trees, their parent construction, query sampling, wire rows,
and final query-weight accumulation. Rust source files inspected at the pin:
`one_tx.rs`, `r1_wire.rs`, `compact.rs`, `weights.rs`, `transport.rs` in
`crates/aspis-r1-cost-probe/src`, and the corresponding emitted bodies.
Client conversion/test-only Rust functions absent from the emission are not
emitted-verifier sites.

## Model selector

`OraclePortStoredDecisionDraftC4.selectedPosition` (line 21 of the ported
source) is a GLOBAL `List.range 22 |>.find?`, with stable earliest position.
`packed` (24) selects payload `[0,480)` for kind 0, `[480,608)` for kind 1,
and `[672,800)` for kind 2. `words` (29) feeds these maps to
`CanonicalCutEnrichedTranscript.wordsFromMaps` (38), then `restore`/`typedRows`
(33/40) install C1 at row 0, C2 at row 2, and folded V at row 30.
`OraclePortSelectedDraft.index` (30) is q[pos] for kinds 0/1 and q[pos]/4
for kind 2. These are the selectors relevant to the arithmetic sites below.
They do not deduplicate the outer 22-term model sums: those sums still use
all positions, but every lookup of a repeated leaf uses the first payload.

## Occurrence-sensitive consumers

All `one_tx` names below have prefix
`aspis_r1_cost_probe.verifier.candidate.one_tx`.

| Emitted function and Funs lines | Repeated index and bytes read/accumulated | Model first-occurrence definition | Rust duplicate check |
|---|---|---|---|
| `base_accumulate_loop.body` 7775–7817, `base_accumulate` 7843–7851; via `base_query` 7758–7770 and `base_query_loop1.body` 7670–7735 | Every i=0..21 contributes C1 base fields from occurrence i, bytes [0,480), 26 lanes; repeated q[i] would use independent payloads | `packed … 0`, `words.c1`; model `MatchingSupport` / `AspisPairResidual.firstResiduals` evaluates W at the selected query points | **Nothing** in these kernels. Canonical scan checks encoding, not duplicate equality. Later tree 0 compares **digest equality** only. |
| `extension_lane_loop.body` 6653–6733, wrapper 6758–6767, `which=2` | Every occurrence's C1 QM31 tail at offsets 120*s+104, s=0..3 | `packed … 0`, `words.c1` (lane 28) | **Nothing** locally; later tree 0 **digest equality** only. |
| Same `extension_lane_loop.body`/wrapper, `which=0` | Every occurrence's first C2 QM31 lane at 480+32*s | `packed … 1`, `words.c2` (lane 26) | **Nothing** locally; later tree 1 **digest equality** only. |
| Same `extension_lane_loop.body`/wrapper, `which=1` | Every occurrence's second C2 QM31 lane at 480+32*s+16 | `packed … 1`, `words.c2` (lane 27) | **Nothing** locally; later tree 1 **digest equality** only. |
| `second_fold_loop.body` 7099–7225, wrapper 7255 onward; coefficient pushes 7146–7174 | Every occurrence contributes all four WideExact values in [672,800) to the second-fold LHS / returned rhs2; q[i]/4 may repeat even for distinct q[i] | `packed … 2`, `words.final`; `QueryResidualBridge.values` and `rhs2Of` use the single V map | **Nothing** locally; later tree 2 **digest equality** only. |
| Same `second_fold_loop.body`, right accumulator 7175–7185 | Every occurrence supplies v[q[i]%4] to the first-fold RHS / returned rhs1; same repeated q[i]/4 issue | `packed … 2`, `words.final`, `MatchingSupport.match0` / first residual | **Nothing** locally; later tree 2 **digest equality** only. |
| `merged_tree_loop.body` 10835–10893, tree=0; caller `merged_merkle` 10938–10957 | Reads/hashes every C1 occurrence, retains first sorted representative for index q[i]. `batch_leaf` 4164–4183 uses [0,480), salt [608,640) | Merged model `OraclePortFrozenOrder.hashLeaves` / `AspisOneTx.verifyMerged`; representative payload is earliest position (and arithmetic uses `selectedPosition … 0`) | **Digest equality** at 10876–10883 against previous retained 32-byte leaf digest. No payload or salt equality. |
| Same body, tree=1; caller 10958–10965 | Reads/hashes every C2 occurrence; index q[i]. `batch_leaf` 4184–4195 uses [480,608), salt [640,672) | Same merged model, kind 1; `selectedPosition … 1` | **Digest equality** only, same comparison. |
| Same body, tree=2; caller 10966–10972 | Reads/hashes every folded occurrence; index q[i]/4. `batch_leaf` 4196–4211 uses [672,800), salt [800,832) | Same merged model, kind 2; `selectedPosition … 2` | **Digest equality** only, same comparison. |

`fold_sums` (8040–8150 successful path) composes all six arithmetic rows
above; `first_fold_base` (6876–6940) and `first_fold_extension`
(6949–7016) consume their already accumulated results. They do not introduce
another opening-occurrence selection site. `second_fold` supplies both
accumulators in one traversal; its two rows above identify the separate
model consumers, not two source loops.

## Duplicate query draws and reachable domain

`aspis_core.r0_transcript.QueryScan.scan_loop.body` (2910–2941) tests
`contains` on the accepted prefix. A repeated candidate increases the draw
count but is not appended. There is no payload comparison here: candidates
are integers, and integer equality implements deduplication. The model's
`Q22SamplerProgram` uses the same selection; `LiteralQueryRead.decode`
requires Nodup, length 22, and range <262144. Context therefore has distinct
q[i]. Exact duplicate q[i] rows in the table describe the raw helper domains;
they cannot occur for the caller's selected q once native/query alignment
is established. Folded duplicates q[i]/4 DO remain possible, including across
the former batch boundary at positions 9/10. This distinction applies to
C1/C2 leaf indices as well as the base and extension arithmetic.

## Duplicate parents in all three trees

`merged_keys_loop0.body` (10699–10720) packs `(index<<8)|position`, with
index=q[i] for trees 0/1 and q[i]>>2 for tree 2; sorting
(10744–10831) retains the position tie breaker. The model `hashLeaves` ALSO hashes and checks duplicate digests; it retains
only the first representative for the subsequent tree. Thus these three
authentication rows are duplicate-check sites, not a claim that the model
omits their digest checks. Initial duplicates in EACH
tree are exactly the three `merged_tree_loop.body` sites listed above.

`multiproof.merged_level_loop.body` (5878–5992), used by
`verify_counting_merged_loop.body` (6044–6081), reads both occupied sibling
digests when adjacent indices satisfy `next = index xor 1`, hashes them once,
and advances i by 2 (5901–5921). Otherwise it reads one supplied sibling,
hashes in parity order, and advances i by 1 (5923–5991). Thus distinct
children sharing a parent are BOTH inputs to its construction; the model
`OraclePortFrozenOrder.runLevel` / `runLevels` likewise combines both. There is no first-child-only
model selection here and no duplicate-payload equality test to report.
After leaf deduplication, sorted distinct child indices yield distinct output
parents by this paired traversal. At deeper levels of trees 0, 1 and 2 this
is shared parent construction, not independent duplicate-parent occurrences.
The same applies to shared higher ancestors. No additional first-occurrence
payload consumer was found in the parent/slot/padding traversal.

## Rows and other exclusions

- Wire/transcript rows: `r1_wire.Prefix.parse` (13347 onward) reads fixed
  positional rows 0..26 with `parse_record_at` (13314–13339);
  `Prefix.record` (12500–12512) indexes that fixed array. There is no scan
  selecting the first matching row id. `validated_record` (12516–12562)
  explicitly rejects a requested row different from `next_row` with RowOrder.
  Compact expansion follows a bounded increasing row counter. Model
  `semanticRows`, `rowBytes`, and literal readers also use fixed positional
  rows. Repeated tags/payload bytes in different positions do not cause
  model first-occurrence lookup. No additional duplicate-row site meets the
  requested criterion.
- `query_weight_mle_pairs_loop0.body` (9965–10010) visits every geometry
  line_z even when folded query nodes repeat. Model `qweight`/`basisE` also
  sums over all 22 positions with their rho powers; it does not select only
  one occurrence. This site reads derived geometry, not independently
  supplied duplicate payloads.
- `canonical_scan_loop.body` (4001–4020) and `scan_opening` (3955–3994)
  inspect every opening's encoding. Model packed parsing checks every
  opening too. These are not equality checks between duplicate openings.
- Repeated inactive masks in `weights` group and ADD coefficients; the
  model inactive relation likewise sums coefficients. There is no
  first-occurrence-only value semantics. S2 coefficient-to-row transport
  permutes five base-4 digits (TAU=[3,4,2,0,1]); it does not alias row indices.
- Generic field/dot kernels accumulate caller-supplied entries but do not
  select a model query/leaf/row index independently. Their relevant concrete
  callers are enumerated above. No legacy `batch_tree` verifier body is
  present in this pinned emission; client conversion and test-only helpers
  are not extra deployed sites.

The binding lead ruling remains in force: no payload equality is inferred
from digest equality. `SecondFoldEndpoint` and the join are unchanged.
