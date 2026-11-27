#!/usr/bin/env python3
"""Generate the continuation report from committed sources and short receipts."""
import csv,json,pathlib
E=pathlib.Path(__file__).resolve().parents[1]
rows=list(csv.DictReader((E/'LEDGER.tsv').open(),delimiter='\t'))
by={r['run']:r for r in rows};lean=[r for r in rows if r['run'].startswith('j')]
status=list(csv.DictReader((E/'HYPOTHESES-STATUS.tsv').open(),delimiter='\t'))
assert sum(r['status']=='discharged' for r in status)==14
m=json.loads((E/'cert/r007/EXPORT.json').read_text());files={r['file']:r for r in m['files']}
m9=json.loads((E/'cert/r009/EXPORT.json').read_text());sp=next(r for r in m9['files'] if r['file']=='semantic-public.json')
closure=(E/'CLOSURE-CHECK.txt').read_text().splitlines()
summaries='\n'.join(line for line in closure if line.startswith(('commit ','MISSING ','AMBIGUOUS ')))
assert 'MISSING from the commit: 0' in summaries
modules=list(csv.DictReader((E/'MANIFEST-ADD-SAT-66.tsv').open(),delimiter='\t'))
selected=list(csv.DictReader((E/'CLOSURE-SAT-66.tsv').open(),delimiter='\t'))
headline=by['j039'];audit=by['j042'];terminal=by['j041']
text=f'''inhabited theorem compiled no; hypotheses satisfied at the real payment 14 of 20 (A 13 / B 1 / C 0); findings: six obligations open, no D established; axioms: headline three logical axioms, terminal/degree also two emitted U16 constants; compiles used {len(lean)}/120; tip: this report commit, latest headline source {audit['source_revision'][:11]}.

The requested privacy_one_spend_inhabited remains unfinished. This continuation
has compiled PTOP.Satisfier.real_payment_fourteen: fourteen exact target
hypotheses at the actual native public record and retained payment witness,
simultaneously. The six open hypotheses are instance_added, degree, valid,
helper_balance_added, material_degree_added and material_cube_added. No target
hypothesis has a compiled false witness. No lead ruling is needed for the next
step. The implementation security target remains not established.

The payment is the deterministic transfer fixture
aspis_prover::r0_fixture::prepare(false), next-pair index zero, current format.
The specific-public-input statement remains Payment.public_input_specific in
lean/SatPayment.lean, source {by['j015']['source_revision'][:11]}. The input is 1520 bytes, tag 2,
SHA-256 {files['public.bin']['sha256']}.
The 16 by 1024 compiled base-field columns have SHA-256
{files['compiled-c1.bin']['sha256']}.
The retained native proof is {files['proof.bin']['bytes']} bytes, SHA-256
{files['proof.bin']['sha256']}.
The {files['issued-challenges.bin']['bytes']}-byte issued-operand export has SHA-256
{files['issued-challenges.bin']['sha256']}.
This is a native fixture payment, not a network transaction.

Native.g, in lean/SatNativeRecord.lean at {by['j037']['source_revision'][:11]}, contains the
actual exported issued field operands and 22 query indices, native S2
coefficient order, first 56 indices, 28 interpolation nodes, physical inactive
schedule with the separate mask pivot erased, native polynomial statement
shifts, selected-mask unit-lane weights, circle-power fibre chart, line nodes
and stored-child chart. The static source/export match is recorded in
cert/STATIC-BINDING.json: 64 masks, 810 inactive rows, 1024 coefficient
indices, 56 first indices and 28 nodes. These scans bind data to the retained
export; their runtime flags are not arithmetic Lean premises. The Lean shape,
count, injectivity, weight and geometry arguments use symbolic source lemmas.
No Boolean-decode shift or constant query chart was substituted.

The nine newly discharged premises are terminalShape, hfacts, hcode, w26,
geometry, chart, nodes_distinct_added, padding_support_added and
padding_total_added. The padding statements use exactly the target's layout25
expression, for every Ready21 including parse defaults. The prior five are
guard, hpre, weights_total, evaluation_total and walletKeys_added. The latter
uses a product of uniform laws at the stated 190-bit parameter; it is not the
fixture's fixed entropy seed. The always-succeeding allocation callbacks are
the permitted mathematical model; native allocation remains fallible.
HYPOTHESES-STATUS.tsv gives exact theorem references.

The composed fourteen-premise theorem is in lean/SatFourteen.lean, source
{headline['source_revision'][:11]}, exit {headline['exit']}, {headline['wall_seconds']} seconds,
{headline['peak_rss_kib']} KiB peak RSS, swap zero. Its axiom list is exactly
propext, Classical.choice, Quot.sound. The native public-record module has
the same axiom list. The specific-public-input statement uses propext and
Quot.sound. No successful source contains sorryAx.

The full semantic public record is now retained, including source-snapshot
fields omitted by public_bytes. The changed optimized exporter r009 exited
{by['r009']['exit']} in {by['r009']['wall_seconds']} seconds, peak {by['r009']['peak_rss_kib']} KiB, swap zero.
Its semantic-public.json SHA-256 is
{sp['sha256']}.
An independent reserialization matches the retained public input byte for
byte. lean/SatSemanticData.lean, generated only by tools/semantic_bridge.py,
fixes Payment.semanticPublic and Payment.terminal = the code-attached
I3.terminal40 at that public record. It compiled at source
{terminal['source_revision'][:11]}, exit {terminal['exit']}, {terminal['wall_seconds']} seconds,
{terminal['peak_rss_kib']} KiB peak RSS, swap zero. The actual index and transfer-variant
projections compile. r010 checked the new export manifest, exit
{by['r010']['exit']}, {by['r010']['wall_seconds']} seconds. No native proof, suite or unchanged gate
was regenerated. The original proof export r007 is reused by its receipt.
The new export was required by the generator change adding previously absent
semantic public fields. Implementation references remain 3f7ef8d44b9 /
c88da9f6fbd; selected workspace crate bytes remain unchanged.

SatDegreeCore compiles degree_algebraic for arbitrary columns under native
weight and shift contracts, using a proved auxiliary representation of the
model's 56 coefficients. It does not assume a native coefficient-array return
and does not change the native order/first. It still retains PlatformWord64;
its exact all-challenge and all-material applications are unassembled. Its
axiom audit, and the actual terminal's data audit, additionally list
core.num.U16.count_ones and core.num.U16.trailing_zeros. These are opaque
function constants in the selected emission, not silently discharged library
contracts. Neither degree hypothesis is counted as established. The
fourteen-premise headline does not depend on those constants. No new axiom
was authored. The remaining platform/library binding requires an explicit
pure-core or source-backed resolution.

The weighted helper cancellation core from the prior pass remains valid:
weight zero OR equal endpoints is required, since 21 of the 136 exported
tuples differ (withdrawal-only and 20 right-append links). Their zero-weight branch at this transfer/index-zero choice is still part
of the concrete checker obligation. A correctness-proved
checker and exact model-pattern readback remain open. The native proof's
balance flags remain artifact records, not universal arithmetic certificates.
valid and material_cube_added still need actual compiled relation/copy
certificates and all-mask bridges. All-material statements must retain parse
defaults and pole operands. No honest-challenge run was promoted to those
universal statements.

The continuation audit lean/SatContinuationAudit.lean at
{audit['source_revision'][:11]} exited {audit['exit']} in {audit['wall_seconds']} seconds,
{audit['peak_rss_kib']} KiB peak RSS, swap zero. It prints the exact fourteen-premise
statement, concrete terminal, and the axiom lists above. Across the lane there
were {len(lean)} actual Lean invocations, {sum(r['exit']=='0' for r in lean)} successful and
{sum(r['exit']!='0' for r in lean)} unsuccessful. Peak Lean RSS was
{max(int(r['peak_rss_kib']) for r in lean)} KiB; every swap value is zero. Failed residuals and symbolic
replacements are recorded in ATTEMPTS.tsv. The next label is j043, with
{120-len(lean)} compiles remaining. The mandatory 50-compile checkpoint has not been
reached. The native mask proof became fast after a bounded read-set congruence
lemma with explicit function arguments, rather than coefficient reduction;
the successful replacement is permanent in SatMaskCore/SatNativeWeights.

MANIFEST-ADD-SAT-66.tsv contains {len(modules)} new modules in dependency order; every
hash matches a successful compile. The selected source closure has
{len(selected)} modules, missing zero, ambiguous zero. BUILD-RECORD.md records roots,
source commits, exact command templates and the unchanged LEAN_PATH order.
All new sources are under this evidence directory's lean/. Predecessor
objects were used read-only by reference, without copied caches. All runs
used admission and capped scopes, Lean 5G/6G/no swap and Rust 3G/4G/no swap,
with the 62 GiB free-disk guard. No source under crates/ or programs/, selected
source, other worktree, release artifact or wallet key was modified or deleted.
Raw host logs were not committed.

The required generic source checker on the latest unchanged headline-source
commit produced these three summary lines:

```text
{summaries}
```

The generic basename scanner reports four inherited ambiguities:
BinMerkle32Path, BinMerkleNodeCodec, EmptyRoots and Occupancy. The latter two
become reachable through the newly imported degree/terminal chain; no duplicate
source was added. The selected manifest distinguishes the unqualified helper
modules from the R0P-prefixed modules and chooses every actual module exactly
once. The scanner does not model those root/namespace bindings. Its exit is 3,
with MISSING zero; it is not reported as a clean generic closure check. The report commit changes no Lean source after the closure check.
The final changed-module manifest replay remains deferred until the requested
inhabited theorem exists; no unchanged inherited regression ran.

The next concrete step is actual current-format CallInputs21/AttemptData and
I52 instance binding at the now-fixed public record, witness, terminal and
public input. NEXT.md specifies that step and all later independent arithmetic
work. This is a committed context handoff; no mathematical obstruction or
completed satisfier is claimed.

CHAIN: CONTINUE
'''
(E/'SATISFIER-RESULT.md').write_text(text)
print('Report generated:',len(text.splitlines()),'lines;',len(lean),'Lean invocations')
