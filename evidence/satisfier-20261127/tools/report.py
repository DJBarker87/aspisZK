#!/usr/bin/env python3
"""Regenerate the round-two progress record from sanitized receipts and pins."""
import csv,hashlib,json,pathlib
E=pathlib.Path(__file__).resolve().parents[1]
rows=list(csv.DictReader((E/'LEDGER.tsv').open(),delimiter='\t'))
lean=[r for r in rows if r['run'].startswith('j')]
by={r['run']:r for r in rows}
next_label='j'+str(max(int(r['run'][1:]) for r in lean)+1).zfill(3)
status=list(csv.DictReader((E/'HYPOTHESES-STATUS.tsv').open(),delimiter='\t'))
assert sum(r['status']=='discharged' for r in status)==17

def receipt(module):
 p=E/'lean'/(module+'.lean');h=hashlib.sha256(p.read_bytes()).hexdigest()
 return [r for r in lean if r['target'].endswith('/'+module+'.lean') and r['exit']=='0' and r['source_sha256']==h][-1]

def artifact(label,name):
 m=json.loads((E/'cert'/label/'EXPORT.json').read_text())
 return next(r for r in m['files'] if r['file']==name)

head=receipt('SatSeventeen');audit=receipt('SatRoundTwoAudit');deg=receipt('SatPaymentDegree')
checker=receipt('SatTupleChecker');cert=receipt('SatTupleData');tree=receipt('SatTreeData')
pub=artifact('r007','public.bin');cells=artifact('r007','compiled-c1.bin')
proof=artifact('r007','proof.bin');issued=artifact('r007','issued-challenges.bin')
readback=artifact('r019','copy-tuples.json');treepin=artifact('r019','SatTreeData.lean')
staticpin=artifact('r019','public-static.json');grec=receipt('SatNativeRecord')
modules=list(csv.DictReader((E/'MANIFEST-ADD-SAT-66.tsv').open(),delimiter='\t'))
closure=list(csv.DictReader((E/'CLOSURE-SAT-66.tsv').open(),delimiter='\t'))
lines=(E/'CLOSURE-CHECK.txt').read_text().splitlines()
summaries='\n'.join(x for x in lines if x.startswith(('commit ','MISSING ','AMBIGUOUS ')))
assert 'MISSING from the commit: 0' in summaries
text=f'''inhabited theorem compiled no; hypotheses satisfied at the real payment 17 of 20 (A 16 / B 1 / C 0); findings: valid, helper balance and material cube open, no D established; axioms: 3 logical plus 10 inherited library constants; compiles used {len(lean)}/120; tip: this report commit, headline source {head['source_revision'][:11]}.

The requested privacy_one_spend_inhabited remains unfinished. The compiled
PTOP.Satisfier.Payment.real_payment_seventeen states seventeen exact target
hypotheses simultaneously at one fixed native payment call. Its file is
lean/SatSeventeen.lean, source commit {head['source_revision']},
exit {head['exit']}, wall {head['wall_seconds']} seconds, peak {head['peak_rss_kib']} KiB, swap {head['swap']}.
No target hypothesis has a compiled false witness. The implementation security
target remains not established. This is a context handoff, not an inhabited
privacy theorem or a finding that the target is false.

The payment is the current-format deterministic transfer fixture
aspis_prover::r0_fixture::prepare(false), next-pair index zero, from the
specified implementation references 3f7ef8d44b9 / c88da9f6fbd. It is a native
fixture payment, not a network transaction. Payment.public_input_specific in
lean/SatPayment.lean remains the specific-input statement. The input has
{pub['bytes']} bytes, model variant tag 2 (serialized transfer byte 0), SHA-256
{pub['sha256']}.
The 16 by 1024 compiled base-field columns have SHA-256
{cells['sha256']}.
The retained {proof['bytes']}-byte native proof has SHA-256
{proof['sha256']}.
Its {issued['bytes']}-byte issued-operand export has SHA-256
{issued['sha256']}.
Neither the native proof nor an unchanged runtime suite was regenerated.

Native.g source SHA-256 is {grec['source_sha256']}; its exported static
record SHA-256 is {staticpin['sha256']}.
The actual public record Native.g, full semantic public record, terminal,
compiled Payment.pre, physical row chart, native shifts, selected-mask weights,
issued operands and queries remain fixed. The earlier fourteen exact premises
are reused. SatCall adds the literal I52 binding at paymentLayout, this pre,
index zero, privateTransfer and the code-attached terminal. It installs the
selected emitted early-mask, early-trace, guard3, trace-coverage and guard4
computations on their actual public operands. It retains native weight
materialization in guard4. AttemptData.witness carries the column-major compiled
trace bytes; encoderC123 ignores that opaque byte argument and is fixed on the
actual pre. The store/history start empty and entropy availability is true.
withCoins50 replaces the complete coins for each of the eight possible
attempts. The separate wallet law remains the product of uniform coordinates
at parameter 190; it is not a claim about the fixture's fixed seed. The permitted
always-succeeding allocation callbacks remain a model choice distinct from
fallible native allocation. No root, terminal, query point or shift was replaced
with a dummy value.

The two newly discharged degree premises are universal. SatPaymentDegree at
{deg['source_revision']}, exit {deg['exit']}, wall {deg['wall_seconds']}
seconds, peak {deg['peak_rss_kib']} KiB, swap {deg['swap']}, supplies degree for every
PC50 and issued challenge, and material_degree for every Material4 and prefix,
including parse defaults. The latter is first established at an arbitrary
ArithmeticColumns23 value before inserting material columns. The new source
chain proves each source-terminal line has degree at most 27 and aggregates
those polynomials over the Boolean suffix cube symbolically. It uses arbitrary
model coefficients represented by an auxiliary array. It requires neither a
native coefficient-return contract nor PlatformWord64, and never enumerates
coin choices or issued field challenges.

The degree work exposed expensive kernel conversion when coordinate indices
were spelled differently. Keeping the identical symbolic Fin projection in the
degree polynomial and proving selector_list_coordinates_at before substitution
made the final generic line theorem compile in 4.40 seconds. Before that,
several attempts reached Lean's fixed memory threshold or a whnf limit. Each
residual, isolated core and replacement is in ATTEMPTS.tsv. No unchanged failed
job was retried at a larger cap. SatDegreeCore's older conditional theorem is
retained as prior evidence; the exact applications use the platform-free chain.

The tuple checker and its native candidate certificate now compile. The checker
correctness theorem is in lean/SatTupleChecker.lean, source
{checker['source_revision']}; the 136-link certificate is in lean/SatTupleData.lean,
source {cert['source_revision']}, exit {cert['exit']}, wall {cert['wall_seconds']} seconds,
peak {cert['peak_rss_kib']} KiB, swap {cert['swap']}. There are 115 active links with
equal sixteen-limb tuples and 21 inactive links whose tuples differ. The
checker is composed through named eight-link blocks. It transports tuple
equality through arbitrary compression at every challenge. The generalized
Copy.separate_fold and weighted_total_zero retain zero weights and pole
operands symbolically. These are not yet the model's actual helper balance.
The missing piece is the checked pattern/column readback and its helperR join.
No C hypothesis is counted merely because an artifact was accepted by Rust.

The changed optimized exporter supplies native merged-column reads for all
4352 tuple limbs, and quotient witnesses for each cell-plus-offset reduction:
4324 quotient-zero and 28 quotient-one limbs. Its runtime assertions tie every
native bank/row read to the merged witness cells, but those assertions are not
Lean premises. The latest copy-tuples.json SHA-256 is
{readback['sha256']}.
A balanced 1024-row witness representation is retained in lean/SatTreeData.lean,
SHA-256 {treepin['sha256']}, compiled at {tree['source_revision']}, exit
{tree['exit']}, wall {tree['wall_seconds']} seconds, peak {tree['peak_rss_kib']} KiB,
swap {tree['swap']}. Its generator records the same compiled-c1.bin hash above.
SatRowTreeCore proves the two lookup steps; a cell read follows ten branches.
This is prepared data for a bounded readback checker. It has not silently
replaced Payment.pre in the seventeen-premise theorem. A future representation
change must keep the real export binding and discharge every premise together.

The source-only Rust generator changed three times for tuple certificates,
merged reads/quotients and balanced tree data. Each change ran its optimized
manifest preflight, then one narrow export and a check of the new manifest.
The latest export/check receipts are r019/r020. r018 and Lean label j075
referenced undeployed archives and invoked no compiler; both are recorded as
launcher-only failures. Both launchers now reject an absent source archive.
The prior j006 also invoked no Lean. The compile count is actual ledger rows,
not the highest run label.

The seventeen-premise axiom audit is exactly propext, Classical.choice,
Quot.sound, plus these inherited opaque library constants:
alloc.collections.TryReserveError; alloc.vec.Vec.dedup;
alloc.vec.Vec.reserve; alloc.vec.Vec.try_reserve_exact;
core.num.U16.count_ones; core.num.U16.trailing_zeros;
core.num.U32.reverse_bits; core.slice.Slice.sort_unstable;
core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual;
core.option.Option.Insts.CoreOpsTry_traitTry.branch.
They are visible through the emitted terminal/guards, not new authored axioms
or discharged standard-library contracts. The exact material degree needs only
the three logical axioms and the two emitted U16 constants. The tuple checker,
certificate and row-lookup lemmas use propext and Quot.sound; generic Boolean
aggregation additionally uses Classical.choice. No successful theorem audit
contains sorryAx or a failed declaration's own name. The standalone audit is
lean/SatRoundTwoAudit.lean at {audit['source_revision']}, exit {audit['exit']},
wall {audit['wall_seconds']} seconds, peak {audit['peak_rss_kib']} KiB, swap {audit['swap']}.

Across the lane, {len(lean)} Lean invocations completed: {sum(r['exit']=='0' for r in lean)}
successful and {sum(r['exit']!='0' for r in lean)} unsuccessful. Peak recorded Lean RSS is
{max(int(r['peak_rss_kib']) for r in lean)} KiB; swap is always zero. The mandatory
50-compile checkpoint is CHECKPOINT-050.md. There are {120-len(lean)} compiles left;
the next label is {next_label}.
All host jobs used turn.sh, Lean 5G/6G/no swap or Rust 3G/4G/no swap, the fixed
read-only predecessor object order, and the 62 GiB free-disk guard. No selected
source, crates/ or programs/ file, other worktree, release artifact or key was
modified or deleted. Raw host logs remain on the host.

MANIFEST-ADD-SAT-66.tsv contains {len(modules)} new modules; every current source
hash matches a successful compile. The selected source closure has {len(closure)}
modules, missing zero and ambiguous zero. BUILD-RECORD.md records each headline,
source commit, the single evidence lean root and the unchanged LEAN_PATH order.
The generic source checker produced these three summary lines:

```text
{summaries}
```

Its four inherited basename ambiguities are BinMerkle32Path, BinMerkleNodeCodec,
EmptyRoots and Occupancy. The selected namespace/root manifest resolves these
actual bindings exactly once; no duplicate module was added. Generic checker
exit 3 is not reported as a clean ambiguity result. This report commit changes
no Lean source after that source check. The one final changed-module manifest
replay remains deferred until privacy_one_spend_inhabited exists. No unchanged
inherited regression ran.

The first unfinished step is the helper certificate's model-pattern readback
and helperR cancellation, using the retained limbs, merged reads and quotient
witnesses. Next come the actual relation certificates and all-mask transports
for material_cube_added and valid. NEXT.md describes the concrete bindings.
Then assemble privacy_one_spend_inhabited, audit it and run the one final
changed-module replay. No mathematical obstruction or lead ruling is claimed.

CHAIN: CONTINUE
'''
(E/'SATISFIER-RESULT.md').write_text(text)
print('Report generated:',len(lean),'actual Lean invocations;',len(modules),'compiled modules; 17/20 hypotheses')
