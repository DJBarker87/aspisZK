#!/usr/bin/env python3
"""Regenerate the round-three record solely from sanitized receipts and pins."""
import csv,hashlib,json,pathlib
E=pathlib.Path(__file__).resolve().parents[1]
rows=list(csv.DictReader((E/'LEDGER.tsv').open(),delimiter='\t'))
lean=[r for r in rows if r['run'].startswith('j')]
status=list(csv.DictReader((E/'HYPOTHESES-STATUS.tsv').open(),delimiter='\t'))
assert sum(r['status']=='discharged' for r in status)==18

def receipt(module):
 p=E/'lean'/(module+'.lean');h=hashlib.sha256(p.read_bytes()).hexdigest()
 return [r for r in lean if r['target'].endswith('/'+module+'.lean') and r['exit']=='0' and r['source_sha256']==h][-1]
def artifact(label,name):
 m=json.loads((E/'cert'/label/'EXPORT.json').read_text())
 return next(r for r in m['files'] if r['file']==name)
def rec(r):
 return f"{r['run']}, source {r['source_revision']}, exit {r['exit']}, wall {r['wall_seconds']} seconds, peak {r['peak_rss_kib']} KiB, swap {r['swap']}"
head=receipt('SatEighteen');helper=receipt('SatPaymentHelper');pole=receipt('SatPaymentPole')
core=receipt('SatReadbackCore');offset=receipt('SatOffsetData');nat=receipt('SatPaymentData')
modules=list(csv.DictReader((E/'MANIFEST-ADD-SAT-66.tsv').open(),delimiter='\t'))
closure=list(csv.DictReader((E/'CLOSURE-SAT-66.tsv').open(),delimiter='\t'))
summaries='\n'.join(s for s in (E/'CLOSURE-CHECK.txt').read_text().splitlines() if s.startswith(('commit ','MISSING ','AMBIGUOUS ')))
assert 'MISSING from the commit: 0' in summaries
pub=artifact('r007','public.bin');cells=artifact('r026','compiled-c1.bin');proof=artifact('r007','proof.bin');issued=artifact('r007','issued-challenges.bin')
links=json.loads((E/'cert/r026/copy-tuples.json').read_text())
reads=[r for l in links for side in ('producer_reads','consumer_reads') for r in l[side]]
unique={(r['column'],r['row']) for r in reads if r['kind']==1}
additions={(r['cell'],r['offset'],r['value'],r['quotient']) for r in reads if r['kind']==1 and r['offset']}
endcount=json.loads((E/'cert/COPY-READ-BINDING.json').read_text())['endpoint_count']
next_label='j'+str(max(int(r['run'][1:]) for r in lean)+1).zfill(3)
text=f'''inhabited theorem compiled no; hypotheses satisfied at the real payment 18 of 20 (A 16 / B 1 / C 1); findings: valid and material_cube open, concrete model pole row compiled but no D established; axioms: 3 logical plus 10 inherited library constants; compiles used {len(lean)}/120; tip: this report commit, headline source {head['source_revision'][:11]}.

The requested privacy_one_spend_inhabited remains unfinished. The compiled
PTOP.Satisfier.Payment.real_payment_eighteen in lean/SatEighteen.lean states
eighteen exact target hypotheses simultaneously at the unchanged native
payment call. Its receipt is {rec(head)}.
No requested hypothesis has a compiled false witness. The implementation
security target remains not established. This is a context handoff with two
exact premises still open, not an inhabited privacy theorem or a completed
finding that the target is false.

The payment remains the current-format deterministic transfer fixture
aspis_prover::r0_fixture::prepare(false), next-pair index zero, at the specified
implementation references 3f7ef8d44b9 / c88da9f6fbd. It is a native fixture,
not a network transaction. The already compiled specific-input statement is
Payment.public_input_specific in lean/SatPayment.lean. Public input: {pub['bytes']}
bytes, model tag 2 (serialized transfer byte 0), SHA-256 {pub['sha256']}.
The unchanged 16 by 1024 compiled base-field columns have SHA-256
{cells['sha256']}. The retained {proof['bytes']}-byte native proof has SHA-256
{proof['sha256']}; its {issued['bytes']}-byte issued-operand export has SHA-256
{issued['sha256']}.
The proof and unchanged runtime suites were not regenerated.

The public record Native.g, full semantic public record, terminal, actual
Payment.pre, physical row chart, native shifts, selected-mask weights, issued
operands, query points and Payment.call stay fixed. Every new read theorem is
about the original column-major list definition of Payment.pre. The balanced
TreePayment data remains an unused auxiliary representation. No hash match is
substituted for a Lean witness equality. The seventeen earlier applications,
including universal degree and material degree, are reused. The product wallet
law is still the permitted product of uniform coordinates at parameter 190;
it is not the fixture seed's law. The always-succeeding allocation callbacks
remain a model choice distinct from fallible native allocation.

Helper balance is now discharged at this exact payment for every lambda and
chi, including poles. The helperClear23 antecedent is unnecessary for the
algebraic cancellation. CopyReadback.helper_balance in lean/SatPaymentHelper.lean
has receipt {rec(helper)}. Its audit has only propext, Classical.choice and
Quot.sound. The eighteen-premise theorem directly pairs this exact application
with real_payment_seventeen; it does not mix hypotheses about different traces.

The certificate chain checks {len(unique)} distinct source-cell reads, all {endcount}
distinct model pattern endpoints, and all {len(links)} selected registry links.
There are {sum(l['active'] for l in links)} active equal-tuple links and
{sum(not l['active'] for l in links)} inactive differing-tuple links.
Nat readback uses named 32-cell source decompositions, a symbolic skip theorem,
and bounded block reads. Stored 31-bit values remain uninterpreted atoms until
the field-injection bridge. Only the 32 new list constructors are reduced at a
source decomposition; no field operation or full witness recurrence is reduced.
The selected endpoint rows, slots, patterns, tags, weight kinds and weight
levels are bound to the actual R0P constants, in their actual append order.

The optimized Rust generator emits the {len(additions)} distinct nonzero-offset
addition certificates. Each is a 32-step binary high-prefix balance with small
signed carries; only bits and those small carries use decide. The generic
checker correctness theorem compiles in SatReadbackCore. Its current receipt is
{rec(core)}. SatOffsetData has receipt {rec(offset)}.
The field bridge uses the exact prime embedding and the explicit quotient,
without concrete finite-field evaluation. Selected source-pattern readback then
transports the checked limbs through compression at every lambda. The named
weighted registry fold transports endpoint agreement to the real helperR sum
without normalizing a 136-link field fold or 1024-row field sum.

The first read-chunk attempt j086 reached Lean's fixed interpreter memory
threshold at 5127492 KiB after 72.84 seconds. No cap was raised. The permanent
replacement separates the pure exported Nat data from an unnecessary field
import and keeps the long suffix out of each bounded leaf proof. The changed
Nat module has receipt {rec(nat)}. The four replacement read chunks j091 and
j094 through j096 all compile, with peaks at or below 3082528 KiB. The first
full endpoint chunk needed explicit congrArg transport for a Fin projection;
its replacement j099 compiled at 5106804 KiB. The other three endpoint chunks
j102 through j104 are green. All residuals and source replacements are retained
in ATTEMPTS.tsv. No unchanged failed job was retried at a larger cap.

The next obligation is a focused audit of material_cube_added at a pole.
It quantifies over every Material4, without helper clearance. A concrete
model-row fact now compiles: Pole.payment_row_pole in lean/SatPaymentPole.lean,
receipt {rec(pole)}. At lambda zero, row 44 has two producer tags 1124073481
and 1124073483 with weights one, and no consumer endpoints. At chi equal to the
first tag, its cleared copy residual is twice chi squared, independently of
the helper value, and is nonzero in the exact field. The prime-limb injection
uses bounds and the existing field embedding, without evaluating that square.
The sparse registry inventory and lambda-zero fold are also compiled.

This is NOT yet a counterexample to material_cube_added. The unresolved join
is from this model row to the native I3 terminal, its equality selector, and
the all-material cube equation. A candidate material fixes lambda zero, this
chi, mu zero, eta one, and zc at physical row 44, while varying theta. The
native composition supplies its theta^28 coefficient from Copy.
That route must be attached and compiled before any D classification or
false-hypothesis claim. NEXT.md records the exact remaining transports and
the platform-free small-index route to inspect. valid also remains open;
a native honest proof is not an all-coin, all-challenge validity certificate.

The eighteen-premise axiom audit is propext, Classical.choice, Quot.sound,
plus these ten inherited opaque library constants: alloc.collections.TryReserveError;
alloc.vec.Vec.dedup; alloc.vec.Vec.reserve; alloc.vec.Vec.try_reserve_exact;
core.num.U16.count_ones; core.num.U16.trailing_zeros; core.num.U32.reverse_bits;
core.slice.Slice.sort_unstable;
core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual;
core.option.Option.Insts.CoreOpsTry_traitTry.branch.
They enter through the already selected emitted terminal and guards. They are
not authored axioms or silently discharged standard-library contracts. The
new helper and concrete model-row audits use only the three logical axioms.
No successful audit contains sorryAx or a failed declaration's own name.
The #print axioms in the compiled headline is the current eighteen-premise
audit; no unchanged standalone audit was rerun.

There have been {len(lean)} actual Lean invocations: {sum(r['exit']=='0' for r in lean)} successful and
{sum(r['exit']!='0' for r in lean)} unsuccessful. The maximum recorded peak is
{max(int(r['peak_rss_kib']) for r in lean)} KiB; swap is always zero. The 50-compile checkpoint is
retained. There are {120-len(lean)} compiles left; the next label is {next_label}.
Every host invocation used turn.sh, Lean 5G/6G/no swap or optimized Rust
3G/4G/no swap, the existing read-only object order, and the 62 GiB disk guard.
Latest generator export/check receipts are r026/r027. All authored Lean and
tool sources are committed. Raw host output remains on the host. No selected
source, crates/, programs/, other worktree, release artifact, or key changed.

MANIFEST-ADD-SAT-66.tsv lists {len(modules)} modules, all at byte-matching successful
receipts. The selected source closure has {len(closure)} modules, missing zero and
ambiguous zero. BUILD-RECORD.md gives every headline source commit, the single
evidence lean root and the unchanged LEAN_PATH order. The supplied generic
checker on the final headline-source state produced:

```text
{summaries}
```

The four inherited basename ambiguities are BinMerkle32Path, BinMerkleNodeCodec,
EmptyRoots and Occupancy. The selected root/namespace manifest resolves those
bindings exactly once; no duplicate module was added. Generic checker exit 3
is not described as a clean ambiguity result. No Lean source changes after
that source check. The final changed-module manifest replay is still deferred
until an inhabited theorem or a compiled false-hypothesis witness exists.
No unchanged inherited replay or runtime suite ran. The report is mirrored
to the requested infra result file.

CHAIN: CONTINUE
'''
(E/'SATISFIER-RESULT.md').write_text(text)
print('Report generated:',len(lean),'Lean invocations;',len(modules),'compiled modules; 18/20 hypotheses')
