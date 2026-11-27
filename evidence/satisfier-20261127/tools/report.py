#!/usr/bin/env python3
"""Generate the concise progress report from retained receipts and hashes."""
import csv,json,pathlib,subprocess
E=pathlib.Path(__file__).resolve().parents[1]
rows=list(csv.DictReader((E/'LEDGER.tsv').open(),delimiter='\t'))
by={r['run']:r for r in rows};lean=[r for r in rows if r['run'].startswith('j')]
m=json.loads((E/'cert/r007/EXPORT.json').read_text());files={r['file']:r for r in m['files']}
closure=(E/'CLOSURE-CHECK.txt').read_text().splitlines()
summaries='\n'.join(line for line in closure if line.startswith(('commit ','MISSING ','AMBIGUOUS ')))
text=f'''inhabited theorem compiled no; hypotheses satisfied at the real payment 5 of 20 (A 4 / B 1 / C 0); findings: unweighted tuple equality is too strong, no D established; axioms: propext, Classical.choice, Quot.sound; compiles used {len(lean)}/120; tip: this report commit, headline source {by['j016']['source_revision'][:11]}.

The requested privacy_one_spend_inhabited has not been constructed. This is
a committed context handoff with a concrete next step, not a mathematical
obstruction or a completed satisfier. The remaining work is the actual public
record and instance binding, then correctness-checked certificates and the
universal degree/validity and material arithmetic bridges. HYPOTHESES-STATUS.tsv
counts exact real-payment applications; generic conditional cores are not
included in the five. No requested hypothesis has a compiled false witness.
No lead ruling is needed for the next step.

The payment is the native deterministic transfer fixture
aspis_prover::r0_fixture::prepare(false), with next-pair index zero. Its actual
compiled 16 by 1024 base-field cells are lifted into Payment.pre; the other
model lanes start at zero. The full retained public input is {m['public_bytes']} bytes,
not the provisional 1516-byte hand count. Its unique identifier is SHA-256
{files['public.bin']['sha256']}.
The compiled-column byte array has SHA-256
{files['compiled-c1.bin']['sha256']}.
Both byte arrays and the explicit Lean natural lists are committed. This is
a fixture payment produced by the selected compiler, not a network transaction.

PTOP.Satisfier.Payment.public_input_specific, in lean/SatPayment.lean at
{by['j015']['source_revision'][:11]}, states the displayed public bytes, tag 2 and length.
PTOP.Satisfier.real_payment_five, in lean/SatPartial.lean at
{by['j016']['source_revision'][:11]}, simultaneously supplies guard, hpre, weights_total,
evaluation_total and walletKeys_added for this payment's input/witness and the
displayed callbacks/law. The wallet witness is a product of uniform laws on
all key/coin coordinates, with the stated 190-bit parameter; it is not the
fixture's fixed entropy seed. Successful allocation is the permitted constant
true callback model. The code itself retains fallible allocation, so callback
totality is not asserted about native memory allocation.

The same source has compiled field, canonical-word, tower-basis and extension
equivalence constructions. The native 28-node injectivity core and both padding
cores compile, but their applications to the actual g and layout are still
open. Symbolic matched-copy and zero-weight-aware cancellation cores compile
without reducing a concrete registry fold or field sum. Of the 136 exported
copy tuple pairs, 115 agree as unweighted arrays. The 21 differences are the
withdrawal-only link and right-append links at levels 0 through 19. The actual
transfer/index-zero weights should make these links zero-weight; the required
certificate condition is weight zero OR endpoint equality. The model-pattern
readback and correctness-checked tuple certificate are still outstanding.
This observation does not refute helper_balance_added.

The optimized native proof export r007 exited {by['r007']['exit']} in
{by['r007']['wall_seconds']} seconds, at {by['r007']['peak_rss_kib']} KiB peak RSS and zero swap.
It retained the current-format {files['proof.bin']['bytes']}-byte proof, whose SHA-256 is
{files['proof.bin']['sha256']}.
The {files['issued-challenges.bin']['bytes']}-byte issued-challenge export has SHA-256
{files['issued-challenges.bin']['sha256']}.
The native audit reports 16 balanced C1 columns, 10 balanced mask-only columns,
and all displayed d/g/padding/helper balance flags true. These runtime facts
are artifact records, not Lean arithmetic certificates. EXPORT.json records
all artifact hashes and source revision {m['source_revision'][:11]}, with implementation
references 3f7ef8d44b9 / c88da9f6fbd. Selected workspace crate bytes were not
changed. Missing pinned Rust dependency/include sources are retained byte for
byte under gen/vendor with hashes and original build paths. The new standalone
crate's Cargo.lock is retained. r008 validated the complete proof-export
manifest, exit {by['r008']['exit']}; no native proof or unchanged suite was rerun.

Degree and valid remain universal over every coin choice and issued challenge.
The code-attached I3 suppliers still require their public-record, compilation
and library contracts; they have not been instantiated here. The all-material
degree and cube conditions are stronger still, including parse defaults and
pole operands. No honest-challenge measurement or successful fixture proof
has been promoted to any of those universal facts. No C hypothesis is counted
as discharged until its checker correctness and concrete application compile.

There were {len(lean)} actual Lean invocations, {sum(r['exit']=='0' for r in lean)} successful and
{sum(r['exit']!='0' for r in lean)} unsuccessful. The largest Lean peak was
{max(int(r['peak_rss_kib']) for r in lean)} KiB; all swaps were zero. The standalone audit
lean/SatAudit.lean at {by['j017']['source_revision'][:11]} exited {by['j017']['exit']} in
{by['j017']['wall_seconds']} seconds, {by['j017']['peak_rss_kib']} KiB peak RSS. Its axiom
lists for the original conditional target, specific input, five-premise
statement and new cores contain only propext, Classical.choice and Quot.sound;
no sorryAx or project-specific axiom occurs in a successful headline.
Failed residuals and replacements are in ATTEMPTS.tsv. j006 was a failed
launcher and invoked no Lean. The next label is j018, with {120-len(lean)} compiles remaining.
The mandatory 50-compile checkpoint has not been reached.

MANIFEST-ADD-SAT-66.tsv lists 11 new modules in dependency order, with every
source hash matched to a successful compile. The selected source closure is
3065 modules, missing 0 and ambiguous 0. BUILD-RECORD.md records root files,
source commits, exact command templates and LEAN_PATH order. Objects were
used read-only by reference in the clean lane's specified order after this
lane's new objects. Every Lean source is committed under lean/ in this
evidence directory. No selected source, crate source, program source, other
worktree or release artifact was modified. No key was deleted. All host jobs
used admission and capped scopes; Lean was 5G/6G/zero swap, Rust 3G/4G/zero swap,
with the 62 GiB free-disk guard. Raw host logs are not committed.

The required generic source checker, on the unchanged headline-source commit,
exited 3 with these three summary lines:

```text
{summaries}
```

Its two inherited ambiguities are BinMerkle32Path and BinMerkleNodeCodec,
already identified by the clean job. The selected-binding closure follows the
existing manifests and chooses exactly one source for each module. No missing
source or new binding ambiguity was introduced. The report commit changes no
Lean source after this check. The final inhabited-theorem manifest replay is
deferred until that theorem exists; no unchanged inherited regression ran.
NEXT.md gives the exact remaining obligations and continuation procedure.
The implementation security target is not established by this partial record.

CHAIN: CONTINUE
'''
(E/'SATISFIER-RESULT.md').write_text(text)
print('Report generated:',len(text.splitlines()),'lines')
