#!/usr/bin/env python3
"""Refresh the continuation-four record from successful sanitized receipts."""
import csv,hashlib,pathlib,runpy
E=pathlib.Path(__file__).resolve().parents[1]
rows=list(csv.DictReader((E/'LEDGER.tsv').open(),delimiter='\t'))
lean=[r for r in rows if r['run'].startswith('j')]
def current(module):
 p=E/'lean'/(module+'.lean');sha=hashlib.sha256(p.read_bytes()).hexdigest()
 return [r for r in rows if r['target'].endswith('/'+p.name) and r['exit']=='0' and r['source_sha256']==sha][-1]
def rec(r):
 return f"{r['run']}, source {r['source_revision']}, exit {r['exit']}, wall {r['wall_seconds']} seconds, peak {r['peak_rss_kib']} KiB, swap {r['swap']}"
modules=[('SatNativePowers','NativePole.wrap_add_bounded and pattern_power_table'),
 ('SatNativePole','NativePole.pattern_eval, copy_fold_match, native_row44 and native_residual44'),
 ('SatCubeCore','CubeCore.cube_select, exists_nonzero_at_nodes, theta_degree, theta_leading and theta_eval'),
 ('SatTerminalPole','NativePole.native_coefficient44, equality44, terminal44_eval and terminal44_nonzero')]
refs={m:current(m) for m,_ in modules}
p=E/'BUILD-RECORD.md'
s=p.read_text().split('\nContinuation round 4 current headlines')[0]
s+='''
Continuation round 4 current headlines (same single evidence lean root and
EXACT unchanged LEAN_PATH/object order above; paths relative to this evidence
directory):

'''
for m,n in modules:
 r=refs[m]
 s+=f"- lean/{m}.lean: {n}; source commit {r['source_revision']}; receipt {r['run']}; source SHA-256 {r['source_sha256']}.\n"
s+=f'''
The native pattern/fold/residual and generic cube/root/degree lemmas have only
propext, Classical.choice and Quot.sound. The exact terminal theta polynomial
and its conditional nonzero application additionally list only the inherited
core.num.U16.count_ones and core.num.U16.trailing_zeros. No authored axiom or
sorryAx occurs in a successful result. The eighteen-premise headline and its
ten inherited opaque constants are unchanged and were not recompiled.

The exact native active44 remains in the leading coefficient. Its nonzero
law is a premise of terminal44_nonzero, not an instantiated contract. This
conditional theorem is not a false witness for material_cube_added. The
unchanged specific public-input theorem is still Payment.public_input_specific.
No requested hypothesis is newly counted. All {len(lean)} actual compiles are recorded;
{120-len(lean)} remains, next label j122. All 64 modules have matching successful
receipts. No job is pending, and no unchanged replay or runtime suite ran.
'''
p.write_text(s)
# Reuse the existing artifact/hash record, then replace the superseded next-step account.
runpy.run_path(str(E/'tools/report.py'),run_name='__main__')
p=E/'SATISFIER-RESULT.md';s=p.read_text()
s=s.replace('concrete model pole row compiled but no D established',
 'native terminal pole polynomial compiled conditionally on its exact active selector; no D established')
s=s.replace('headline source fefa76b7f5c.',
 f"headline source fefa76b7f5c, native terminal source {refs['SatTerminalPole']['source_revision'][:11]}.")
a=s.index('The next obligation is a focused audit of material_cube_added at a pole.')
b=s.index('The eighteen-premise axiom audit is',a)
progress=f'''The pole audit now reaches the unchanged native terminal. SatNativePowers
compiles a bounded machine-word wrap law using System.Platform.le_numBits,
then the source-attached lambda power-table loop, with no PlatformWord64
premise. Receipt: {rec(refs['SatNativePowers'])}.
SatNativePole reuses the generated descriptor correspondence in a symbolic
fold match. It attaches the actual native polynomial row at lambda zero and
physical row 44 to the same two producer tags 1124073481 and 1124073483,
weights one, and no consumers. For every opening and every helper polynomial,
its cleared residual at chi=1124073481 is exactly 2*chi^2. Receipt:
{rec(refs['SatNativePole'])}.
No native 136-link field fold or 1024-row cube was normalized.

SatCubeCore compiles symbolic Boolean cube selection, a finite-node root
bound, the theta-polynomial degree bound 28, its highest coefficient, and
its evaluation formula. Receipt: {rec(refs['SatCubeCore'])}.
These generic facts and the native row/fold/residual audits contain only
propext, Classical.choice and Quot.sound.

SatTerminalPole binds those facts to Payment.semanticPublic and the exact
Payment.terminal, with no replacement terminal or public record. The
physical point is point44. challenge44 fixes lambda zero, chi=1124073481,
mu zero and zc equal to point44, leaving theta variable. For EVERY claim
array q, terminal44_eval identifies that terminal value with the native
theta polynomial. Its theta^28 coefficient is exactly active44 * (2*chi^2),
where active44 is the native activePrefixPolynomial evaluated at that point.
terminal44_nonzero states that IF active44 is nonzero, some theta among the
29 embedded integers 0 through 28 makes the exact terminal value nonzero.
Receipt: {rec(refs['SatTerminalPole'])}.
The exact terminal audit has the three logical axioms plus the two inherited
opaque functions core.num.U16.count_ones and core.num.U16.trailing_zeros.
The Boolean equality selector and the 29-node injection have only the three
logical axioms. No new axiom or standard-library law was introduced.

This remains conditional progress, NOT a counterexample to material_cube_added.
The next pure obligation is the actual native selector fact active44 != 0
(expected value one with the standard bit laws). The existing
I3.active_eval_bool26 takes both PlatformWord64 and the explicit
StdU16TrailingZerosAdopted16Nov contract. Neither is asserted here. Inspection
of maskSumPolynomial shows that a count_ones correctness law is unnecessary:
either sparse or dense branch has the correct value once the set-bit path
has the correct trailing-zero reads. Those reads still refer to an opaque
library function; an exported expected bit index alone cannot prove them.
The selected source is evidence/node-tag-20261123/union-src/ProverAspis/
FunsExternal.lean, line 119: trailing_zeros is an axiom of function type,
with no value law in its declaration. Its selected source SHA-256 is
d337208c0c342bd852ff368a4bf74e5801be355f8ed9285188041c16728c1b1d.
The new bounded-wrap law removes the corresponding platform obstacle for
small source loops, but does not supply the missing trailing-zero semantics.
This is a recorded proof/trust boundary, not a compiled D classification.

After that fixed-selector fact, the remaining transport must identify the
native equality product with CubeCore.selector and collapse the full cube
at row44. A Material4 with lambda/chi as above, mu zero, eta one and zc at
point44 keeps columnsAt23 fixed while theta varies. Its full all-material
equation must then be attached to the nonzero native terminal, before any
claim that the requested hypothesis is false. Keep public input, witness,
pre, public record and terminal bound to this same payment. valid also
remains open; an honest native proof does not supply its all-coin,
all-issued-challenge statement. NEXT.md gives the exact handoff.

'''
s=s[:a]+progress+s[b:]
s=s.replace('The\nnew helper and concrete model-row audits use only the three logical axioms.',
 'The\nhelper, model/native row and generic cube audits use only the three logical axioms.')
s=s.replace('There are 1 compiles left;', 'There is 1 compile left;')
p.write_text(s)
# Keep the hypothesis count unchanged; only refine the exact next obligation.
p=E/'HYPOTHESES-STATUS.tsv'
s=p.read_text()
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('material_cube_added\t'):
  lines[i]='material_cube_added\topen\tA+C / pole audit\tnative terminal theta polynomial and conditional nonzero application compiled; active44 != 0 (opaque trailing-zero semantics) and full equality-selector/material cube transport remain open; no D'
p.write_text('\n'.join(lines)+'\n')
print('Round-four records refreshed:',len(lean),'actual Lean compiles')
