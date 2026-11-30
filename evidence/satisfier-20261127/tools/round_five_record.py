#!/usr/bin/env python3
"""Record the new 80-compile allocation without promoting a conditional conflict."""
import csv, hashlib, pathlib
E=pathlib.Path(__file__).resolve().parents[1]
rows=list(csv.DictReader((E/'LEDGER.tsv').open(),delimiter='\t'))
lean=[r for r in rows if r['run'].startswith('j')]
new=[r for r in lean if int(r['run'][1:])>=122]
assert len(lean)==119+len(new)
assert all(r['swap']=='0' for r in new)
modules=[('SatTerminalCube','NativePole.terminal_cube'),
 ('SatCubeEquation','CubeEquation.oracle_cube and row14_iff'),
 ('SatSelectorBounded','NativePole.active44_from_trailing'),
 ('SatPoleMaterial','NativePole.material_cube_false_if_active'),
 ('SatMaterialDecision','NativePole.material_cube_incompatible_with_trailing'),
 ('SatMaterialClear','NativePole.pole_material_not_clear')]
def receipt(module):
 sha=hashlib.sha256((E/'lean'/(module+'.lean')).read_bytes()).hexdigest()
 return [r for r in lean if r['target'].endswith('/'+module+'.lean') and r['exit']=='0' and r['source_sha256']==sha][-1]
def short(r):
 return f"{r['run']}; source {r['source_revision']}; exit {r['exit']}; wall {r['wall_seconds']} s; peak RSS {r['peak_rss_kib']} KiB; swap {r['swap']}; SHA-256 {r['source_sha256']}"
refs={m:receipt(m) for m,_ in modules}
summaries='\n'.join(s for s in (E/'CLOSURE-CHECK.txt').read_text().splitlines() if s.startswith(('commit ','MISSING ','AMBIGUOUS ')))
assert 'MISSING from the commit: 0' in summaries
closure=list(csv.DictReader((E/'CLOSURE-SAT-66.tsv').open(),delimiter='\t'))
manifest=list(csv.DictReader((E/'MANIFEST-ADD-SAT-66.tsv').open(),delimiter='\t'))
head=receipt('SatEighteen')
report=f'''material_cube decided open; valid reduced to the join (statement given; six supplier contracts retained); hypotheses at the real payment 18 of 20; inhabited theorem compiled no.

Methods remain A 16 / B 1 / C 1. No unconditional false hypothesis or D is
counted. This pass uses {len(new)} of the NEW 80 Lean compiles, with
{sum(r['exit']=='0' for r in new)} successful and {sum(r['exit']!='0' for r in new)} unsuccessful;
{80-len(new)} remain. Historical usage was 119; cumulative actual usage is
{len(lean)}. The next label is j135. No job is pending. Tip is this report
commit; the conditional material conflict's source is
{refs['SatMaterialDecision']['source_revision']}.

The full native terminal and all-material cube join now compile. At the
same Payment.pre, public input, semantic public record, terminal and call,
NativePole.material_cube_incompatible_with_trailing states exactly
¬ (MaterialCube ∧ I3.StdU16TrailingZerosAdopted16Nov). This is an
unconditional theorem of incompatibility, not an unconditional proof of
¬ MaterialCube. No new axiom, standard-library law, sorry, alternate terminal
or alternate witness was introduced.

The exact remaining sufficient goal is
⊢ I3.StdU16TrailingZerosAdopted16Nov; the weaker native-selector goal is
⊢ PTOP.Satisfier.NativePole.active44 ≠ 0.
The selected declaration of core.num.U16.trailing_zeros in
 evidence/node-tag-20261123/union-src/ProverAspis/FunsExternal.lean:119
has only function type U16 → Result U32, without a value law. Its source
SHA-256 is d337208c0c342bd852ff368a4bf74e5801be355f8ed9285188041c16728c1b1d.
The contract named ADOPTED is a proposition definition, not a proof.
A source-backed standard-library semantics attachment or a genuine lead
ruling is required here. It was requested during the pass and has not been
supplied. Permission to retain a law as a parameter would still leave the
unconditional decision open; it would not manufacture a proof of that law.
No speculative unchanged retry or cap increase can resolve this boundary.

The explicit poleMaterial family keeps Payment.publicInput and witnessBytes,
uses the permitted empty mask/d-word parse default, lambda zero,
chi=1124073481, zc=[0,0,0,0,1,0,1,1,0,0], mu zero and eta one.
Under the explicit native trailing-zero law, some theta among the integers
0 through 28 makes the COMPLETE row14=cube equation false. The proof uses
the nonzero native theta^28 coefficient, degree 28, and a symbolic Boolean
selector sum. It does not reduce a 1024-leaf cube or a concrete field fold.
The arithmetic columns and hence the claims do not vary with theta.
This remains a bounded existential family, not an unconditionally checked
particular numeric theta. FINDINGS.md records the exact scope.

ClearMaterialCube, in SatMaterialDecision.lean, states the proposed corrected
hypothesis restricted by helperClear23 at each material's lambda/chi. It is
not proved. SatMaterialClear proves that every member of the pole family
fails that clearance condition, using only the three logical axioms.
The corrected universal proposition has not yet been established at this
payment. The target theorem and selected sources were not changed.

VALID-JOIN.md gives ONE exact Lean statement for the missing successful
native compilation binding to the retained pre, index, variant and semantic
public record. It also lists the supplier's six retained contracts:
StdRangeInclusiveContains, StdVecReserveContents, StdArrayMapIdentityM31,
StdOptionEqU32, StdU16TrailingZerosAdopted16Nov and PlatformWord64.
They are not discharged. The public shape is Native.terminal_shape and the
length-ten shift follows by restricting Native.shift_coordinates. The
supplier retains coverage, clearance and specPassT in its conclusion.
The exact application to every coin-replaced call was inspected, not compiled.
No validity compile was spent while the material decision remained open.
The wording 'reduced to the join' in the first line includes these listed
supplier contracts and is not a claim that the compilation join alone
would close valid.

The accepted eighteen-premise theorem is unchanged at receipt
{head['run']}, source {head['source_revision']}. Its audit remains the three
logical axioms plus the ten inherited library constants enumerated in the
preceding report commit 096477eb521. The new full material-conflict audit is
[propext, Classical.choice, Quot.sound, core.num.U16.count_ones,
core.num.U16.trailing_zeros]; the bit-count and trailing-zero constants
enter through the original terminal definition. The trailing-zero LAW is
an explicit antecedent, not an axiom. CubeEquation and the clearance
exclusion audit use only the three logical axioms. All successful audits
exclude sorryAx. LEDGER.tsv records every exact target, exit, wall time,
peak RSS, swap, source revision and hash; ATTEMPTS.tsv records failed goals
and their replacements.

All Lean jobs used turn.sh, MemoryHigh=5G, MemoryMax=6G, MemorySwapMax=0,
the unchanged read-only predecessor object order and the 62 GiB free-disk
guard. j128 reached the 600000-heartbeat conversion limit at 84.98 s,
not a memory cap. The replacement first proved generic cube cancellation
in SatCubeEquation, then specialized it; j132 took 14.54 s without increasing
the cap or heartbeat limit. No Rust gate, proof export, runtime suite,
Aeneas replay, inherited regression or unchanged standalone audit was rerun.
The original fixture and its artifact hashes remain in the earlier reports
and retained certificate manifests; no payment data changed.

MANIFEST-ADD-SAT-66.tsv now lists {len(manifest)} modules, all with successful
byte-matching receipts. The selected source closure contains {len(closure)}
modules, missing 0, ambiguous 0. BUILD-RECORD.md retains the exact root and
LEAN_PATH order, and records the six new headline files and receipts.
The supplied generic source checker produced:

```text
{summaries}
```

Its four inherited basename ambiguities are BinMerkle32Path, BinMerkleNodeCodec,
EmptyRoots and Occupancy; the selected manifest resolves each to one source.
Generic checker exit 3 is retained honestly. The report commit does not
change any Lean source after this source check. No final manifest replay
was launched because neither an inhabitant nor an unconditional explicit
false-material witness is complete. The required 30-new-compile checkpoint
was not reached; CHECKPOINT-NEW-013.md records the earlier semantic boundary.
The report is mirrored to the requested infra result file.

CHAIN: BLOCKED
'''
(E/'SATISFIER-RESULT.md').write_text(report)
p=E/'BUILD-RECORD.md'
s=p.read_text().split('\nContinuation round 5 current headlines')[0]
s+='''
Continuation round 5 current headlines (NEW allocation 80, after the accepted
119-compilation state). Every file below uses the SAME single evidence lean
root and EXACT LEAN_PATH/object order recorded above. These are focused
compiles, not a complete release replay. No selected source was changed.

'''
for m,n in modules:
 s+=f"- lean/{m}.lean: {n}; {short(refs[m])}.\n"
s+='''
SatSelectorBounded strengthens the symbolic mask and active-selector lemmas
from CompilerRowInactive26b/c by replacing their pointer-width premise with
the core lower bound. It retains the exact native trailing-zero contract.
This adds no second module binding or copy of an existing selected module.
SatMaterialDecision's conclusion is incompatibility of the all-material
condition with that explicit contract. It is not an unconditional false
witness. The proposed clearance correction is stated only.

All successful new-source hashes match the manifest. The headline audits
are in their compiled source modules. Generic cube cancellation and pole
clearance use only logical axioms. The native conflict additionally retains
the original count_ones and trailing_zeros function constants. No new axiom
or sorry is accepted. No unchanged inherited replay was repeated.
'''
p.write_text(s)
(E/'CHECKPOINT-NEW-013.md').write_text(f'''still open: ⊢ I3.StdU16TrailingZerosAdopted16Nov (sufficient), or the weaker exact goal ⊢ PTOP.Satisfier.NativePole.active44 ≠ 0.

Early semantic-boundary checkpoint, {len(new)}/80 new compiles, {len(lean)} cumulative.
The full native terminal/cube/Material4 join is compiled. The exact statement
¬ (MaterialCube ∧ StdU16TrailingZerosAdopted16Nov) is compiled. The proposed
clear restriction excludes this entire pole family. No unconditional false
material, inhabited theorem or additional target hypothesis is counted.
The six native supplier contracts and exact compilation join are listed in
VALID-JOIN.md without spending a validity compile. A source-backed law or
lead ruling is needed; the 30-new-compile checkpoint has not been reached.
''')
(E/'NEXT.md').write_text(f'''Read SATISFIER-RESULT.md and FINDINGS.md first. This pass has a real semantic
attachment question pending for the lead, not a six-attempt proof exhaustion.
No job is pending. NEW budget used {len(new)}/80; {80-len(new)} remain. Historical
usage 119, cumulative actual usage {len(lean)}. Next label j135.

Do not redo the green native terminal or full material cube joins:
SatTerminalCube terminal_cube, SatCubeEquation row14_iff,
SatPoleMaterial material_cube_false_if_active, SatSelectorBounded
active44_from_trailing, SatMaterialDecision
material_cube_incompatible_with_trailing, and SatMaterialClear
pole_material_not_clear all compile. Their source hashes/receipts are in
MANIFEST-ADD-SAT-66.tsv and LEDGER.tsv. They keep the actual payment data.

The remaining sufficient goal is ⊢ I3.StdU16TrailingZerosAdopted16Nov;
the weaker exact native goal is ⊢ NativePole.active44 ≠ 0. The selected opaque
trailing_zeros function has no semantic law. Do not assert its ADOPTED-named
proposition, replace the function, or add an axiom. Merely allowing that
contract as a retained theorem parameter does not settle the unconditional
target. A source-backed law or real lead ruling is required.

Conditional result: some poleMaterial (i.val : F), i : Fin 29, violates the
full material cube. No particular numeric theta was unconditionally selected.
ClearMaterialCube is the proposed corrected statement, not a proof.
Its all-clear-material truth is still open. The pole family is proved non-clear.

VALID-JOIN.md states the ONE exact missing compilation/pre/index/variant/
semantic-public join and enumerates six other native supplier contracts.
No validity compile ran before material_cube was decided. Do not silently
promote source inspection into a compiled supplier application.

The accepted eighteen-premise theorem and original public-input theorem
are unchanged. No D or inhabitant. Preserve all source restrictions and
existing host turn.sh, cap, disk, cache and receipt policies. Do not rerun
unchanged suites or green focused modules. The final manifest replay is
deferred until an unconditional inhabitant or complete false witness.
''')
p=E/'PLAN-SATISFIER.md'
s=p.read_text().split('\nContinuation allocation, 27 November after 096477eb521')[0]
s+=f'''
Continuation allocation, 27 November after 096477eb521: NEW 80 compiles.
Priority is material_cube_added exclusively until decided, then valid.
Current pass spent {len(new)} compiles exclusively on material-cube transports,
its exact std-law dependency and clearance exclusion. No new target premise
is counted. A real semantic-attachment ruling is pending; no standard-library
contract is silently supplied. VALID-JOIN.md records independent source
inspection without a validity compile. The 30-new-compile checkpoint is not
reached. The exact early residual is in CHECKPOINT-NEW-013.md.
'''
p.write_text(s)
print('Round-five record:',len(new),'of 80 new compiles;',len(lean),'cumulative; no unconditional decision')
