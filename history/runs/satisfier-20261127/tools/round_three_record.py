"""Refresh source and audit references for the round-three progress headlines."""
import csv,hashlib,pathlib
E=pathlib.Path(__file__).resolve().parents[1]
rs=list(csv.DictReader((E/'LEDGER.tsv').open(),delimiter='\t'))
def current(module):
 p=E/'lean'/(module+'.lean');sha=hashlib.sha256(p.read_bytes()).hexdigest()
 return [r for r in rs if r['target'].endswith('/'+p.name) and r['exit']=='0' and r['source_sha256']==sha][-1]
p=E/'BUILD-RECORD.md'
s=p.read_text().split('\nContinuation round 3 current headlines')[0]
s+='''
Continuation round 3 current headlines (the same single evidence lean root
and EXACT unchanged LEAN_PATH/object order already recorded above; all paths
below are relative to this evidence directory):

'''
for m,n in [('SatEighteen','PTOP.Satisfier.Payment.real_payment_eighteen'),('SatPaymentHelper','PTOP.Satisfier.CopyReadback.helper_balance'),('SatPaymentReadback','Payment.rowIndex_physical, pre_read and checked_offset'),('SatPaymentPole','PTOP.Satisfier.Pole.payment_row_pole'),('SatModelPole','Pole.tagRow44 and actual_row_residual'),('SatReadbackCore','Readback.skip_block, read_block and balance_correct')]:
 r=current(m)
 s+=f"- lean/{m}.lean: {n}; source commit {r['source_revision']}; receipt {r['run']}; source SHA-256 {r['source_sha256']}.\n"
s+='''
The #print axioms in SatEighteen is the current eighteen-premise audit. It
lists three logical axioms plus the ten inherited library constants enumerated
in SATISFIER-RESULT.md. Helper balance, field injection and the concrete model
pole row list only the three logical axioms. No unchanged standalone audit
was rerun. The requested inhabitant and two remaining exact target joins are
still open. A model-row pole residual is not reported as the complete target's
false-hypothesis witness.

All sixty current modules have byte-matching successful receipts. The selected
source closure resolves every module exactly once. SatPaymentData is now pure
Nat data with a minimal Mathlib import; its exported values are unchanged. The
optimized generator permanently emits bounded-block read certificates, keeping
long suffixes out of the field-read leaf proofs. Rust r026/r027 records that
export and its manifest check. The original native proof and unchanged source
crates, programs, emitted modules, predecessor objects and runtime suites were
reused without mutation or replay. All compiler jobs finished. The remaining
budget is nine actual Lean invocations, with next label j114. The final
changed-module manifest replay remains deferred pending a completed inhabitant
or a compiled counterexample to one complete requested hypothesis.
'''
p.write_text(s)
