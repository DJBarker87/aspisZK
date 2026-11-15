"""Status: target not yet established. Copy finite test records; never delete sources or keys."""
from pathlib import Path
import sys,shutil,hashlib,re,difflib,glob,json
w=Path(sys.argv[1]);d=w/'f1/r2i';out=d/'results'
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True);t=p.with_name(p.name+'.new');t.write_bytes(b);t.replace(p)
def cp(src,dst):put(dst,src.read_bytes())
lines=['Status: target not yet established','attempt\texit\twall\tpeak_RSS_kB\tcgroup_peak_B\tcap\tcommand']
for r in sorted((w/'receipts').glob('F1R-*')):
 if not (r/'exit').exists():
  if r.name.startswith('F1R-collect-'):continue
  raise Exception('unfinished '+str(r))
 for f in r.iterdir():
  if f.is_file():cp(f,out/'receipts'/r.name/f.name)
 t=(r/'time.log').read_text();wall=re.search(r'Elapsed \(wall clock\) time.*?: (.*)',t).group(1);rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',t).group(1)
 lines.append('\t'.join([r.name,(r/'exit').read_text().strip(),wall,rss,(r/'cgroup_memory_peak').read_text().strip(),(r/'slot.txt').read_text().splitlines()[-1], ' '.join((r/'argv.txt').read_text().splitlines())]))
put(out/'host-attempts.tsv',('\n'.join(lines)+'\n').encode())
# Original and instrumented runtime source: preserve exact diff and hashes, not the vendored dependency.
a=Path(glob.glob('/home/dombarker/.cargo/registry/src/*/solana-syscalls-4.2.1/src/lib.rs')[0]);b=d/'solana-syscalls/src/lib.rs'
put(out/'runtime-observer.diff',''.join(difflib.unified_diff(a.read_text().splitlines(True),b.read_text().splitlines(True),fromfile='registry/solana-syscalls-4.2.1/src/lib.rs',tofile='private-observer/src/lib.rs')).encode())
for name in ['boundary-item.txt','svm-instrument.txt']:cp(d/name,out/name)
for f in (d/'rust').glob('*.rs'):cp(f,out/'built-rust'/f.name)
for f in (d/'build/src').rglob('*.lean'):
 if f.name not in ['Funs.lean','Types.lean']:cp(f,out/'built-pkg'/f.relative_to(d/'build/src'))
for name in ['compile.tsv','link.tsv','f1run.sha256','closure.tsv']:cp(d/'build'/name,out/'build'/name)
for f in (d/'build/logs').iterdir():
 if f.name.endswith('.time') or f.name=='emitted.sha256':cp(f,out/'build/logs'/f.name)
# Test text and machine observations. Large digest lists and raw stderr stay on host, hash-ledgered below.
for mode in ['selftest','scan']:
 for f in (d/'runs/s1'/mode).iterdir():cp(f,out/mode/f.name)
for f in (d/'runs/s1/program').iterdir():
 if f.name.endswith('.lean.err'):
  cptext=''.join(l for l in f.read_text().splitlines(True) if not l.startswith('F1REC\tdigest\t'))
  put(out/'program'/f.name,cptext.encode())
 elif f.suffix in ['.json','.stdout','.time'] or f.name=='run.tsv':cp(f,out/'program'/f.name)
for f in (d/'runs/s1/link').iterdir():cp(f,out/'program/link-raw'/f.name)
for mode in ['svm','svm-control']:
 for f in (d/'runs'/mode).rglob('*'):
  if f.is_file():cp(f,out/mode/f.relative_to(d/'runs'/mode))
for n in ['verify-lean.jsonl','verify-rust.jsonl','verify-run.tsv','vfx.sha256','binaries.sha256','scan-classify.tsv','s2-steps.tsv']:
 cp(d/'runs/s2'/n,out/'verify'/n)
for mode in ['trace-lean','trace-rust']:
 for f in (d/'runs/s3'/mode).glob('*.trace'):cp(f,out/'intermediate'/mode/f.name)
for mode in ['selfcheck','program-check','verify-check','intermediate-check','signature','svmcontrol']:
 attempt={'selfcheck':'selfcheck-1','program-check':'program-check-1','verify-check':'verify-check-3','intermediate-check':'intermediate-check-1','signature':'signature-2','svmcontrol':'svmcontrol-1'}[mode]
 cp(w/'receipts'/('F1R-'+attempt)/'stdout.log',out/(mode+'.txt'))
# Hash ALL own scripts, package sources, binaries, input files and complete run outputs (including excluded digest logs).
files=[]
for sub in ['bin','rust','build/src','runs']:
 files.extend(f for f in (d/sub).rglob('*') if f.is_file())
files += [d/'source.tar',d/'build/f1run',d/'solana-syscalls/src/lib.rs',d/'tree/tools/r1-cost-probe/Cargo.toml',d/'tree/tools/r1-cost-probe/Cargo.lock',d/'tree-trace/crates/aspis-r1-cost-probe/src/one_tx.rs']
raw=w/'r2i/x7/runs/f75314f3394/verifier'
files += list((raw/'aeneas/raw/AspisX1').glob('*.lean'))+[raw/'externals.tsv']
old=w/'r2h/x7/runs/r2h-f0b57a47776/verifier'
files += list((old/'aeneas/raw/AspisX1').glob('*.lean'))+[old/'externals.tsv']
files += [f for f in (w/'f1/fixtures/program').glob('*') if f.is_file()]+[w/'f1/fixtures/mut/mutant-sample.tsv',w/'f1/fixtures/s3.list']
files += [w/f'r2i/out/{mode}-7f9d3f9205b/artifacts/aspis_r1_cost_probe_program.so' for mode in ['deploy','meas']]
files += [f for f in (d/'target-trace/release/deps').glob('aspis_r1_cost_probe-*') if f.is_file() and f.stat().st_mode & 0o111]
files += [d/'target-tools/release/f1_svm',d/'target-host/release/examples/f1_host',w/'f1/target-tools-cf98/release/f1_svm']
put(out/'files.sha256',(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+str(f)+'\n' for f in sorted(set(files)))).encode())
# Archive tree identity, independently reconstructed from the retained git archive (no extractions or mutations).
import tarfile
with tarfile.open(d/'source.tar') as tar:
 ts=[]
 for name in ['tools/r1-cost-probe/Cargo.toml','tools/r1-cost-probe/Cargo.lock']:
  before=tar.extractfile(name).read().decode();after=(d/'tree'/name).read_text()
  put(out/('tools-'+Path(name).name+'.diff'),''.join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile='archive/'+name,tofile='observer/'+name)).encode())
 for m in tar:
  if m.isfile():
   expected=tar.extractfile(m).read();ts.append(hashlib.sha256(expected).hexdigest()+'  '+m.name)
   for tree,exceptions in [('tree',{'tools/r1-cost-probe/Cargo.toml','tools/r1-cost-probe/Cargo.lock'}),('tree-trace',{'crates/aspis-r1-cost-probe/src/one_tx.rs'})]:
    if m.name not in exceptions:assert (d/tree/m.name).read_bytes()==expected,(tree,m.name)
 put(out/'archive-files.sha256',('\n'.join(ts)+'\n').encode())
print('\n'.join(lines));print('Status: target not yet established')

print('Fresh archive files match both source trees except the documented tools manifest/lock and trace-only append; examples/binaries are additional files.')
