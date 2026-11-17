#!/usr/bin/env python3
"""Status: target not yet established. Tool record, nothing proved.
Usage: fv_package_joint.sh RUN [--attempt-prefix X21-unique]
Only raw inputs identical to X19's audited bundle are admitted. A changed emission
requires a separately reviewed type/provenance audit, not reuse of stale records.
"""
from pathlib import Path
import argparse, csv, hashlib, json, os, re, subprocess, sys
sys.dont_write_bytecode = True
import fv_package_joint_r3a_x19 as pkg
W = Path('/home/dombarker/project-offloads/future-version-20261111')
HERE = Path(__file__).resolve().parent
ORIGINAL = W/'x7/runs/d634ff96a62'
STATUS = 'target not yet established'

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def manifest(root, names=None):
    paths = sorted(names) if names is not None else sorted(str(p.relative_to(root)) for p in root.rglob('*') if p.is_file())
    result = {}
    for name in paths:
        p = root/name
        if p.is_symlink() or not p.is_file():
            raise RuntimeError('missing/nonregular input: '+str(p))
        result[name] = digest(p)
    return result

def equal(actual, expected, label):
    if actual != expected:
        changed = sorted(k for k in actual.keys() | expected.keys() if actual.get(k) != expected.get(k))
        raise RuntimeError(label+' REFUSED: '+', '.join(changed))

def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True)+'\n')

class RoutedRoot:
    """Adapt only X19's hard-coded raw run path. Its algorithm is unchanged.
    Resolve/provenance files remain the audited X19 originals, hash checked first.
    """
    def __init__(self, run): self.run = run
    def __truediv__(self, rel):
        p = W/rel
        if p.is_relative_to(ORIGINAL) and not p.is_relative_to(ORIGINAL/'tree'):
            return self.run/p.relative_to(ORIGINAL)
        return p

def package(run):
    if run != W/'x21env/runs/4d5140e0925' or run != run.resolve():
        raise RuntimeError('unaudited run root REFUSED')
    baseline = json.loads((HERE/'fv_package_joint_r3a_inputs.json').read_text())['sha256']
    routed = RoutedRoot(run)
    checked = {}
    for name, sha in baseline.items():
        p = routed/str(Path(name).relative_to(W))
        if digest(p) != sha:
            raise RuntimeError('audited input mismatch; packaging REFUSED: '+str(p))
        checked[str(p)] = sha
    out = W/'x21env/joint'
    from fv_package_joint_r3a_delta import check_externals
    check_externals(run, ORIGINAL)
    data, inputs = pkg.load(routed, W/'x19/final01-work/dump')
    shared, reasons = pkg.decide(data)
    pkg.generate(data, shared, out)
    rows = pkg.plants(data, shared, out)
    rows.append('real: '+pkg.gates(data, shared, out))
    (out/'gates-plants.txt').write_text('Status: '+STATUS+'\n'+'\n'.join(rows)+'\n')
    save(out/'inputs.json', {'status':STATUS, 'sha256':checked, 'x19_load_inputs':inputs, 'shared':sorted(shared), 'decisions':reasons})
    with (out/'shared-names.tsv').open('w') as f:
        writer = csv.writer(f, delimiter='\t', lineterminator='\n')
        writer.writerow(['name','kind','decision','reason'])
        for name in sorted(reasons):
            block = data['verifier']['blocks'].get(name) or data['pool']['blocks'][name]
            writer.writerow([name,block['kind'],'shared' if name in shared else 'program namespace',reasons[name]])
    subprocess.run([sys.executable, str(HERE/'fv_package_joint_r3a_smoke.py'), str(out)], check=True)
    from fv_package_joint_r3a_delta import check_sources
    check_sources(out/'src', W/'x19/final03/src')
    save(out/'packaged-sources.json', manifest(out/'src'))
    print('G-reproduce audited R3A delta PASS', flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', type=Path)
    parser.add_argument('--attempt-prefix', default=None)
    parser.add_argument('--package-only', action='store_true', help='diagnostic; never produces a completion gate')
    args = parser.parse_args()
    # Lexical and resolved paths must agree: do not follow run-directory symlinks.
    run = args.run.absolute()
    if run != run.resolve() or run != W/'x21env/runs/4d5140e0925':
        raise RuntimeError('run must be the audited nonsymlink x21env/runs/4d5140e0925')
    if not run.is_dir() or (W/'x21env/joint').exists(): raise RuntimeError('missing run or joint already exists')
    prefix = args.attempt_prefix or 'X21ENV-'+run.name
    if not re.fullmatch(r'X21ENV-[A-Za-z0-9_-]+', prefix): raise RuntimeError('invalid X21 attempt prefix')
    baseline = json.loads((HERE/'fv_package_joint_r3a_inputs.json').read_text())['sha256']
    raw_names = [str(Path(p).relative_to(ORIGINAL)) for p in baseline if Path(p).is_relative_to(ORIGINAL) and not Path(p).is_relative_to(ORIGINAL/'tree')]
    raw_before = manifest(run, raw_names)
    driver_before = manifest(W/'x7/bin')
    # Every compute job, including packaging, has a fresh fv_slot receipt.
    attempts = []
    def slot(label, command):
        attempt = prefix+'-'+label
        attempts.append(attempt)
        env = dict(os.environ, FV_CAP_G='8', PYTHONDONTWRITEBYTECODE='1')
        rc = subprocess.run(['bash',str(W/'fv_slot.sh'),attempt,'2400']+command,env=env).returncode
        if rc: raise RuntimeError(attempt+' exit '+str(rc))
    try:
        slot('package', [sys.executable,str(HERE/'fv_package_joint_r3a.py'),'_package',str(run)])
        out = W/'x21env/joint'
        save(out/'raw-before.json', raw_before)
        save(out/'driver-before.json', driver_before)
        if args.package_only: return
        src = out/'src'; obj = out/'out'; obj.mkdir()
        lp = str(obj)+':'+str(W/'x20/joint/out')+':'+str(W/'x20/aeneas-objs')+':'+(W/'x20/packages-path.txt').read_text().strip()
        (out/'LEAN_PATH.txt').write_text(lp+'\n')
        lean = str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean')
        records = []
        modules = ['NativePlant']+['AspisShared/'+m for m in ['TypesExternal','FunsExternal']]+[ns+'/'+m for ns in ['AspisX1','AspisX2'] for m in ['TypesExternal','Types','FunsExternal','Funs']]+['JointSmoke']
        reuse = []
        for module in modules:
            old = W/'x20/joint/src'/(module+'.lean')
            if module not in ['NativePlant','JointSmoke'] and old.is_file() and digest(src/(module+'.lean')) == digest(old):
                reuse.append({'module':module,'source_sha256':digest(old),'object':str(W/'x20/joint/out'/(module+'.olean')),'object_sha256':digest(W/'x20/joint/out'/(module+'.olean'))})
                continue
            target = obj/(module+'.olean'); target.parent.mkdir(parents=True, exist_ok=True)
            command = ['env','PATH=/usr/bin:/bin','LEAN_PATH='+lp,lean,'-j1','-M7000','-DElab.async=false','-DmaxErrors=100000','-R',str(src),'-o',str(target),str(src/(module+'.lean'))]
            slot(module.replace('/','-'), [sys.executable,str(HERE/'fv_package_joint_r3a.py'),'_compile',str(out),module,json.dumps(command)])
            records.append(json.loads((out/(module.replace('/','-')+'.result.json')).read_text()))
        save(out/'reuse.json', reuse)
        save(out/'compiles.json', records)
        save(out/'objects.json', manifest(obj))
        save(out/'raw-after.json', manifest(run,raw_names))
        save(out/'driver-after.json', manifest(W/'x7/bin',driver_before))
        equal(manifest(run,raw_names),raw_before,'G-raw-unchanged')
        equal(manifest(W/'x7/bin',driver_before),driver_before,'G-driver-unchanged')
        save(out/'gates.json', {'status':STATUS,'G-reproduce':'PASS','G-raw-unchanged':'PASS','G-driver-unchanged':'PASS','attempts':attempts,'joint_exit':records[-1]['exit'],'joint_errors':records[-1]['errors']})
        print('G-reproduce PASS; G-raw-unchanged PASS; G-driver-unchanged PASS', flush=True)
    finally:
        equal(manifest(run,raw_names),raw_before,'G-raw-unchanged')
        equal(manifest(W/'x7/bin',driver_before),driver_before,'G-driver-unchanged')

if __name__ == '__main__':
    if len(sys.argv)>1 and sys.argv[1]=='_package':
        package(Path(sys.argv[2]))
    elif len(sys.argv)>1 and sys.argv[1]=='_compile':
        out, module, command = Path(sys.argv[2]), sys.argv[3], json.loads(sys.argv[4])
        with (out/(module.replace('/','-')+'.log')).open('w') as log:
            rc = subprocess.run(command,stdout=log,stderr=subprocess.STDOUT).returncode
        log = (out/(module.replace('/','-')+'.log')).read_text()
        errors = len(re.findall(r': error',log))
        save(out/(module.replace('/','-')+'.result.json'), {'status':STATUS,'module':module,'exit':rc,'errors':errors,'command':command})
        if module=='NativePlant':
            if rc!=1 or errors==0 or 'X19_planted_missing_constant' not in log: raise RuntimeError('native plant escaped')
        elif rc!=0 or errors!=0: raise RuntimeError('compile failed: '+module)
        print(module,rc,errors)
    else:
        main()
