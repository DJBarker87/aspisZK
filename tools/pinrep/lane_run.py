#!/usr/bin/env python3
"""Consolidated Lean lane runner (Python 3 stdlib only, no host identifiers).
Subcommands: plan, run, ledger, audit, closure.
"""
import argparse, csv, hashlib, json, os, pathlib, re, shutil, subprocess, sys

# Owner, 3 December 2026: one setting for every Lean build: -M7000, MemoryHigh 6G, MemoryMax 8G, no swap. Nothing above it.
MAX_MEM_HIGH, MAX_MEM_MAX, MAX_LEAN_MEM_MB, MIN_DISK_GIB = 6 * 1024**3, 8 * 1024**3, 7000, 60
# Revision 8 (owner, 9 December 2026): the default floor stays 64 GiB; a job may set disk_floor_gib down to 60 GiB (small proof jobs only).
DEFAULT_DISK_GIB = 64
# Revision 9 (owner, 9 December 2026 ~19:05, 'keep the nuc quiet'): optional manifest keys cpu_quota (e.g. '150%') and nice (0-19).
# Absent keys leave the scope exactly as in revision 8.
# Revision 3 (owner, 2 December 2026): exceptions BY MODULE NAME only, up to this ceiling, each with a passing receipt.
EXC_MEM_HIGH, EXC_MEM_MAX, EXC_LEAN_MEM_MB = 6 * 1024**3, 8 * 1024**3, 7000
DEFAULT_TOOLCHAIN = 'leanprover/lean4:v4.36.0-rc2'
DEFAULT_ALLOWLIST = ['propext', 'Classical.choice', 'Quot.sound']
EXTERNAL_PREFIXES = {
    'Mathlib', 'Lean', 'Init', 'Std', 'Batteries', 'Aesop', 'Qq',
    'ProofWidgets', 'Plausible', 'ImportGraph', 'LeanSearchClient', 'Aeneas',
}
DEFAULT_ADMISSION = 'streamb-slots/turn.sh'
LEDGER_COLS = ['target', 'exit', 'wall_seconds', 'peak_rss_kib', 'swap', 'source_revision', 'source_sha256', 'closure_sha256', 'memory_high', 'memory_max', 'lean_mem_mb', 'limit_evidence']
AXIOM_RE = re.compile(r"'([^'\n]+)'\s+(?:depends on axioms:\s*\[([\s\S]*?)\]|(does not depend on any axioms))")


def parse_bytes(spec):
    s = str(spec).strip().upper()
    if s == '0':
        return 0
    m = re.fullmatch(r'(\d+)([KMG]?)', s)
    if not m:
        raise ValueError(f'invalid memory cap: {spec}')
    return int(m.group(1)) * {'': 1, 'K': 1024, 'M': 1024**2, 'G': 1024**3}[m.group(2)]


def resolve_path(p, base):
    q = pathlib.Path(p)
    return q if q.is_absolute() else (base / q)


def sha256_file(path): return hashlib.sha256(path.read_bytes()).hexdigest()


def rel_str(path, base):
    try: return str(path.relative_to(base))
    except ValueError: return str(path)


def parse_imports(path, external):
    out, depth = [], 0
    for line in path.read_text(encoding='utf-8').splitlines():
        t = line.strip()
        if depth or t.startswith('/-'):
            depth = max(0, depth + t.count('/-') - t.count('-/'))
            continue
        if not t or t.startswith('--') or t in ('module', 'prelude'):
            continue
        m = re.match(r'(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(\S+)', t)
        if not m:
            break
        if m.group(1).split('.')[0] not in external:
            out.append(m.group(1))
    return out


def read_paths_file(paths_file, paths_base):
    return [resolve_path(s, paths_base) for line in paths_file.read_text(encoding='utf-8').splitlines() if (s := line.strip()) and not s.startswith('#')]


def load_module_limits(cfg, home):
    out = {}
    for mod, e in (cfg.get('module_limits') or {}).items():
        if set(e) != {'memory_high', 'memory_max', 'lean_mem_mb', 'evidence'}:
            raise ValueError(f'module_limits {mod}: needs exactly memory_high, memory_max, lean_mem_mb, evidence')
        if not str(e['evidence']).strip():
            raise ValueError(f'module_limits {mod}: empty evidence')
        if parse_bytes(e['memory_high']) > EXC_MEM_HIGH or parse_bytes(e['memory_max']) > EXC_MEM_MAX or int(e['lean_mem_mb']) > EXC_LEAN_MEM_MB:
            raise ValueError(f'module_limits {mod}: above the 6G/8G/7000 ceiling')
        out[mod] = {'mem_high': str(e['memory_high']), 'mem_max': str(e['memory_max']), 'lean_mem': int(e['lean_mem_mb']),
                    'evidence': str(e['evidence']), 'evidence_path': resolve_path(e['evidence'], home)}
    return out


# Revision 5 (owner, 2 December 2026): a module whose IMPORT LOAD ALONE passes the default threshold may use an import-only
# receipt as evidence, up to 5G / 6G / 5800, no swap. The receipt is the runner's own receipt of <Module>ImportProbe.lean,
# a file beside the module with exactly the same import lines and nothing else, run at the default threshold.
IMP_MEM_HIGH, IMP_MEM_MAX, IMP_LEAN_MEM_MB = 5 * 1024**3, 6 * 1024**3, 5800


def import_only_evidence(mod, lim, src):
    d, probe = lim['evidence_path'], f"{mod.split('.')[-1]}ImportProbe"
    if src is None or not (d / 'ledger.tsv').is_file():
        return False
    rows = list(csv.DictReader((d / 'ledger.tsv').open(encoding='utf-8', newline=''), delimiter='\t'))
    if len(rows) != 1 or pathlib.Path(rows[0]['target']).stem != probe:
        return False
    def fail(why):
        raise RuntimeError(f'module_limits {mod}: import-only evidence refused ({why}): {lim["evidence"]}')
    r, f = rows[0], src.with_name(probe + '.lean')
    if not f.is_file() or hashlib.sha256(f.read_bytes()).hexdigest() != r['source_sha256']:
        fail('probe source missing or different from the receipt')
    lines = lambda q: [s.strip() for s in q.read_text(encoding='utf-8').splitlines() if s.strip()]
    if any(not s.startswith('import ') for s in lines(f)):
        fail('the probe is not imports only')
    if sorted(lines(f)) != sorted(s for s in lines(src) if s.startswith('import ')):
        fail('the probe does not have the import lines of the module')
    if int(r['lean_mem_mb']) != MAX_LEAN_MEM_MB or int(r['peak_rss_kib']) <= MAX_LEAN_MEM_MB * 1024:
        fail('import load not measured above the default threshold')
    if r['exit'] != '0' and 'lean::memory_exception' not in (d / 'output').read_text(encoding='utf-8', errors='replace'):
        fail('the probe failed for another reason than memory')
    if parse_bytes(lim['mem_high']) > IMP_MEM_HIGH or parse_bytes(lim['mem_max']) > IMP_MEM_MAX or lim['lean_mem'] > IMP_LEAN_MEM_MB:
        fail('above the 5G/6G/5800 ceiling for this kind of evidence')
    return True


def check_evidence(mod, lim, sha=None, src=None):
    if import_only_evidence(mod, lim, src):
        return
    d = lim['evidence_path']
    # Revision 4: a result.json receipt is accepted, and must match the module AND the present source hash.
    if (d / 'result.json').is_file():
        r = json.loads((d / 'result.json').read_text(encoding='utf-8'))
        if r.get('exit') != 0 or r.get('target') != mod or not sha or r.get('source_sha256') != sha:
            raise RuntimeError(f'module_limits {mod}: result.json is not a passing receipt for this module at this source hash: {lim["evidence"]}')
        return
    ex = next((d / n for n in ('EXIT', 'exit') if (d / n).is_file()), None)
    if ex is None or ex.read_text(encoding='utf-8').strip() != '0':
        raise RuntimeError(f'module_limits {mod}: evidence is not a passing receipt directory: {lim["evidence"]}')
    text = ''.join((d / n).read_text(encoding='utf-8', errors='replace') for n in ('argv.txt', 'ledger.tsv') if (d / n).is_file())
    if not re.search(rf'(?<![\w.]){re.escape(mod)}(?:\.lean)?(?![\w])', text):
        raise RuntimeError(f'module_limits {mod}: evidence receipt does not name the module: {lim["evidence"]}')


def load_manifest(args):
    cfg = json.loads(pathlib.Path(args.manifest).read_text(encoding='utf-8'))
    for req in ('job', 'source_revision', 'source_root', 'roots', 'paths_file'):
        if req not in cfg:
            raise ValueError(f'manifest missing required field: {req}')
    base = pathlib.Path(args.base_dir).resolve() if args.base_dir else pathlib.Path.cwd().resolve()
    home = pathlib.Path.home()
    paths_base = pathlib.Path(args.paths_base).resolve() if args.paths_base else home
    mem_high, mem_max, mem_swap = str(cfg.get('memory_high', '6G')), str(cfg.get('memory_max', '8G')), str(cfg.get('memory_swap_max', '0'))
    lean_mem, disk_floor = int(cfg.get('lean_mem_mb', MAX_LEAN_MEM_MB)), int(cfg.get('disk_floor_gib', DEFAULT_DISK_GIB))
    if parse_bytes(mem_high) > MAX_MEM_HIGH or parse_bytes(mem_max) > MAX_MEM_MAX or parse_bytes(mem_swap) != 0:
        raise ValueError(f'memory caps exceed limit (5G/6G/0): {mem_high}/{mem_max}/{mem_swap}')
    if lean_mem > MAX_LEAN_MEM_MB or disk_floor < MIN_DISK_GIB:
        raise ValueError(f'lean_mem_mb>{MAX_LEAN_MEM_MB} or disk_floor_gib<{MIN_DISK_GIB}: {lean_mem}/{disk_floor}')
    work_dir = pathlib.Path(args.work_dir).resolve() if args.work_dir else resolve_path(cfg.get('work_dir', f"project-offloads/codex-{cfg['job']}"), home)
    objects_dir = pathlib.Path(args.objects_dir).resolve() if args.objects_dir else (resolve_path(cfg['objects_dir'], home) if 'objects_dir' in cfg else work_dir / 'objects')
    lake_dir = resolve_path(cfg['lake_dir'], paths_base) if cfg.get('lake_dir') else None
    tc_file = (lake_dir / 'lean-toolchain') if lake_dir else None
    toolchain = tc_file.read_text(encoding='utf-8').strip() if (tc_file and tc_file.is_file()) else cfg.get('toolchain', DEFAULT_TOOLCHAIN)
    return {
        'cfg': cfg, 'base': base, 'paths_base': paths_base,
        'source_root': resolve_path(cfg['source_root'], base),
        'search_dirs': [resolve_path(d, base) for d in (cfg.get('search') or [cfg['source_root']])],
        'paths_file': resolve_path(cfg['paths_file'], base),
        'work_dir': work_dir, 'objects_dir': objects_dir, 'lake_dir': lake_dir,
        'admission': resolve_path(cfg.get('admission') or DEFAULT_ADMISSION, home),
        'external': EXTERNAL_PREFIXES | set(cfg.get('external', [])),
        'receipt_files': [resolve_path(r, base) for r in cfg.get('receipts', [])],
        'mem_high': mem_high, 'mem_max': mem_max, 'mem_swap': mem_swap,
        'lean_mem': lean_mem, 'time_limit_s': int(cfg.get('time_limit_s', 600)),
        'disk_floor_gib': disk_floor, 'toolchain': toolchain,
        'cpu_quota': (str(cfg['cpu_quota']) if re.fullmatch(r'[1-9][0-9]{0,3}%', str(cfg.get('cpu_quota', '100%'))) else (_ for _ in ()).throw(ValueError('cpu_quota must look like 150%'))) if 'cpu_quota' in cfg else None,
        'nice': (int(cfg['nice']) if 0 <= int(cfg['nice']) <= 19 else (_ for _ in ()).throw(ValueError('nice must be 0..19'))) if 'nice' in cfg else None,
        'module_limits': load_module_limits(cfg, home),
    }


def compute_closure(ctx):
    olean_roots = read_paths_file(ctx['paths_file'], ctx['paths_base']) if ctx['paths_file'].is_file() else []
    resolved, ambiguous, prebuilt, missing, deps = {}, {}, {}, {}, {}
    order, visiting, visited = [], set(), set()

    def locate(mod):
        rel = pathlib.Path(*mod.split('.')).with_suffix('.lean')
        hits = [(d / rel, d) for d in ctx['search_dirs'] if (d / rel).is_file()]
        if hits:
            if len(hits) > 1:
                ambiguous[mod] = [h[0] for h in hits]
            return 'local', hits[0]
        orel = pathlib.Path(*mod.split('.')).with_suffix('.olean')
        for r in olean_roots:
            if (r / orel).is_file():
                return 'prebuilt', r / orel
        return 'missing', None

    def dfs(mod, importer):
        if mod in visited:
            return
        if mod in visiting:
            raise RuntimeError(f'import cycle involving {mod}')
        kind, val = locate(mod)
        if kind == 'prebuilt':
            prebuilt[mod] = val
            visited.add(mod)
            return
        if kind == 'missing':
            missing.setdefault(mod, set()).add(importer)
            return
        visiting.add(mod)
        resolved[mod] = val
        imps = parse_imports(val[0], ctx['external'])
        deps[mod] = imps
        for dep in imps:
            dfs(dep, mod)
        visiting.remove(mod)
        visited.add(mod)
        order.append(mod)

    for root in ctx['cfg']['roots']:
        dfs(root, '<root>')
    return {'order': order, 'resolved': resolved, 'ambiguous': ambiguous, 'prebuilt': prebuilt, 'missing': missing, 'deps': deps}


def compute_closure_hashes(ctx, cl):
    shas = {m: sha256_file(cl['resolved'][m][0]) for m in cl['order']}
    paths_sha = sha256_file(ctx['paths_file']) if ctx['paths_file'].is_file() else ''
    trans, chashes = {}, {}
    pre = {m: sha256_file(q) for m, q in cl['prebuilt'].items()}  # revision 6: a changed prebuilt object changes the closure hash
    for mod in cl['order']:
        s = set()
        for dep in cl['deps'].get(mod, ()):
            if dep in cl['resolved']:
                s.add(dep)
                s.update(trans[dep])
        trans[mod] = s
        payload = {
            'source_sha256': shas[mod],
            'imports': [[d, shas[d]] for d in sorted(s)],
            'paths_sha256': paths_sha,
            'prebuilt': sorted([d, pre[d]] for m in (s | {mod}) for d in cl['deps'].get(m, ()) if d in pre),
            'format': ctx['cfg'].get('format', ''),
            'toolchain': ctx['toolchain'],
        }
        chashes[mod] = hashlib.sha256(json.dumps(payload, separators=(',', ':')).encode('utf-8')).hexdigest()
    return shas, chashes


def load_receipts(ctx):
    rows = []

    def add_tsv(path):
        if not path.is_file(): return
        with path.open(encoding='utf-8') as f:
            for r in csv.DictReader(f, delimiter='\t'):
                if {'target', 'exit', 'source_sha256'} <= r.keys():
                    try:
                        csha = (r.get('closure_sha256') or '').strip()
                        rows.append((pathlib.Path(r['target']).name, r['target'], int(r['exit']), r['source_sha256'], csha, int(r.get('lean_mem_mb') or MAX_LEAN_MEM_MB)))
                    except ValueError: pass

    def add_json(path):
        if not path.is_file(): return
        data = json.loads(path.read_text(encoding='utf-8'))
        for r in (data if isinstance(data, list) else []):
            if isinstance(r, dict) and r.get('exit') is not None and 'target' in r and 'source_sha256' in r:
                csha = str(r.get('closure_sha256') or '').strip()
                rows.append((pathlib.Path(r['target']).name, r['target'], int(r['exit']), r['source_sha256'], csha, int(r.get('lean_mem_mb') or MAX_LEAN_MEM_MB)))

    add_tsv(ctx['work_dir'] / 'LEDGER.tsv')
    for p in sorted((ctx['work_dir'] / 'receipts').glob('*/ledger.tsv')) if (ctx['work_dir'] / 'receipts').is_dir() else []:
        add_tsv(p)
    for extra in ctx['receipt_files']:
        (add_json if extra.suffix == '.json' else add_tsv)(extra)
    return rows


def receipt_status(receipts, rel_target, src_name, sha, csha, lean_mem=MAX_LEAN_MEM_MB):
    # A failure blocks only at limits at least as large as the ones requested now.
    has_fail = has_stale = False
    for rname, rtarget, rc, rsha, rcsha, rmem in receipts:
        if not (rtarget == rel_target or rname == src_name):
            continue
        if rcsha:
            if rcsha == csha:
                if rc == 0: return 'SKIP'
                if rmem >= lean_mem: has_fail = True
        elif rsha == sha:
            has_stale = True
    if has_fail: return 'BLOCKED'
    return 'STALE-FORMAT' if has_stale else 'BUILD'


def cmd_closure(ctx):
    cl = compute_closure(ctx)
    print(f"roots: {len(ctx['cfg']['roots'])}  local: {len(cl['order'])}  prebuilt: {len(cl['prebuilt'])}  ambiguous: {len(cl['ambiguous'])}  missing: {len(cl['missing'])}")
    for mod, cands in sorted(cl['ambiguous'].items()):
        others = ', '.join(rel_str(c, ctx['base']) for c in cands[1:])
        print(f"  AMBIGUOUS {mod}: chosen={rel_str(cands[0], ctx['base'])} shadowed=[{others}]")
    for mod, imps in sorted(cl['missing'].items()):
        print(f"  MISSING {mod} (imported by: {', '.join(sorted(imps))})")
    return 1 if cl['missing'] else 0


def cmd_plan(ctx):
    cl = compute_closure(ctx)
    for root in ctx['cfg']['roots']:
        if root in cl['missing']:
            print(f'ERROR: root module missing: {root}', file=sys.stderr)
            return 1
    for mod, cands in sorted(cl['ambiguous'].items()):
        print(f"WARN: ambiguous {mod} -> {rel_str(cands[0], ctx['base'])} ({len(cands)} matches)", file=sys.stderr)
    receipts = load_receipts(ctx)
    shas, chashes = compute_closure_hashes(ctx, cl)
    for mod in cl['order']:
        src_path, _ = cl['resolved'][mod]
        rel, sha, csha = rel_str(src_path, ctx['base']), shas[mod], chashes[mod]
        lm = ctx['module_limits'].get(mod, {}).get('lean_mem', ctx['lean_mem'])
        print(f"{receipt_status(receipts, rel, src_path.name, sha, csha, lm)}\t{mod}\t{rel}\t{sha[:12]}\t{csha[:12]}")
    return 0


# Revision 6 (2 December 2026, after two mixed environments): ONE payment format per job, one writer per object root.
# Every object root has a format: its own .format file (written by this runner), or an entry in ~/project-offloads/ROOT-FORMATS.tsv
# ("path prefix<TAB>format", longest prefix wins, real paths). 'any' is for libraries only. An undeclared root is refused.
FORMATS = {'old', 'relayer', 'pin3'}


def root_registry():
    f, out = pathlib.Path.home() / 'project-offloads' / 'ROOT-FORMATS.tsv', []
    if f.is_file():
        for s in f.read_text(encoding='utf-8').splitlines():
            if s.strip() and not s.startswith('#'):
                pre, fmt = s.split('\t')[:2]
                out.append((str((pathlib.Path.home() / pre).resolve()), fmt.strip()))
    return sorted(out, key=lambda x: -len(x[0]))


def root_format(root, registry):
    rp = str(root.resolve())
    reg = next((fmt for pre, fmt in registry if rp == pre or rp.startswith(pre + '/')), None)
    f = root / '.format'
    own = f.read_text(encoding='utf-8').strip() if f.is_file() else None
    if own and reg and own != reg:
        raise RuntimeError(f'object root has two formats ({own} in .format, {reg} in the registry): {root}')
    return own or reg


def check_roots(ctx):
    fmt, obj, work = ctx['cfg'].get('format'), ctx['objects_dir'], ctx['work_dir']
    if fmt not in FORMATS:
        raise RuntimeError(f"manifest needs 'format', one of {sorted(FORMATS)}")
    reg = root_registry()
    for r in read_paths_file(ctx['paths_file'], ctx['paths_base']):
        if r.resolve() == obj.resolve():
            continue
        if r.is_symlink():
            raise RuntimeError(f'object root is a symbolic link: {r}')
        got = root_format(r, reg)
        if got is None:
            raise RuntimeError(f'object root has no declared format (.format or ROOT-FORMATS.tsv): {r}')
        if got not in (fmt, 'any'):
            raise RuntimeError(f'MIXED FORMATS: job is {fmt}, root is {got}: {r}')
    if obj.is_symlink() or work.is_symlink() or not str(obj.resolve()).startswith(str(work.resolve()) + '/'):
        raise RuntimeError(f'objects_dir must be a real directory inside work_dir: {obj}')
    if (obj / '.sealed').exists():
        raise RuntimeError(f'object root is sealed, use a new work_dir: {obj}')
    own = root_format(obj, reg) if obj.is_dir() else None
    if own is None and obj.is_dir() and any(obj.rglob('*.olean')):
        raise RuntimeError(f'object root has objects but no declared format, use a new work_dir: {obj}')
    if own not in (None, fmt):
        raise RuntimeError(f'MIXED FORMATS: job is {fmt}, its own object root is {own}: {obj}')
    obj.mkdir(parents=True, exist_ok=True)
    (obj / '.format').write_text(fmt + '\n', encoding='utf-8')


def cmd_seal(ctx):
    obj = ctx['objects_dir']
    check_roots(ctx)
    files = sorted(q for q in obj.rglob('*.olean'))
    (obj / 'SHA256SUMS').write_text(''.join(f'{sha256_file(q)}  {q.relative_to(obj)}\n' for q in files), encoding='utf-8')
    (obj / '.sealed').write_text('sealed\n', encoding='utf-8')
    for q in [*obj.rglob('*'), obj]:
        if not q.is_symlink():
            q.chmod(q.stat().st_mode & ~0o222)
    print(f'sealed {len(files)} objects: {obj}')
    return 0


def build_host_paths(ctx):
    roots = read_paths_file(ctx['paths_file'], ctx['paths_base'])
    check_roots(ctx)
    missing_dirs = [str(p) for p in roots if not p.is_dir()]
    if missing_dirs:
        raise RuntimeError('missing object roots: ' + ', '.join(missing_dirs[:5]))
    obj = ctx['objects_dir']
    obj.mkdir(parents=True, exist_ok=True)
    if not roots or roots[0].resolve() != obj.resolve():
        roots = [obj] + roots
    return roots


def run_scoped_lean(ctx, lean_paths, root_dir, src_path, out_olean, receipt_dir):
    home = pathlib.Path.home()
    floor = ctx['disk_floor_gib'] * 1024**3
    receipt_dir.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, PATH=str(home / '.elan/bin') + os.pathsep + os.environ.get('PATH', ''),
               ELAN_TOOLCHAIN=ctx['toolchain'],
               STREAMB_CAP_G=str(max(1, parse_bytes(ctx['mem_max']) // 1024**3)))
    if shutil.disk_usage(ctx['work_dir']).free < floor:
        raise RuntimeError(f"free disk below {ctx['disk_floor_gib']} GiB before admission")
    with (receipt_dir / 'admission').open('w', encoding='utf-8') as af:
        subprocess.run([str(ctx['admission'])], env=env, check=True, stdout=af, stderr=subprocess.STDOUT)
    if shutil.disk_usage(ctx['work_dir']).free < floor:
        raise RuntimeError(f"free disk below {ctx['disk_floor_gib']} GiB after admission")

    lean_cmd = (['lake', 'env'] if ctx['lake_dir'] else []) + [
        'env', 'LEAN_PATH=' + os.pathsep.join(map(str, lean_paths)),
        'lean', f'--root={root_dir}', '-j1', f"-M{ctx['lean_mem']}", '-DElab.async=false',
    ]
    if out_olean is not None:
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        lean_cmd += ['-o', str(out_olean)]
    lean_cmd.append(str(src_path))
    cmd = [
        'systemd-run', '--user', '--scope', '--expand-environment=no',
        '-p', f"MemoryHigh={ctx['mem_high']}", '-p', f"MemoryMax={ctx['mem_max']}", '-p', f"MemorySwapMax={ctx['mem_swap']}",
    ] + (['-p', f"CPUQuota={ctx['cpu_quota']}"] if ctx.get('cpu_quota') else []) + (['nice', '-n', str(ctx['nice'])] if ctx.get('nice') is not None else []) + [
        '/usr/bin/time', '-f', '%e\t%M\t%W', '-o', str(receipt_dir / 'time'),
        'timeout', '-k', '5s', f"{ctx['time_limit_s']}s",
    ] + lean_cmd
    with (receipt_dir / 'output').open('w', encoding='utf-8') as of:
        rc = subprocess.run(cmd, cwd=ctx['lake_dir'] or root_dir, env=env, stdout=of, stderr=subprocess.STDOUT).returncode
    tfile = receipt_dir / 'time'
    stats = tfile.read_text(encoding='utf-8').strip().splitlines()[-1].split('\t') if tfile.is_file() and tfile.stat().st_size else ['0', '0', '0']
    return rc, (stats if len(stats) == 3 else ['0', '0', '0'])


def write_ledger(ctx):
    rdir = ctx['work_dir'] / 'receipts'
    rows = []
    if rdir.is_dir():
        for p in sorted(rdir.glob('*/ledger.tsv'), key=lambda q: (q.stat().st_mtime, str(q))):
            with p.open(encoding='utf-8') as f:
                for r in csv.DictReader(f, delimiter='\t'):
                    if r.get('target'):
                        rows.append([r.get(c, '') for c in LEDGER_COLS])
    out = ctx['work_dir'] / 'LEDGER.tsv'
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open('w', encoding='utf-8', newline='') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(LEDGER_COLS)
        w.writerows(rows)
    return out, len(rows)


def cmd_ledger(ctx):
    out, n = write_ledger(ctx)
    print(f'wrote {n} rows to {out}')
    return 0


def cmd_run(ctx):
    ctx['work_dir'].mkdir(parents=True, exist_ok=True)
    final_rc = 0
    try:
        cl = compute_closure(ctx)
        for root in ctx['cfg']['roots']:
            if root in cl['missing']:
                raise RuntimeError(f'root module missing: {root}')
        lean_paths, receipts, rev = build_host_paths(ctx), load_receipts(ctx), ctx['cfg']['source_revision']
        shas, chashes = compute_closure_hashes(ctx, cl)
        for mod in cl['order']:
            src_path, root_dir = cl['resolved'][mod]
            rel, sha, csha = rel_str(src_path, ctx['base']), shas[mod], chashes[mod]
            lim = ctx['module_limits'].get(mod)
            mctx = {**ctx, **{k: lim[k] for k in ('mem_high', 'mem_max', 'lean_mem')}} if lim else ctx
            st = receipt_status(receipts, rel, src_path.name, sha, csha, mctx['lean_mem'])
            if st == 'SKIP':
                print(f'SKIP\t{mod}\t{csha[:12]}', flush=True)
                continue
            if st == 'BLOCKED':
                print(f'REFUSE\t{mod}\tfailed unchanged ({csha[:12]})', file=sys.stderr, flush=True)
                final_rc = 95
                break
            if lim:
                check_evidence(mod, lim, sha, src_path)
            rdir = ctx['work_dir'] / 'receipts' / (f'{mod}_{csha[:8]}' + (f"_m{mctx['lean_mem']}" if lim else ''))
            out_olean = ctx['objects_dir'] / pathlib.Path(*mod.split('.')).with_suffix('.olean')
            try:
                rc, stats = run_scoped_lean(mctx, lean_paths, root_dir, src_path, out_olean, rdir)
                with (rdir / 'ledger.tsv').open('w', encoding='utf-8', newline='') as f:
                    w = csv.writer(f, delimiter='\t', lineterminator='\n')
                    w.writerow(LEDGER_COLS)
                    w.writerow([rel, rc, *stats, rev, sha, csha, mctx['mem_high'], mctx['mem_max'], mctx['lean_mem'], lim['evidence'] if lim else ''])
                (rdir / 'EXIT').write_text(f'{rc}\n', encoding='utf-8')
            except Exception as ex:
                (rdir / 'failure').write_text(f'{ex}\n', encoding='utf-8')
                (rdir / 'EXIT').write_text('94\n', encoding='utf-8')
                raise
            finally:
                (rdir / 'DONE').touch()
            print(f'DONE\t{mod}\texit={rc}\twall={stats[0]}s\trss={stats[1]}KiB\tswap={stats[2]}', flush=True)
            receipts.append((src_path.name, rel, rc, sha, csha, mctx['lean_mem']))
            if rc != 0:
                final_rc = rc
                break
        write_ledger(ctx)
    except Exception as ex:
        (ctx['work_dir'] / 'failure').write_text(f'{ex}\n', encoding='utf-8')
        print(f'ERROR: {ex}', file=sys.stderr)
        final_rc = 94
    finally:
        (ctx['work_dir'] / 'EXIT').write_text(f'{final_rc}\n', encoding='utf-8')
        (ctx['work_dir'] / 'DONE').touch()
    return final_rc


def parse_axioms_output(text):
    return {
        name: ([] if no_ax else [a.strip() for a in ax_str.split(',') if a.strip()])
        for name, ax_str, no_ax in AXIOM_RE.findall(text)
    }


def check_axioms(decls, found, allowlist):
    allowed = set(allowlist) - {'sorryAx'}
    recorded, violations = {}, []
    for d in decls:
        if d not in found:
            violations.append(f'missing declaration output: {d}')
            recorded[d] = {'axioms': [], 'allowlist_used': [], 'ok': False, 'verdict': 'fail', 'missing': True}
            continue
        axioms = sorted(set(found[d]))
        used = sorted(a for a in axioms if a in allowed)
        bad = sorted(a for a in axioms if a not in allowed)
        has_sorry = 'sorryAx' in axioms
        if has_sorry:
            violations.append(f'sorryAx in {d}')
        if bad:
            violations.append(f'non-allowlisted axioms in {d}: {bad}')
        ok = (not has_sorry) and (not bad)
        recorded[d] = {'axioms': axioms, 'allowlist_used': used, 'ok': ok, 'verdict': 'pass' if ok else 'fail'}
    return recorded, violations


def cmd_audit(ctx):
    audit_cfg = ctx['cfg'].get('audit')
    if not audit_cfg:
        print('ERROR: manifest has no audit section', file=sys.stderr)
        return 1
    decls = list(audit_cfg) if isinstance(audit_cfg, list) else list(audit_cfg.get('declarations', []))
    imports = list(ctx['cfg']['roots']) if isinstance(audit_cfg, list) else list(audit_cfg.get('imports', ctx['cfg']['roots']))
    allowlist = list(DEFAULT_ALLOWLIST) if isinstance(audit_cfg, list) else list(audit_cfg.get('allowlist', DEFAULT_ALLOWLIST))
    if not decls:
        print('ERROR: audit declarations list is empty', file=sys.stderr)
        return 1
    ctx['work_dir'].mkdir(parents=True, exist_ok=True)
    lean_paths = build_host_paths(ctx)
    audit_src = ctx['work_dir'] / '_lane_audit.lean'
    audit_src.write_text('\n'.join([f'import {m}' for m in imports] + [f'#print axioms {d}' for d in decls]) + '\n', encoding='utf-8')
    rdir = ctx['work_dir'] / 'receipts' / '_lane_audit'
    try:
        rc, stats = run_scoped_lean(ctx, lean_paths, ctx['work_dir'], audit_src, None, rdir)
        (rdir / 'EXIT').write_text(f'{rc}\n', encoding='utf-8')
    finally:
        (rdir / 'DONE').touch()
    out_text = (rdir / 'output').read_text(encoding='utf-8') if (rdir / 'output').is_file() else ''
    recorded, violations = check_axioms(decls, parse_axioms_output(out_text), allowlist)
    if rc != 0:
        violations.insert(0, f'audit compile failed with exit {rc}')
    report = {
        'job': ctx['cfg']['job'], 'source_revision': ctx['cfg']['source_revision'],
        'allowlist': [a for a in allowlist if a != 'sorryAx'],
        'exit': rc, 'wall_seconds': stats[0], 'peak_rss_kib': stats[1], 'swap': stats[2],
        'ok': not violations, 'declarations': recorded, 'violations': violations,
    }
    ax_file = ctx['work_dir'] / 'AXIOMS.json'
    ax_file.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    ok_count = sum(1 for v in recorded.values() if v['ok'])
    print(f"audit ok={report['ok']} declarations={ok_count}/{len(decls)} -> {ax_file}")
    for v in violations:
        print(f'VIOLATION: {v}', file=sys.stderr)
    return 0 if report['ok'] else 1


def main(argv=None):
    ap = argparse.ArgumentParser(description='Consolidated Lean lane runner')
    ap.add_argument('subcommand', choices=('plan', 'run', 'ledger', 'audit', 'closure', 'seal'))
    ap.add_argument('manifest', help='Path to JSON manifest')
    ap.add_argument('--base-dir', help='Base directory for relative manifest paths (default: cwd)')
    ap.add_argument('--work-dir', help='Override work directory for receipts, ledger, and markers')
    ap.add_argument('--objects-dir', help='Override output .olean directory')
    ap.add_argument('--paths-base', help='Base directory for relative paths_file entries (default: $HOME)')
    args = ap.parse_args(argv)
    ctx = load_manifest(args)
    return {'closure': cmd_closure, 'plan': cmd_plan, 'run': cmd_run, 'ledger': cmd_ledger, 'audit': cmd_audit, 'seal': cmd_seal}[args.subcommand](ctx)


if __name__ == '__main__':
    raise SystemExit(main())
