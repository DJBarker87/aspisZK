#!/usr/bin/env python3
"""Generate, per environment, the axiom-audit + binder-probe manifest and the probe module
for the 40 rows of build/proofs/selection/HEADLINES.tsv (gm-pinrep Part 3).
Output goes to tools/pinrep/audit/<env>/ ; the probe source to tools/pinrep/probes/."""
import csv, json, pathlib, sys
rows = list(csv.DictReader(open('build/proofs/selection/HEADLINES.tsv', encoding='utf-8'), delimiter='\t'))
rev = sys.argv[1]
for env in ('default', 'quick'):
    hs = [r for r in rows if r['environment'] == env]
    mods = sorted({r['module'] for r in hs})
    decls = [r['theorem'] for r in hs]
    probe = 'PinrepBinderProbe' + env.capitalize()
    lines = ['import Lean'] + [f'import {m}' for m in mods] + [
        'open Lean Meta Elab Command', '',
        'run_cmd liftTermElabM do',
        '  let names : List Name := [' + ', '.join('`' + d for d in decls) + ']',
        '  for n in names do',
        '    let ci ← getConstInfo n',
        '    forallTelescope ci.type fun xs _ => do',
        '      let mut props : Array String := #[]',
        '      let mut data : Array String := #[]',
        '      let mut total : Nat := 0',
        '      for x in xs do',
        '        let d ← x.fvarId!.getDecl',
        '        if d.binderInfo.isExplicit then',
        '          total := total + 1',
        '          if ← isProp d.type then props := props.push d.userName.toString else data := data.push d.userName.toString',
        '      logInfo m!"PROBE {n} explicit={total} prop={props.size} props={String.intercalate "," props.toList} data={String.intercalate "," data.toList}"',
    ]
    pathlib.Path(f'tools/pinrep/probes/{probe}.lean').write_text('\n'.join(lines) + '\n', encoding='utf-8')
    cfg = {
        'job': f'pinrep-audit-{env}', 'format': 'pin3', 'source_revision': rev, 'source_root': '.',
        'search': ['tools/pinrep/probes'], 'roots': [probe],
        'paths_file': f'tools/pinrep/{env}_paths.txt', 'admission': 'streamb-slots/turn.sh',
        'toolchain': 'leanprover/lean4:v4.36.0-rc2', 'memory_high': '6G', 'memory_max': '8G',
        'memory_swap_max': '0', 'lean_mem_mb': 7000, 'time_limit_s': 600, 'disk_floor_gib': 66,
        'work_dir': f'project-offloads/codex-pv-pinrep-audit-{env}-20261207',
        'objects_dir': f'project-offloads/codex-pv-pinrep-audit-{env}-20261207/objects',
        'receipts': [],
        'audit': {'imports': mods, 'declarations': decls, 'allowlist': ['propext', 'Classical.choice', 'Quot.sound']},
    }
    pathlib.Path(f'tools/pinrep/audit_manifest_{env}.json').write_text(json.dumps(cfg, indent=2) + '\n', encoding='utf-8')
    print(env, len(decls), 'headlines', len(mods), 'modules')
