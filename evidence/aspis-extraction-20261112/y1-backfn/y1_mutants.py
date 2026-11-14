#!/usr/bin/env python3
"""Y1: Lean-level planted violations for gate (ix). Each mutant is a copy of one control emission of y1_plant.sh
(crate form) with one text edit that drops a give-back the control keeps; the gate must fire on every mutant with
the rule given, and stay quiet on the unedited controls. The edits are exact string replacements that must apply
once. The mutants are not compiled. A tool record; nothing here is a proof.
usage: y1_mutants.py <plant run dir> <libtypes.tsv> <out dir>"""
import importlib.util, shutil, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('gate', HERE / 'fv_emit_gate_backfn.py')
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)

MUTANTS = [
    ('M1', 'c3_subslice_copy', 'A', 'backward function of index_mut bound to _, the stale array returned',
     [('let (s, index_mut_back) ←', 'let (s, _) ←'), ('ok (index_mut_back s2)', 'ok a')]),
    ('M2', 'c1_fwd_iter_mut', 'A', 'IterMut.next backward function not applied on the `some` path; the iterator '
     'state goes on (the reversed-iterator failure, well typed)',
     [('fun im => let im1 := next_back im (some 401#u32)\n                back im1))', 'fun im => back im))')]),
    ('M3', 'c9_use_returned_borrow', 'A', 'the backward function of a returned borrow bound to _, the stale array '
     'returned', [('let (_, c8_returned_borrow_back) ← c8_returned_borrow a\n  ok (c8_returned_borrow_back 409#u32)',
                   'let (_, _) ← c8_returned_borrow a\n  ok a')]),
    ('M4', 'c4_field_helper', 'B', 'updated value of a &mut field argument dropped, the stale struct returned '
     '(projection: the target is s.inner, its root s is live)',
     [('let t ← set_a s.inner 404#u32\n  ok { s with inner := t }', 'let _ ← set_a s.inner 404#u32\n  ok s')]),
    ('M5', 'c7_field_iter_mut', 'B', 'updated iterator of the loop dropped, the stale iterator given back',
     [('let back ← c7_field_iter_mut_loop iter (fun im => im)\n  let s2 := iter_mut_back back',
       'let _ ← c7_field_iter_mut_loop iter (fun im => im)\n  let s2 := iter_mut_back iter')]),
    ('M6', 'c7_field_iter_mut', 'A', 'result of applying a backward function (the rebuilt array) dropped, the '
     'stale field kept', [('let a := to_slice_mut_back s2\n  ok { n := 1#u32, inner := { s.inner with arr := a } }',
                           'let a := to_slice_mut_back s2\n  ok { n := 1#u32, inner := s.inner }')]),
    ('M7', 'c1_fwd_iter_mut', 'A', 'the loop body does not apply its backward-function parameter on the `none` path',
     [('| none => ok (done (let im := next_back iter1 none\n                      back im))',
       '| none => ok (done (next_back iter1 none))')]),
    ('M8', 'c3_subslice_copy', 'U', 'a component of a call with no known type bound to _',
     [('let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1',
       'let (s2, _) ← y1_unknown.copy_from_slice core.marker.CopyU8 s s1')]),
]


class A:
    pass


def run_gate(raw_dir, funs, lib, llbc=None):
    a = A()
    a.funs = str(funs)
    a.funs_external = [str(raw_dir / 'FunsExternal_Template.lean')] if (raw_dir / 'FunsExternal_Template.lean').exists() else []
    a.types = [str(raw_dir / 'Types.lean')] if (raw_dir / 'Types.lean').exists() else []
    a.types_external = [str(raw_dir / 'TypesExternal_Template.lean')] if (raw_dir / 'TypesExternal_Template.lean').exists() else []
    a.lib_types = lib
    a.llbc = llbc
    env = gate.Env(a)
    R = gate.analyse(env, a.funs)
    R['llbc'] = ('%d; %d' % (env.llbc_stats.get('Lean declarations matched to their LLBC function', 0), len(env.llbc_report))
                 if env.llbc is not None else 'no LLBC')
    return R


def main():
    run, lib, out = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
    out.mkdir(parents=True, exist_ok=True)
    print('mutant\tbase control\texpected rule\tedit applied\tgate hits (rule:function:line)\tresult\tdescription\t'
          'LLBC (matched; disagreements)')
    for mid, base, rule, desc, edits in MUTANTS:
        raw = run / 'crate' / base / 'raw' / 'Y1P'
        text = (raw / 'Funs.lean').read_text()
        ok = True
        for old, new in edits:
            if text.count(old) != 1:
                ok = False
                break
            text = text.replace(old, new)
        d = out / mid
        if d.exists():
            shutil.rmtree(d)
        d.mkdir(parents=True)
        for f in raw.iterdir():
            if f.name != 'Funs.lean':
                shutil.copy(f, d / f.name)
        (d / 'Funs.lean').write_text(text)
        if not ok:
            print('%s\t%s\t%s\tNO\t-\tEDIT DID NOT APPLY\t%s' % (mid, base, rule, desc))
            continue
        llbc = run / 'crate' / base / 'out.llbc'
        R = run_gate(d, d / 'Funs.lean', lib, str(llbc) if llbc.exists() else None)
        hits = ['%s:%s:%s' % (h[0], h[1], h[2]) for h in R['hits']]
        fired = any(h[0] == rule for h in R['hits'])
        clean = not R['parse_fail'] and not R['unresolved']
        print('%s\t%s\t%s\tyes\t%s\t%s\t%s\t%s' % (mid, base, rule, ' '.join(hits) or '-',
                                                  ('FIRES' if fired else 'MISSED') + ('' if clean else ' (parse self-check failed)'),
                                                  desc, R['llbc']))
        with open(d / 'gate-hits.tsv', 'w') as f:
            for h in R['hits']:
                f.write('\t'.join(str(x) for x in h) + '\n')


if __name__ == '__main__':
    main()
