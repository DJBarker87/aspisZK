#!/usr/bin/env python3
"""Y1: run gate (ix) (fv_emit_gate_backfn.py, imported unchanged) on every planted emission of y1_plant.sh and print
one table row per planted function and form. A tool record; nothing here is a proof.

usage: y1_plant_table.py <plant run dir (holds exits.tsv, crate/, dep/)> <libtypes.tsv> <out dir>
Columns: form, function, class (p = expected loss, x/s = further shapes, c = control), aeneas exit, planted
constant(s) present in the emitted Lean (a kept write leaves its constant), gate hits A/B/U, listed C/D, gate.
The per-emission gate outputs go to <out dir>/<form>-<function>.{hits,excused,listed}.tsv and .summary.txt."""
import importlib.util, os, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('gate', HERE / 'fv_emit_gate_backfn.py')
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)

CONST = {  # the constant each planted write stores (the source of y1_plant/lib/src/lib.rs)
    'p1_iter_mut_rev': ['101'], 'p1b_iter_mut_rev_array': ['111'], 'p2_into_iter_rev': ['102'],
    'p3_helper_rev': ['103'], 'p4_split': ['104'], 'p4b_split': ['114'], 'p5_refcell_replace': ['105'],
    'p6_cell_set': ['106'], 'p7_box_mut': ['107'], 'p7b_box_set': ['117'], 'p7c_box_slice': ['127'],
    'p7d_box_ref': ['137'], 'p7e_field_box_mut': ['107'], 'p7f_field_box_set': ['157'], 'p7g_vec_box': ['167'],
    'p7h_box_read': ['177'], 'x3_next_back': ['203'], 'x4_rchunks_mut': ['204'], 'x7_chunks_mut_rev': ['207'],
    's1_refcell_borrow_mut': ['301'], 's3_refcell_replace_with': ['303'], 's4_refcell_swap': [],
    's5_refcell_take': [], 's7_cell_replace': ['307'], 's8_cell_swap': [], 's9_cell_take': [],
    's10_unsafecell_get': ['310'], 's11_ptr_write': ['311'], 's12_ptr_method_write': ['312'], 's13_ptr_copy': [],
    'c1_fwd_iter_mut': ['401'], 'c2_index_mut': ['402'], 'c3_subslice_copy': [], 'c4_field_helper': ['404'],
    'c5_chunks_mut_fwd': ['405'], 'c6_dead_local': ['406'], 'c7_field_iter_mut': ['407'],
    'c9_use_returned_borrow': ['409'], 'm1_nth_back': ['501'], 'm2_rposition': ['502'], 'm3_find': ['503'],
    'm4_position': ['504'], 'm5_for_each': ['505'], 'm6_rfold': ['506'], 'm7_last': ['507'], 'm8_generic_fwd': ['508']}


class A:
    pass


def main():
    run, lib, out = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
    out.mkdir(parents=True, exist_ok=True)
    rows = [l.split('\t') for l in (run / 'exits.tsv').read_text().splitlines()[1:]]
    print('form\tfunction\tclass\taeneas exit\tconstant in Lean\tA\tB\tU\tC\tD\tgate (A/B/U)\tlisted (C/D)\tparse\t'
          'LLBC (declarations matched; LLBC/Lean disagreements)')
    for form, fn, crc, arc, nerr, fs in rows:
        raw = run / form / fn / 'raw' / 'Y1P'
        cls = fn[0]
        if not (raw / 'Funs.lean').exists():
            print('%s\t%s\t%s\t%s\t-\t-\t-\t-\t-\t-\tno emission (rejected by the translator)\t-\t-' % (form, fn, cls, arc))
            continue
        a = A()
        a.funs = str(raw / 'Funs.lean')
        a.funs_external = [str(raw / 'FunsExternal_Template.lean')] if (raw / 'FunsExternal_Template.lean').exists() else []
        a.types = [str(raw / 'Types.lean')] if (raw / 'Types.lean').exists() else []
        a.types_external = [str(raw / 'TypesExternal_Template.lean')] if (raw / 'TypesExternal_Template.lean').exists() else []
        a.lib_types = lib
        a.llbc = str(run / form / fn / 'out.llbc') if (run / form / fn / 'out.llbc').exists() else None
        env = gate.Env(a)
        R = gate.analyse(env, a.funs)
        text = (raw / 'Funs.lean').read_text()
        consts = CONST.get(fn, [])
        present = ','.join(c + (':yes' if re.search(r'\b%s#u32\b' % c, text) else ':no') for c in consts) or 'n/a'
        n = {r: sum(1 for h in R['hits'] if h[0] == r) for r in 'ABU'}
        m = {r: sum(1 for h in R['listed'] if h[0] == r) for r in 'CD'}
        parse = 'ok' if not R['parse_fail'] and not R['unresolved'] else 'FAILED %d/%d' % (len(R['parse_fail']), len(R['unresolved']))
        fires = 'FIRES' if sum(n.values()) else 'quiet'
        listed = 'LISTED' if sum(m.values()) else '-'
        llb = ('%d; %d' % (env.llbc_stats.get('Lean declarations matched to their LLBC function', 0), len(env.llbc_report))
               if env.llbc is not None else 'no LLBC')
        print('%s\t%s\t%s\t%s\t%s\t%d\t%d\t%d\t%d\t%d\t%s\t%s\t%s\t%s' % (form, fn, cls, arc, present, n['A'], n['B'], n['U'],
                                                                       m['C'], m['D'], fires, listed, parse, llb))
        with open(str(out / ('%s-%s' % (form, fn))) + '.llbc.tsv', 'w') as f:
            for r in env.llbc_report:
                f.write('\t'.join(str(x) for x in r) + '\n')
        stem = out / ('%s-%s' % (form, fn))
        with open(str(stem) + '.hits.tsv', 'w') as f:
            for h in R['hits']:
                f.write('\t'.join(str(x) for x in h) + '\n')
        with open(str(stem) + '.excused.tsv', 'w') as f:
            for h in R['excused']:
                f.write('\t'.join(str(x) for x in h) + '\n')
        with open(str(stem) + '.listed.tsv', 'w') as f:
            for h in R['listed']:
                f.write('\t'.join(str(x) for x in h) + '\n')
        with open(str(stem) + '.parse.txt', 'w') as f:
            for p in R['parse_fail']:
                f.write('PARSE %s\n' % (p,))
            for u in R['unresolved']:
                f.write('UNRESOLVED %s\n' % (u,))
            for e in env.parse_errors:
                f.write('TYPE %s\n' % e)


if __name__ == '__main__':
    main()
