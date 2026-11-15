#!/usr/bin/env python3
"""Y3 gate (v), sequence form: read before write, and the per-handler write order against the frozen program.
A tool record, not a proof.

(b) Read before write: X7's check (b), unchanged (the function `analyse` below is copied verbatim from
    fv_emit_gate_writeorder.py, which has no import guard). Flags must be listed in the config's `examined_flags`.
(c) Write order, per handler and per path (replaces X7's (c), which compared the argument text of the boundary calls
    of each definition with the text of an earlier emission, X2c run c9):
    c1  For each handler of the reference (y3_frozen_writes.py, derived from the frozen source only), the emitted
        handler root is executed symbolically (fv_emit_writeseq.py, through every writing definition it reaches).
        Every path that may complete (outcome not an error) must carry one page-mode label of the reference (or
        none, for a single-path handler), and the set of (label, sequence of (account, range)) over those paths
        must equal the reference's set of (label, normalised frozen sequence). A completing path with no write, an
        extra or missing write, another account or range, or another order fails.
    c2  Every path that ends in an error after a write must have written a prefix of the reference sequence of its
        label (the instruction fails; the runtime discards its writes). Reported with the count.
    c3  The entry (the reference's `entry`; the emitted definition of that name): the same comparison from the program
        entry, against the union of the handlers' reference sets, plus the empty sequence where the reference lists
        reachable routes without writes (no path runs the writes of two handlers, or a write outside them).
    A write is a byte range of an account's data (boundary form D; form Z as [0, len)) or its lamports (form L); the
    form of each boundary comes from the arity of its bodiless declaration (fv_emit_writeseq.py).
    c4  Every definition of the emission that may write is either inlined on some handler run, or reaches a write
        only through calls of handler roots (the dispatch and the entry). Nothing else may call the boundary.
    c5  Cross-program calls are path steps (y3 follow-up): a creation (System calls on one new account inside one
        call-making definition) is one CREATE step, and the set of its realised call runs (create_account; transfer,
        allocate, assign; allocate, assign) must equal the frozen wrapper's; any other call is one CALL step (program,
        first data byte, writable accounts). c1 to c3 compare these steps in order with the data writes.
usage: fv_emit_gate_writeorder_seq.py <program config.json> <raw dir> <reference.json>  (report; gate line last)
"""
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fv_emit_lean import blocks  # noqa: E402
from fv_emit_writeseq import Engine, run_root, Unsupported, short, wkey  # noqa: E402

NAME = re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+')


# ---- verbatim from fv_emit_gate_writeorder.py (X7), lines 22-60
def analyse(raw, bnd, reads):
    bl = [b for b in blocks(Path(raw) / 'Funs.lean') if b['kind'] in ('def', 'theorem', 'abbrev')]
    names = {b['lean'] for b in bl}
    calls = {}
    for b in bl:
        seq = []
        for m in NAME.finditer(b['text']):
            c = m.group(0)
            if c != b['lean'] and (c in names or c in bnd or c in reads):
                seq.append((m.start(), c))
        calls[b['lean']] = seq
    reading, writing = set(reads), set(bnd)
    changed = True
    while changed:
        changed = False
        for n, seq in calls.items():
            cs = {c for _, c in seq}
            if n not in reading and cs & reading: reading.add(n); changed = True
            if n not in writing and cs & writing: writing.add(n); changed = True
    flags = {}
    for n, seq in calls.items():
        fw = next((p for p, c in seq if c in writing), None)
        if fw is None: continue
        later = sorted({c for p, c in seq if p > fw and c in reading})
        if later: flags[n] = later
    order = {}
    for b in bl:
        L = b['text'].split('\n')
        hits = []
        for k, l in enumerate(L):
            for nme in sorted(bnd, key=len, reverse=True):
                if re.search(r'(?<![\w.])' + re.escape(nme) + r'(?![\w])', l):
                    arg = ' '.join(x.strip() for x in L[k:k + 4])
                    arg = arg[arg.index(nme):]
                    m = re.match(re.escape(nme) + r'((?:\s+(?:[A-Za-z0-9_#.]+|\([^()]*\)))*)', arg)
                    hits.append('%s%s' % (nme, m.group(1) if m else ''))
                    break
        if hits: order[b['lean']] = (b['decl'], hits)
    return writing - set(bnd), flags, order
# ---- end of the verbatim copy


def seqkey(writes):
    return tuple(wkey(w) for w in writes)


def label_of(path, labels):
    got = sorted(set(path["constructors"]) & labels)
    return got


def prefix_ok(lab, seq, F):
    """an error exit's steps: a prefix of a reference sequence of its label; with no label (the path ended before the
    page mode was taken), for every label a prefix of a reference sequence of that label"""
    labels = {fl for fl, _ in F}
    if lab or labels == {""}:
        return any(lab == fl and fs[:len(seq)] == seq for fl, fs in F)
    # no label yet: for every label, a prefix of some reference sequence of that label
    return bool(F) and all(any(fl == L and fs[:len(seq)] == seq for fl, fs in F) for L in labels)


def main():
    cfg = json.loads(Path(sys.argv[1]).read_text())
    raw = Path(sys.argv[2])
    ref = json.loads(Path(sys.argv[3]).read_text())
    bnd, reads = set(cfg['write_boundaries']), set(cfg['read_externals'])
    ok = True
    # ---------------- (b)
    w, flags, order = analyse(raw, bnd, reads)
    ex = cfg.get('examined_flags', {})
    print('== (b) read before write: %d definitions write (directly or through calls)' % len(w))
    for n in sorted(w):
        print('   writes: %s' % n)
    for n, later in sorted(flags.items()):
        v = ('examined: ' + ex[n]) if n in ex else 'NOT EXAMINED'
        print('  FLAG %s: reading call(s) %s after its first writing call; %s' % (n, later, v))
        ok &= n in ex
    print('  flags %d' % len(flags))
    print('  (for the record, not compared: the boundary calls of each definition in text order)')
    for n in sorted(order):
        print('    %s (Funs.lean line %d): %d call(s)' % (n, order[n][0], len(order[n][1])))
    # ---------------- (c)
    files = [str(raw / 'Funs.lean')] + ([str(raw / 'FunsExternal_Template.lean')]
                                        if (raw / 'FunsExternal_Template.lean').exists() else [])
    eng = Engine(files, str(raw / 'Types.lean'), sorted(bnd))
    eng.no_force = {p for h in ref['handlers'] for p in h.get('opaque_producers', [])}
    print('== (c) write order per handler and path, against the frozen reference')
    print('  reference: %s (source %s); kept opaque as in the reference: %s' % (
        sys.argv[3], ref.get('source'), ", ".join(sorted(eng.no_force)) or "none"))
    union, union_labels, roots, per_handler, ref_runs = set(), set(), [], [], {}
    for h in ref['handlers']:
        cands = [n for n in eng.trees if n.split('.')[-1] == h['root']]
        if len(cands) != 1:
            print('  FAIL %s %s: %d emitted definitions of that name' % (h['tag'], h['root'], len(cands)))
            ok = False
            continue
        root = cands[0]
        roots.append(root)
        if 'keys' in h:      # the compact form: a table of steps and one index list per path
            F = {(p['label'], tuple(h['keys'][i] for i in p['seq'])) for p in h['paths']}
        else:
            F = {(p['label'], tuple(wkey(x) for x in p['normalised'])) for p in h['paths']}
        ref_runs.update(h.get('create_runs', {}))
        labels = {p['label'] for p in h['paths'] if p['label']}
        union |= F
        per_handler.append(F)
        union_labels |= labels
        try:
            paths = run_root(eng, root)
        except Unsupported as e:
            print('  FAIL %s %s: the emission could not be followed: %s' % (h['tag'], root, e))
            ok = False
            continue
        E, errs, bad = set(), {}, []
        for p in paths:
            lab = label_of(p, labels)
            if len(lab) > 1 or (labels and not lab and p['writes'] and p['outcome'] not in ('err', 'fail')):
                bad.append('path with labels %s: %s' % (lab, "; ".join(seqkey(p['writes']))))
                continue
            key = (lab[0] if lab else '', seqkey(p['writes']))
            if any('OTHER[' in s or '..)' in s or '?' in s for s in key[1]):
                bad.append('unresolved account, range or call: %s' % "; ".join(key[1]))
            if p['outcome'] in ('err', 'fail'):
                errs.setdefault(key, 0)
                errs[key] += 1
            else:
                E.add(key)
        same = E == F
        ok &= same and not bad
        print('  %s %s (emitted %s): %d paths; completing: emission %d, reference %d, in both %d' % (
            h['tag'], h['root'], root, len(paths), len(E), len(F), len(E & F)))
        shown = 0
        for lab, seq in sorted(F | E):
            both = (lab, seq) in E and (lab, seq) in F
            if both and len(F | E) > 24:
                continue
            mark = 'both' if both else ('FROZEN ONLY' if (lab, seq) in F else 'EMISSION ONLY')
            shown += 1
            if shown > 40:
                print('    ... (%d more differences)' % (len(F ^ E) - 40))
                break
            print('    %-14s %-16s %s' % (mark, lab or '-', "; ".join(seq) if seq else '(no step)'))
        print('    c1 completing paths against the reference: %s' % ('same' if same else 'DIFFER'))
        nerr, nexits, nbad = 0, 0, 0
        for (lab, seq), cnt in sorted(errs.items()):
            if not seq:
                continue
            nerr += cnt
            nexits += 1
            pref = prefix_ok(lab, seq, F)
            ok &= pref
            nbad += not pref
            if len(errs) > 40 and pref:
                continue
            print('    c2 error exit after %d step(s), x%d, label %s: %s' % (
                len(seq), cnt, lab or ('(none: before the page mode is taken)' if labels else '-'),
                'prefix of the reference' + ('' if lab or not labels else ' of every label') if pref else
                'NOT A PREFIX: ' + "; ".join(seq)))
        if not nerr:
            print('    c2 no error exit after a step')
        else:
            print('    c2 %d error exits after a step (%d distinct sequences): %d not a prefix of the reference' % (
                nerr, nexits, nbad))
        for b in bad:
            print('    FAIL %s' % b)
    if ref.get('entry_paths_without_writes'):
        # reachable entry routes of the frozen program that write nothing (derived in the reference)
        union.add(('', ()))
    entry = ref.get('entry') or cfg.get('entry_root', 'processor.process_instruction')
    ents = [n for n in eng.trees if n == entry or n.split('.')[-1] == entry]
    entry = ents[0] if len(ents) == 1 else entry
    if entry in eng.trees:
        try:
            paths = run_root(eng, entry)
            E, bad = set(), []
            for p in paths:
                lab = label_of(p, union_labels)
                if len(lab) > 1:
                    bad.append("; ".join(seqkey(p['writes'])))
                    continue
                key = (lab[0] if lab else '', seqkey(p['writes']))
                if p['outcome'] not in ('err', 'fail'):
                    E.add(key)
                elif key[1] and not any(prefix_ok(key[0], key[1], {x for x in Fh if not key[0] or x[0] == key[0]})
                                        for Fh in per_handler):
                    bad.append('error exit not a prefix: ' + "; ".join(key[1]))
            same = E == union and not bad
            ok &= same
            print('  c3 entry %s: %d paths; completing sequences %s the union of the handlers\' references%s' % (
                entry, len(paths), 'equal' if E == union else 'DIFFER from', '' if not bad else '; ' + str(bad)))
            for k in sorted(E ^ union):
                print('    %s %s %s' % ('EMISSION ONLY' if k in E else 'FROZEN ONLY', k[0] or '-', "; ".join(k[1])))
        except Unsupported as e:
            print('  FAIL c3 entry %s could not be followed: %s' % (entry, e))
            ok = False
    else:
        print('  FAIL c3: entry %s not found' % entry)
        ok = False
    # c5: the realised call runs of every creation, against the frozen wrappers' alternatives
    em_runs = {k: sorted(" ; ".join(r) for r in v) for k, v in eng.runs.items()}
    for k in sorted(set(ref_runs) | set(em_runs)):
        a, b = sorted(ref_runs.get(k, [])), em_runs.get(k, [])
        okr = a == b
        ok &= okr
        print('  c5 %s: %s' % (k, 'same alternatives (%d): %s' % (len(a), " | ".join(a)) if okr else
                               'DIFFER: reference %s, emission %s' % (a, b)))
    for k in sorted(eng.err_runs):
        bad_err = [" ; ".join(r) for r in eng.err_runs[k]
                   if not any(x.split(" ; ")[:len(r)] == list(r) for x in ref_runs.get(k, []))]
        ok &= not bad_err
        print('  c5 %s, calls that ended in an error: %d run(s), %s' % (
            k, len(eng.err_runs[k]), 'each a prefix of a reference alternative' if not bad_err else 'NOT PREFIXES: %s'
            % bad_err))
    print('  paths removed by forcing (no result of the forced definition consistent with the path): %d' % len(
        eng.dropped))
    for d in sorted(set(eng.dropped)):
        print('    %s (x%d)' % (d, eng.dropped.count(d)))
    # c4: every writing definition is inlined on a handler run, or writes only through handler roots
    others = sorted(eng.may_write - eng.visited)
    print('  c4 writing definitions: %d; inlined on handler runs: %d' % (len(eng.may_write),
                                                                         len(eng.may_write & eng.visited)))
    handler_set = set(roots)
    for n in others:
        body = " ".join(eng.items[n].body_lines)
        direct = sorted(b for b in bnd if re.search(r'(?<![\w.])' + re.escape(b) + r'(?![\w])', body))
        callees = sorted(c for c in set(re.findall(r"[A-Za-z_][A-Za-z0-9_'!?.]*", body))
                         if c in eng.may_write and c != n)
        through = all(c in handler_set or c in others for c in callees) and not direct
        ok &= through
        print('    %s: %s' % (n, 'writes only through %s' % ", ".join(callees) if through else
                              'NOT ON A HANDLER RUN (direct boundary calls %s, writing callees %s)' % (direct, callees)))
    print('gate (v) read before write and write order (sequence form, frozen reference): %s' % (
        'pass' if ok else 'FAIL'))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
