#!/usr/bin/env python3
"""Lane R2F, fix of round 2f (tool record, not a proof): the post-call reads of the head (cfcb11d3f2a's emission, X7
4dceeaab48e) and of the fix, both as gate (viii') account-sensitive prints them (--json), side by side: for every
(handler, account, field, reading function), the head's verdict and reasons and the fix's. A head read that is stale
(no reason on some path) must not be a direct read in the fix on that path: there the fix reads the copy that a CPI
read boundary returned (listed from the fix's own JSON, the boundaries' call sites and the accounts each copies).
The fix's direct reads of the same account and field in other functions are listed as well.
usage: r2f_sites_table.py <head.json> <fix.json>"""
import json, sys, collections

def short(h):
    return h.replace('process_pair_forest_', '').replace('_with_runtime_v1', '').replace('_v1', '')

def load(p):
    out = collections.OrderedDict()
    for v, h, acct, field, site, reasons, calls in json.load(open(p))['reads']:
        fn = site.split(' (')[-1].rstrip(')')
        key = (short(h), acct, field, fn)
        e = out.setdefault(key, {'verdict': set(), 'reasons': set(), 'sites': set()})
        e['verdict'].add(v); e['sites'].add(site.split(' (')[0])
        for part in reasons.split(' '):
            if part.startswith('(') or part.startswith('NONE'):
                e['reasons'].add(part if part.startswith('(') else 'stale')
    return out

def copies(p):
    """(handler, account, field) -> boundaries that return a copy of that field of that account"""
    out = collections.defaultdict(set)
    for h, site, call, lists in json.load(open(p)).get('calls', []):
        if not call.endswith(' copies'):
            continue
        name = call[:-len(' copies')]
        where = '%s at %s' % (name, site.split(' (')[0])
        for lst in lists:
            for a in (lst if isinstance(lst, list) else [lst]):
                if isinstance(a, str) and a.startswith('owner of '):
                    out[(short(h), 'accounts[%s]' % a[len('owner of '):], 'owner')].add(where + ' (owner element)')
                else:
                    for f in ('owner', 'lamports', 'data'):
                        out[(short(h), 'accounts[%s]' % a, f)].add(where)
    return out

def fmt(e):
    return '%s %s' % ('/'.join(sorted(e['verdict'])), ' '.join(sorted(e['reasons'])))

head, fix, cp = load(sys.argv[1]), load(sys.argv[2]), copies(sys.argv[2])
fix_by_field = collections.defaultdict(list)
for k, e in fix.items():
    fix_by_field[k[:3]].append((k[3], e))
print('handler\taccount\tfield\treading function\thead: verdict, reasons\tfix')
stale_left = no_source = 0
for key in list(head) + [k for k in fix if k not in head]:
    h, f = head.get(key), fix.get(key)
    hs = fmt(h) if h else '-'
    parts = []
    if f:
        parts.append('direct read here: ' + fmt(f))
        if 'FAIL' in f['verdict']:
            stale_left += 1
    if h and 'FAIL' in h['verdict']:
        src = sorted(cp.get(key[:3], ()))
        if src:
            parts.append('where the head\'s read was stale: the copy from ' + ', '.join(src))
        else:
            no_source += 1
            parts.append('where the head\'s read was stale: NO COPY of this field in this handler')
    if not f:
        others = [(fn, e) for fn, e in fix_by_field.get(key[:3], []) if fn != key[3]]
        if others:
            parts.append('other direct reads after a call: ' + '; '.join('%s: %s' % (fn, fmt(e)) for fn, e in others))
        elif not (h and 'FAIL' in h['verdict']):
            parts.append('no direct read after a call')
    print('\t'.join(list(key) + [hs, ' | '.join(parts)]))
print('head rows %d (stale on some path %d); fix rows %d (stale %d); head stale rows without a copy in the fix %d'
      % (len(head), sum(1 for e in head.values() if 'FAIL' in e['verdict']), len(fix), stale_left, no_source))
sys.exit(1 if stale_left or no_source else 0)
