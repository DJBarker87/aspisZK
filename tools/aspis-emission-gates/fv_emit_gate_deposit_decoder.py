#!/usr/bin/env python3
"""Gate (x), deposit lane decoder (round 2g): in the emitted Pool (`Funs.lean`, raw Aeneas output), the deposit appends
the pair leaf only to a lane that the validating lane decoder returned.

Round 2g removed the deposit's second validation of the lane tree; the one check of the stored root against the stored
frontier (check A) is now made only by the lane decoder the deposit uses. On the emission this gate checks:

  1. `pair_forest.load_deposit_inputs_v1` binds the result of `pair_forest.decode_deposit_lane_box_v1`, matches its
     `Continue` value V, and passes V, not rebound in between, as the first argument of
     `pair_forest.prepare_deposit_append_v1` inside that branch;
  2. `pair_forest.decode_deposit_lane_box_v1` calls `pair_forest.decode_lane_account` and no other definition whose last
     name component contains `decode` (a non-validating decoder such as
     `pair_forest.decode_lane_account_from_program_invariant_v1` fails this);
  3. `pair_forest.decode_lane_account` calls
     `aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1` with the table bound from
     `empty_roots.POOL_V1_PAIR_EMPTY_ROOTS`;
  4. `decode_pool_v1_pair_forest_lane_state_v1` reaches
     `aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots` through calls;
  5. `pair_forest.prepare_deposit_append_v1` calls
     `aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots` on
     `<first parameter>.tree` with the table bound from `empty_roots.POOL_V1_PAIR_EMPTY_ROOTS`;
  6. the only caller of `append_one_to_validated_with_empty_roots` is `prepare_deposit_append_v1`, and the only caller
     of `prepare_deposit_append_v1` is `load_deposit_inputs_v1`.

With --self-test the gate must pass on the given file and fail on each of four text plants of it: the box decoder
calling the non-validating decoder, the lane decoder passing another table, a second caller of the unvalidated append,
and the loader passing a value other than the decoded lane. A tool check of the emitted text; nothing here is a proof.

usage: fv_emit_gate_deposit_decoder.py <Funs.lean> [--self-test]    (exit 0 pass, 1 fail, 2 input error)
"""
import re
import sys

LOAD = 'pair_forest.load_deposit_inputs_v1'
BOX = 'pair_forest.decode_deposit_lane_box_v1'
LANE = 'pair_forest.decode_lane_account'
NONVALIDATING = 'pair_forest.decode_lane_account_from_program_invariant_v1'
STATE = 'aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1'
VALIDATE = 'aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots'
PREPARE = 'pair_forest.prepare_deposit_append_v1'
APPEND = 'aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots'
TABLE = 'empty_roots.POOL_V1_PAIR_EMPTY_ROOTS'
NAME = r"[A-Za-z_][\w.']*"


def parse(text):
    """name -> (parameter text, body text after ':='). Every declaration of the file starts with a '/--' comment."""
    defs = {}
    for chunk in re.split(r'(?m)^/--', text)[1:]:
        m = re.search(r'(?m)^(?:[a-z]+ )*def[ \t]*\n?[ \t]*(' + NAME + ')', chunk)
        if not m:
            continue
        rest = chunk[m.end():]
        k = rest.find(':=')
        if k >= 0:
            defs[m.group(1)] = (rest[:k], rest[k + 2:])
    return defs


def table_sites(body, call_re):
    """For each call matched by call_re (group 1: the table argument), whether the nearest earlier binding of that
    argument in the body is `let <arg> ← empty_roots.POOL_V1_PAIR_EMPTY_ROOTS`."""
    out = []
    for c in re.finditer(call_re, body):
        arg = c.group(1)
        binds = list(re.finditer(r'\blet ' + re.escape(arg) + r' ← (' + NAME + ')', body[:c.start()]))
        out.append(bool(binds) and binds[-1].group(1) == TABLE)
    return out


def gate(text, quiet=False):
    defs = parse(text)
    names = set(defs)
    graph = {n: {t for t in re.findall(NAME, b) if t in names} - {n} for n, (_, b) in defs.items()}
    fails = []

    def need(cond, what):
        if not quiet:
            print('  %s %s' % ('ok  ' if cond else 'FAIL', what))
        if not cond:
            fails.append(what)

    for n in (LOAD, BOX, LANE, STATE, PREPARE, APPEND, VALIDATE):
        need(n in defs, 'definition present: %s' % n)
    if fails:
        return fails, len(defs)

    # 1. the loader passes the decoded lane to the append preparation
    body = defs[LOAD][1]
    v = None
    m = re.search(r'let (\w+) ←\s+' + re.escape(BOX) + r'\b', body)
    if m:
        m2 = re.search(r'let (\w+) ← core\.result\.Result\.Insts\.CoreOpsTry\.branch ' + re.escape(m.group(1)) + r'\b',
                       body[m.end():])
        if m2:
            tail = body[m.end() + m2.end():]
            m3 = re.search(r'match ' + re.escape(m2.group(1)) + r' with\s*\|\s*core\.ops\.control_flow\.ControlFlow\.Continue (\w+) =>', tail)
            if m3:
                v = m3.group(1)
                after = tail[m3.end():]
                p = re.search(re.escape(PREPARE) + r'\s+(\w+)\b', after)
                need(p is not None and p.group(1) == v,
                     '1. %s passes the Continue value %s of %s as the first argument of %s' % (LOAD, v, BOX, PREPARE))
                if p is not None:
                    between = after[:p.start()]
                    rebind = re.search(r'\blet\s+\(?[^←\n]*\b' + re.escape(v) + r'\b[^←\n]*?(←|:=)|Continue\s+' + re.escape(v)
                                       + r'\b|\b(Ok|Err|some)\s+' + re.escape(v) + r'\s*=>', between)
                    need(rebind is None, '1. %s is not rebound between the decode and the append' % v)
    if v is None:
        need(False, '1. %s binds the result of %s and matches its Continue value' % (LOAD, BOX))

    # 2. the box decoder uses the validating lane decoder and no other decoder
    need(LANE in graph[BOX], '2. %s calls %s' % (BOX, LANE))
    others = sorted(c for c in graph[BOX] if 'decode' in c.rsplit('.', 1)[-1] and c != LANE)
    need(not others, '2. %s calls no other decoder (found: %s)' % (BOX, ', '.join(others) or 'none'))

    # 3. the lane decoder passes the pair table to the statement decoder, at every call site
    lb = defs[LANE][1]
    need(STATE in graph[LANE], '3. %s calls %s' % (LANE, STATE))
    sites = table_sites(lb, re.escape(STATE) + r'\s+\w+\s+(\w+)\b')
    need(bool(sites) and all(sites), '3. %s passes %s to %s at each of its %d call site(s)' % (LANE, TABLE, STATE, len(sites)))

    # 4. the statement decoder reaches the validation
    seen, todo = set(), [STATE]
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(graph.get(n, ()))
    need(VALIDATE in seen, '4. %s reaches %s' % (STATE, VALIDATE))

    # 5. the preparation appends to <first parameter>.tree with the pair table
    params, pb = defs[PREPARE]
    mp = re.search(r'\(\s*(\w+)\s*:', params)
    first = mp.group(1) if mp else None
    uses = list(re.finditer(re.escape(APPEND) + r'\s+(\w+)\.tree\s+\w+\s+(\w+)\b', pb))
    sites = table_sites(pb, re.escape(APPEND) + r'\s+\w+\.tree\s+\w+\s+(\w+)\b')
    need(bool(uses) and all(u.group(1) == first for u in uses) and all(sites),
         '5. %s calls %s on %s.tree with %s at each of its %d call site(s)' % (PREPARE, APPEND, first, TABLE, len(uses)))

    # 6. callers
    ca = sorted(n for n, cs in graph.items() if APPEND in cs)
    cp = sorted(n for n, cs in graph.items() if PREPARE in cs)
    need(ca == [PREPARE], '6. callers of %s: %s' % (APPEND, ', '.join(ca) or 'none'))
    need(cp == [LOAD], '6. callers of %s: %s' % (PREPARE, ', '.join(cp) or 'none'))
    return fails, len(defs)


def plant(text, start, old, new):
    """Replace the first `old` after the definition header `start` (exactly one replacement, or None)."""
    i = text.find(start)
    j = text.find(old, i) if i >= 0 else -1
    if j < 0:
        return None
    return text[:j] + new + text[j + len(old):]


def main():
    args = [a for a in sys.argv[1:] if a != '--self-test']
    try:
        text = open(args[0]).read()
    except (IndexError, OSError) as e:
        print('input error: %s' % e)
        return 2
    fails, n = gate(text)
    print('definitions parsed: %d' % n)
    print('gate (x) deposit lane decoder: %s' % ('pass' if not fails else 'FAIL'))
    if '--self-test' not in sys.argv:
        return 1 if fails else 0
    ok = not fails
    box_def = '\ndef ' + BOX + '\n'
    lane_def = '\ndef ' + LANE + '\n'
    load_def = '\ndef ' + LOAD + '\n'
    plants = [
        ('box decoder calls the non-validating decoder', plant(text, box_def, LANE + ' ', NONVALIDATING + ' ')),
        ('lane decoder passes another table', plant(text, lane_def, TABLE, 'empty_roots.POOL_V1_EMPTY_ROOTS_PLANTED')),
        ('a second caller of the unvalidated append',
         plant(text, load_def, ':= do\n', ':= do\n  let _planted ← ' + APPEND + ' x y z\n')),
        ('loader passes another value to the append preparation', None),
    ]
    m = re.search(re.escape(PREPARE) + r'\s+(\w+)\b', text[text.find(load_def):])
    if m:
        plants[3] = (plants[3][0], plant(text, load_def, PREPARE + ' ' + m.group(1), PREPARE + ' planted_lane'))
    print('self-test (each plant must fail the gate):')
    for what, t in plants:
        if t is None or t == text:
            print('  PLANT NOT APPLIED: %s' % what)
            ok = False
            continue
        f, _ = gate(t, quiet=True)
        print('  %s %s: %d check(s) failed%s' % ('fires' if f else 'DOES NOT FIRE', what, len(f), (' (' + f[0] + ')') if f else ''))
        ok = ok and bool(f)
    print('self-test: %s' % ('pass' if ok else 'FAIL'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
