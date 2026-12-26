"""Specialise the wire grammar in an isolated model replay, leaving PIN-2 intact."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MAGIC = 'ASPIS5FG'
TAG = 'v2-f5h-a2t-gaff-b21-q21-fg'


def specialise(module, source):
    if module == 'priv3.Secure':
        return 'import model4.Wire\n' + source
    edits = {
        'P5.Grammar': [('v2-f5h-a2t-gaff-b21-q21"', TAG + '"')],
        'P9.Wire': [('ASPIS5BG', MAGIC)],
        'Cost2.Decode': [('ASPIS5BG', MAGIC)],
        'Cost3.ByteReplay': [('ASPIS5BG', MAGIC), ('0x35, 0x42, 0x47', '0x35, 0x46, 0x47')],
        'Priv.P12.Wire': [('ASPIS5BG', MAGIC)],
    }
    key = module.removeprefix('Priv3.')
    for old, new in edits.get(key, []):
        if source.count(old) != 1:
            raise ValueError((module, old))
        source = source.replace(old, new)
    if key in {'Priv.P16.Binding', 'Priv.P16.SimSound', 'Cost3.ByteReplay',
               'Cost3.ByteExtractor', 'fwd8.TraceFromClean', 'Transfer', 'Transfer3'}:
        source = source.replace('header.length = 70', 'header.length = 73')
        source = re.sub(r'\b2139\b', '2142', source)
    return meter(source) if module == 'Cost3.ByteReplay' else source


def meter(s):
    a = s.index('def replayRowMaxCost :')
    b = s.index('theorem replayRowMaxCost_exact', a)
    c = s.index('theorem replayRowM_cost_le', b)
    d = s.index('/-- Metered fold', c)
    e = s.index('/-- Final decoding', d)
    f = s.index('/-- Exact per-submission upper bound for `replayByteTranscriptM`', e)
    budget = s[a:b].replace('replayRowMaxCost', 'rowBudget (bytes : ℕ)').replace('maxTranscriptQueryBytes', 'bytes')
    row = s[c:d]
    proof = row.replace('replayRowM_cost_le', 'replayRowBudget').replace(
        '(r : ℕ) :', '''(r n : ℕ)
    (limit : ∀ f, Exchange.Strict.Sequential.frameBytes x claims r = some f → f.length ≤ n) :''')
    proof = proof.replace('≤ replayRowMaxCost', '≤ rowBudget (32+n)').replace(
        '[replayRowMaxCost,', '[rowBudget,').replace('maxTranscriptQueryBytes •', '(32+n) •')
    proof = proof.replace('≤ 2566 :=', '≤ n :=').replace('frameBytes_len_le x claims r f', 'limit f')
    proof = proof.replace('≤ maxTranscriptQueryBytes :=', '≤ 32+n :=').replace(
        'List.length_ofFn,\n          maxTranscriptQueryBytes]', 'List.length_ofFn]')
    row = row[:row.index('by\n')] + '''\n  replayRowBudget fwd x claims stops acc r 2566 (frameBytes_len_le x claims r)

'''
    first = (ROOT/'model4/FirstRow.lean.inc').read_text()
    total = s[f:].replace('906,038','906,120').replace(
        '41 • replayRowMaxCost + finalizeExtractedCost', 'rowBudget 2595 + 40 • replayRowMaxCost + finalizeExtractedCost'
    ).replace('have hrows := replayRowsM_cost_le fwd x claims stops Exchange.Strict.Sequential.rows',
              'have hrows := pin3RowsCost fwd x claims stops').replace('        rw [rows_length] at hrows\n','')
    return s[:a] + budget + s[a:c] + proof + row + s[d:e] + first + '\n' + s[e:f] + total


def stage(out):
    import sys
    sys.path.insert(0, str(ROOT/'replay'))
    import build_manifest as bm
    import selection
    ix, _ = bm.build_release_root_index()
    rows, _, generated = selection.selection(bm, ix, bm.generate_dynamic_sources(),
                                               bm.load_observe_specs())
    for row in rows:
        m = row['module']
        if row['rule'] not in ('model4-wire','model4-fixture','model4') and m not in selection.REFRESH:
            continue
        if m in generated:
            content = generated[m][2]
        elif m.startswith('model4.'):
            content = (ROOT/'model4'/(m[7:]+'.lean')).read_bytes()
        else:
            content = ix[m][1].read_bytes()
        if bm.sha256_bytes(content) != row['sha256']:
            raise ValueError(m)
        dest = out/(m.replace('.', '/')+'.lean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(content)
        print(m)


if __name__ == '__main__':
    import sys
    stage(Path(sys.argv[1]))
