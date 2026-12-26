from certs import z, layout
import re
ends = layout()

def links():
    from pin5.rank_cert_pin5 import build_pin5_raw_links, PATTERNS_PIN5
    raw = build_pin5_raw_links()
    p_cnt = [0] * 1024
    c_cnt = [0] * 1024
    items = []
    for wk, wl, pr, pp, cr, cp in raw:
        ps, pw = PATTERNS_PIN5[pp]
        cs, cw = PATTERNS_PIN5[cp]
        items.append(f'⟨{wk},{wl},⟨{pr},{p_cnt[pr]},{ps},{pw}⟩,⟨{cr},{c_cnt[cr]},{cs},{cw}⟩⟩')
        p_cnt[pr] += 1
        c_cnt[cr] += 1
    assert len(items) == 138
    return '  [' + ',\n   '.join(items) + ']'

def privacy(m, s):
    if m == 'Priv3.P5.Matrices':
        s = s.replace('6144,4097,2048,6145,0,2048,6145,0', '6144,6145,6144,6145,2049,6144,6145,2049')
        s = s.replace('[1749]', '[725]')
    if m == 'Priv3.P6.Minors':
        s = s.replace('| 2 | 45 | 49 | 50 => 7', '| 2 | 49 => 7')
        s = s.replace('| 44 | 48 => 8', '| 48 => 8')
        s = s.replace('| 46 => 6', '| 44 | 46 | 50 => 14\n  | 45 => 13')
    if m == 'Priv3.P6.Layout':
        def count(a):
            head, which, start = a.groups()
            n = sum(z.I[int(start):int(start)+16])
            return head + str(n if which == 'inactive' else 16-n)
        s = re.sub(r'(private theorem (inactive|active)\d+ : count .*? (\d+) 16 = )\d+', count, s)
    if m == 'Priv3.Priv.P12.WeightsTable':
        rows = [z.I, *z.weights(0)]
        values = [sum(43**k*v[j] for k, v in enumerate(rows)) % z.P for j in z.J]
        start = s.index('  [', s.index('def table'))
        end = s.index('\n\ndef fetch')
        s = s[:start] + ',\n'.join('  '+str(values[i:i+64]) for i in range(0, 1024, 64)) + ']' + s[end:]
    if m == 'Priv3.Pin3.Layout':
        s = s[:s.index('/-- For masking')] + 'def links : List Edge :=\n' + links() + s[s.index('\n\ndef occupied'):]
        for i in range(0, 138, 8):
            bits = 0
            for r, *_ in ends[2*i:2*(i+8)]:
                bits |= 1 << r
            s = re.sub(rf'Checked \(segment {i} \d+\) 0x\w+', f'Checked (segment {i} {min(8, 138-i)}) {bits:#x}', s)
        s = s.replace('length = 139', 'length = 138')
    if 'P11.' in m and m.split('.')[-1] in ['Mask', 'Helper', 'D', 'Trace']:
        return s
    dims = {813: 811, 2370: 2366, 1626: 1622, 422: 426}
    if m in ['Priv3.'+x for x in ['P6.Joint', 'P6.Layout', 'Priv.P8.Batch', 'Priv.P8.Offset',
                   'Priv.P14.RealArith', 'Priv.P15.FreeDisjoint', 'HelperRows', 'LogUpPole']]:
        dims[211] = 213
    if m == 'Priv3.Priv.P14.Instance':
        dims[2640] = 2636
    return re.sub(r'\b(\d{3,4})\b', lambda a: str(dims.get(int(a[1]), a[1])), s)


def check_schedule(air):
    """Compare every Lean tag, selector, slot and window with the pinned V2-PIN-5 overlay."""
    from pin5.rank_cert_pin5 import build_pin5_raw_links, PATTERNS_PIN5, s2_row
    raw = build_pin5_raw_links()
    pattern = r'⟨(\d+),(\d+),⟨(\d+),(\d+),(\d+),(\d+)⟩,⟨(\d+),(\d+),(\d+),(\d+)⟩⟩'
    actual = [tuple(map(int, edge)) for edge in re.findall(pattern, air.split('theorem length_edges')[0])]
    if len(actual) != 138 or len(raw) != len(actual):
        raise ValueError(f'PIN-5 link count: got {len(actual)}, expected 138')
    for i, (wk, wl, pr, pp, cr, cp) in enumerate(raw):
        ps, pw = PATTERNS_PIN5[pp]
        cs, cw = PATTERNS_PIN5[cp]
        a = actual[i]
        if (a[0], a[1], a[2], a[4], a[5], a[6], a[8], a[9]) != (wk, wl, pr, ps, pw, cr, cs, cw):
            raise ValueError(f'PIN-5 edge {i} differs from rank_cert_pin5.py')
    # S2 groups are formed in coefficient order after the digit permutation.
    inactive = [1-((z.ACTIVE[s2_row(j)//16] >> (s2_row(j)%16)) & 1) for j in z.J]
    masks = {sum(inactive[i+k] << k for k in range(16)) for i in range(0, 1024, 16)}
    if inactive != z.I or len(masks) != 12:
        raise ValueError(f'PIN-5 inactive masks: got {len(masks)}, expected 12')
