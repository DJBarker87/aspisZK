"""Reconstruct the PIN-5 minors using the pinned, optimised inverse program."""
from pathlib import Path
import sys, json, re
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from pin5.rank_cert_pin5 import build_pin5_raw_links, PATTERNS_PIN5, verify_right_inverse, gen, z

def layout():
    raw = build_pin5_raw_links()
    p_cnt = [0] * 1024
    c_cnt = [0] * 1024
    ends = []
    for _, _, pr, pp, cr, cp in raw:
        ps, pw = PATTERNS_PIN5[pp]
        cs, cw = PATTERNS_PIN5[cp]
        ends.append((pr, p_cnt[pr], ps, pw))
        ends.append((cr, c_cnt[cr], cs, cw))
        p_cnt[pr] += 1
        c_cnt[cr] += 1
    assert len(ends) == 276
    z.ACTIVE = [0] * 64
    for r, slot, col, width in ends:
        z.ACTIVE[r // 16] |= 1 << (r % 16)
    z.B63[11] = 4
    z.I = [1 - (z.ACTIVE[z.row(j) // 16] >> (z.row(j) % 16) & 1) for j in z.J]
    z.B = [j for j in z.J if z.free(z.row(j), 0) and j != 1023]
    z.H = [j for j in z.J if z.I[j]]
    assert (len(z.B), len(z.H), len(z.S)) == (220, 811, 744)
    assert sum(z.free(r, c) for r in range(1023) for c in range(27)) == 8246
    assert all(z.I[j] for j in z.J if z.selected(j)) and z.I[1023]
    return ends

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    layout()
    exe, out = map(Path, sys.argv[1:])
    out.mkdir(parents=True, exist_ok=True)
    data = json.loads((ROOT / 'v2-pin5-evidence/v2_pin5_rank_right_inverse_certificate.json').read_text())
    for m in gen.matrices():
        name = m[0]
        if name == 'Trace':
            break
        assert verify_right_inverse(*m, exe.resolve()) == data['pin5_rank_right_inverse_certificates'][name]
        # Retain the existing eight-row kernel proofs, including the short last band.
        body = gen.generate(*m, exe.resolve())
        prior = (ROOT / f'lean436/Pin3/generated/Priv/P11/{name}.lean').read_text()
        text = prior[:prior.index('def rows')] + body[body.index('def rows'):body.index('theorem slice' if name != 'Mask' else 'theorem nonzero')] + prior[prior.index('theorem slice'):]
        (out / f'{name}.lean').write_text(text)
