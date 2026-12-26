"""Generate a host witness test and a standalone LiteSVM arithmetic benchmark."""
import hashlib
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "twoin"))
import twoin_schedule as sched


def schedule(old, mode):
    if mode == "base":
        return old
    a, b = sched.block_maps()
    if mode == "near":
        a = {i: i for i in range(57)} | {63: 63}
        b = {1: 3, 2: 57, 25: 58, 26: 59, 4: 60, 5: 61, 63: 62}

    def move(r, blocks):
        block, local = divmod(r, 16)
        if mode == "near" and 57 <= block < 63:
            level = (r - 912) // 4
            return (level + (24 if blocks is b else 0))*16 + 12 + local % 4
        return blocks[block]*16 + local

    links = []
    def add(p, pp, c, cp, wk=0, wl=0):
        links.append(dict(p_row=p, p_pat=pp, c_row=c, c_pat=cp, wk=wk, wl=wl,
                          tag=sched.TAG_BASE + len(links)))

    def clone(i, blocks):
        t = old[i]
        add(move(t['p_row'], a if i in (4, 5) else blocks), t['p_pat'],
            move(t['c_row'], blocks), t['c_pat'], t['wk'], t['wl'])

    for i, t in enumerate(old):
        if i == 11:
            continue
        if mode == 'merge' and (t['wk'] == 1 or i == 12):
            continue
        if mode != "merge" and t['wk'] == 2:
            continue
        clone(i, a)
        if t['wk'] in (1, 2):
            links[-1]['wk'] = 0
    for i in [0, 1, 4, 5, 6, 7, 8, 15, 16, *range(60, 66 if mode == 'near' else 132)]:
        clone(i, b)
    if mode == 'near':
        add(move(91, a), 1, move(91, b), 1)
    if mode == 'merge':
        # Copy B's already authenticated owner into the single output commitment.
        add(move(28, b), 1, move(492, a), 1)
    s = move(1014, b)
    add(move(1008, a), 10, s, 6)
    add(move(1008, b), 10, s, 7)
    add(s, 8, move(1014, a), 6)
    slots = {}
    for i, t in enumerate(links):
        t['tag'] = sched.TAG_BASE + i
        for end in 'pc':
            key = end, t[end + '_row']
            slot = slots.get(key, 0)
            assert slot < 2, (key, slot)
            t[end + '_slot'] = slot
            slots[key] = slot + 1
    return links


def generate(root):
    for entry in (HERE.parent/'pin5/pin5-sources.sha256').read_text().splitlines():
        sha, path = entry.split()
        assert hashlib.sha256((root/path).read_bytes()).hexdigest() == sha, path
    source = root/'crates/aspis-statement/src/pool_v1'
    raw = (source/'f5w24_copy.rs').read_text()
    old = sched.parse_links(raw)
    assert len(old) == 138 and sched.derive(old, 64)['links'] == old
    template = HERE.parent/'twoin/bench'
    program = root/'programs/twoin-bench'
    (program/'gen').mkdir(parents=True, exist_ok=True)
    (program/'src').mkdir(exist_ok=True)
    (program/'Cargo.toml').write_text((template/'Cargo.toml').read_text())
    cargo = root/'Cargo.toml'
    if '"programs/twoin-bench"' not in cargo.read_text():
        cargo.write_text(cargo.read_text().replace('members = [', 'members = [\n    "programs/twoin-bench",', 1))
    code = (template/'src/lib.rs').read_text()
    code = code[code.index('extern crate'):]
    start = code.index('    // 3:')
    end = code.index('    // 4 and 5:')
    block = code[start:end]
    code = code[:start] + ''.join(block.replace('copy_twoin', 'copy_'+mode).replace('S3-', mode+'-')
                                .replace('[F; 11]', '[F; 10]' if mode == 'near' else '[F; 11]')
                                for mode in ('pay','merge','near')) + code[end:]
    code = code.replace('#[path = "../gen/copy_twoin.rs"]\nmod copy_twoin;',
                        '\n'.join(f'#[path = "../gen/copy_{m}.rs"] mod copy_{m};' for m in ('pay','merge','near')))
    # Separate SBF frames for the four selector tensors and both final tables.
    helpers = []
    for name, marker in [('base', '    // 2:'), ('pay','    // 3:'), ('merge','    // 3:'),
                         ('near','    // 3:'), ('tables', '    // 4 and 5:')]:
        start = code.index(marker)
        end = code.index('\n    }', start) + 6
        body = code[start:end].replace('&mut s', 's')
        helpers.append(f'#[inline(never)]\nfn bench_{name}(s: &mut u64) {{\n{body}\n}}')
        code = code[:start] + f'    bench_{name}(&mut s);' + code[end:]
    (program/'src/lib.rs').write_text(code + '\n'.join(helpers))
    for mode in ('base','pay','merge','near'):
        n = 64 if mode in ('base','near') else 128
        links = schedule(old, mode)
        data = sched.derive(links, n)
        assert max(data['max_prod'], data['max_cons']) <= 2
        print(mode, len(links), data['active_rows'], data['n_gl'], data['n_gpl'])
        out = raw if mode == 'base' else sched.selectors_and_active(sched.render(raw, data, n, 138), data, n)
        # Allocate selector tables directly on the heap, including the baseline.
        out = out.replace(f'pub high: [QM31; {n}],', 'pub high: Vec<QM31>,')
        out = out.replace('pub low: [QM31; 16],', 'pub low: Vec<QM31>,')
        out = out.replace('coords: &[QM31]) -> [QM31; N]', 'coords: &[QM31]) -> Vec<QM31>')
        out = out.replace('let mut out = [QM31::ZERO; N];', 'let mut out = vec![QM31::ZERO; N];')
        (program/f'gen/copy_{mode}.rs').write_text(sched.to_bench_module(out))
        rows = [' '.join(str(t[k]) for k in ('p_row','p_pat','c_row','c_pat','wk','wl')) for t in links]
        (root/f'{mode}.links').write_text('\n'.join(rows)+'\n')
    driver = root.parent/'driver'
    (driver/'src').mkdir(parents=True, exist_ok=True)
    (driver/'Cargo.toml').write_text((HERE/'driver.toml').read_text())
    body = (template/'twoin_driver.rs').read_text().replace('1_400_000', '1_299_999')
    body = body[:body.index('        Err(e) =>')] + '        Err(e) => anyhow::bail!("simulation failed {:?}", e.err),\n    }\n    Ok(())\n}\n'
    (driver/'src/main.rs').write_text(body)


if __name__ == '__main__':
    generate(Path(sys.argv[1]).resolve())
