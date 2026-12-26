"""Rebuild the four PIN-5 certificates and the affected Lean sources in isolation."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import zk128 as z
import p11_minor as gen

if not __debug__:
    raise RuntimeError("The generator requires Python assertions")
cli = argparse.ArgumentParser()
cli.add_argument("work", type=Path)
cli.add_argument("--check", action="store_true")
args = cli.parse_args()
work = args.work.resolve()
src = work / "src"
work.mkdir(parents=True, exist_ok=True)
assert ROOT not in work.parents and work != ROOT

# Active row changes relative to PIN-2 (z.ACTIVE original):
# added: {427, 444, 464, 475, 492, 512, 523}, removed: {1018}.
# Relative to PIN-3: added {464, 475, 512, 523}, removed {1018, 1019}.
changed = {427, 444, 464, 475, 492, 512, 523, 1018}
old = z.I[:]
# Full 138-link Option B3 (V2-PIN-5) schedule from Pin3/Layout.lean.in.
# Copy weights and value offsets have no role in the support of the masks.
layout = (ROOT/"lean436/Pin3/Layout.lean.in").read_text()
endpoints = [tuple(map(int, row)) for row in
             re.findall(r"⟨(\d+),(\d+),(\d+),(\d+)⟩", layout)]
assert len(endpoints) == 276
z.ACTIVE = [0]*64
for r, slot, col, width in endpoints:
    z.ACTIVE[r//16] |= 1 << (r%16)
    assert slot < 2 and col+width <= 24
for side in (0,1):
    assert len({(r,s) for r,s,_,_ in endpoints[side::2]}) == 138
z.B63[11] = 4
assert not any(z.free(r,c) for r,_,start,width in endpoints for c in range(start,start+width))
z.I = [1 - (z.ACTIVE[z.row(j)//16] >> (z.row(j)%16) & 1) for j in z.J]
z.B = [j for j in z.J if z.free(z.row(j), 0) and j != 1023]
z.H = [j for j in z.J if z.I[j]]
assert {z.row(j) for j in z.J if z.I[j] != old[j]} == changed
assert (len(z.B), len(z.H), len(z.S)) == (220, 811, 744)
assert sum(z.free(r, c) for r in range(1023) for c in range(27)) == 8246
assert all(z.I[j] for j in z.J if z.selected(j)) and z.I[1023]
assert all(z.free(z.row(j), c) for c in range(27) for j in z.B + [1023])
assert z.ACTIVE[63] == 725

# Pin the complete digests matching v2_pin5_zk128.json.
z.PINS = {
    "trace": (119, 991342565, "baa7f6e6565b5dd7f2055c31d5325236aed1948a2927c669ca0defa4f8ea782e"),
    "helper": (209, 1251651800, "34c8026f9e7270399557b11d7f2b1246ca281892d389c0dc7b68001a30483155"),
    "D": (319, 451374614, "9e51b18af05a5548c134cb4d47eba9977e53489137462055e7575b235eba3810"),
}
z.HERE = work
z.minors()
exe = work / "inverse"
subprocess.run(["rustc", "+1.94.1", "--edition=2021", "-O", "-C", "overflow-checks=yes",
                ROOT / "p11_inverse.rs", "-o", exe], check=True)
expected_mat_sha = {
    "Mask": "83fc9f5e64f2b01bedc3d7318930959f38e8399595cb2e70a6d91166408972e9",
    "D": "22b6a06c82eaef93b531767ae0fc3022550ba5eb33522be72ecf2150a582bb25",
    "Helper": "06f707e6c242d8ee761c311abf933cb1b0c52488713d8525d227e8c93427278b",
    "Trace": "d3773494d736f6593772e0225e72b7b9941a8f293b46c62092ff7df1a9889005",
}
cert = {}
for item in gen.matrices():
    raw_mat = gen.generate(*item, exe)
    record = raw_mat.replace("import P11.", "import Priv.P11.")
    if item[0] == "Mask":
        # The old generator checked the entire order-91 product at once.
        record = record.replace("Priv.P11.Certificate", "Priv.P11.Chunk")
        bands = []
        for i in range(0, 91, 8):
            n = min(8,91-i)
            bands.append(f"theorem slice{i} : band 91 lhs rhs {i} {n} = true := by decide +kernel")
            if i:
                prev = "slice0" if i == 8 else f"first{i}"
                bands.append(f"theorem first{i+n} : band 91 lhs rhs 0 {i+n} = true :=\n"
                             f"  plus 91 lhs rhs {i} {n} {prev} slice{i}")
        record = record.replace("theorem nonzero", "\n".join(bands)+"\ntheorem nonzero")
        record = record.replace("(by decide +kernel)", "(endBand 91 lhs rhs first91)")
    cert["Priv/P11/" + item[0]] = record

def specialise(name, text):
    if name == "Pin3/Layout":
        proofs = []
        combined = "part0"
        for i in range(0,138,8):
            bits = 0
            for r,_,_,_ in endpoints[2*i:2*(i+8)]:
                bits |= 1 << r
            proofs.append(f"private theorem part{i} : Checked (segment {i} {min(8,138-i)}) {bits:#x} :=\n"
                          f"  ⟨by decide +kernel, by decide +kernel⟩")
            if i:
                combined = f"combine ({combined}) part{i}"
        proofs.append(f"theorem checkedLinks : Checked links (masks active) := by\n  have h := {combined}\n  exact h")
        return text.replace("-- PIN3_SEGMENTS", "\n\n".join(proofs))
    if name == "Pin3/Campaign":
        from numerics import expand
        return expand(ROOT, text)
    if name == "Priv/P12/High":
        return Path(__file__).with_name("High.lean").read_text()
    if name == "Priv/P12/Certificates":
        start = text.index(" := by", text.index("have hi : (fastH"))
        text = text[:start] + " := highZero i j" + text[text.index("\n  rw [hEntry",start):]
    if name in cert:
        return cert[name]
    dims = {8250:8246, 817:811, 2378:2366, 1634:1622, 414:426,
            29595:29591, 151520064:151520000, 525144:525080}
    if name in {"P6/Joint", "P6/Layout", "Priv/P8/Batch", "Priv/P8/Offset"}:
        dims[207] = 213
    if name in {"ZK/Ranks", "P4/Minors", "P5/Matrices", "P6/Layout", "P6/Noise", "P6/Guard",
                "Priv/P10/Trace", "Priv/P10/Transform", "Priv/P10/Entries", "Priv/P12/Trace"}:
        dims[221] = 220
    for a,b in dims.items():
        text = re.sub(rf'\b{a}\b', str(b), text)
    if name == "P5/Matrices":
        text = text.replace("6144,4097,2048,6145,0,2048,6145,0", "6144,6145,6144,6145,2049,6144,6145,2049")
        text = text.replace("[1749]", "[725]").replace("r == 11 || ", "")
    if name == "P6/Free":
        text = text.replace("i = 11 ∨ i = 13 then 27", "i = 13 then 27 else if i = 11 then 23")
        text = text.replace("else 246", "else 242")
    if name == "P6/Minors":
        text = text.replace("| 2 | 45 | 49 | 50 => 7", "| 2 | 49 => 7")
        text = text.replace("| 44 | 48 => 8", "| 48 => 8")
        text = text.replace("| 46 => 6", "| 44 | 46 | 50 => 14\n  | 45 => 13")
    if name == "P6/Layout":
        def count(match):
            prefix, which, start = match.groups()
            cols = {"common": z.B, "inactive": z.H, "active": set(z.J)-set(z.H)}[which]
            return prefix + str(sum(j in cols for j in range(int(start), int(start)+16)))
        text = re.sub(r'(private theorem (inactive|common|active)\d+ : count .*? (\d+) 16 = )\d+',count,text)
    if name == "Priv/P12/WeightsTable":
        rows = [z.I, *z.weights(0)]
        values = [sum(43**k*v[j] for k,v in enumerate(rows)) % z.P for j in z.J]
        start = text.index('  [', text.index("def table"))
        end = text.index('\n\ndef fetch')
        text = text[:start] + ',\n'.join('  '+str(values[i:i+64]) for i in range(0,1024,64))+']'+text[end:]
    return text

modules = {}
def visit(name):
    path = ROOT/'lean436'/(name+'.lean')
    if name in {"Pin3/Layout","Pin3/Campaign"}:
        path = path.with_suffix(".lean.in")
    if name in modules or not path.exists():
        return
    text = specialise(name, path.read_text())
    for dep in re.findall(r'^import ([.\w]+)', text, re.M):
        visit(dep.replace('.', '/'))
    modules[name] = text

visit("Priv/P11/Trace")
visit("Pin3/Layout")
visit("Pin3/Ranks")
visit("Pin3/Campaign")
manifest = ''
for name, body in modules.items():
    path = src/(name+'.lean')
    if args.check:
        assert path.read_text() == body, name
        reference = ROOT / "lean436/Pin3/generated" / (name+".lean")
        if name in cert or name in {"Pin3/Layout", "Pin3/Campaign",
                                    "Priv/P12/WeightsTable", "Priv/P12/Certificates"}:
            assert reference.read_text() == body, name
    else:
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(body)
    manifest += f'{hashlib.sha256(body.encode()).hexdigest()}  src/{name}.lean\n'
if args.check:
    assert (work/'sources.sha256').read_text() == manifest
else:
    (work/'sources.sha256').write_text(manifest)
