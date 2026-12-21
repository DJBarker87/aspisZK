"""Reconstruct the B3 minors from the PIN-5 schedule and verify both pinned hashes."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from pin5.sentinel_v2_pin5 import build_copy_schedule_24_pin5
from pin5.rank_cert_pin5 import gen, z, verify_right_inverse

if not __debug__:
    raise RuntimeError("Enable assertions")


def layout():
    schedule = build_copy_schedule_24_pin5()
    links = schedule["links"]
    assert len(links) == 138
    z.ACTIVE = [0]*64
    for i, (tag, _, _, r, _, _, t, _, _) in enumerate(links):
        assert tag == 0x44000000+i
        for row in (r, t):
            z.ACTIVE[row//16] |= 1 << (row%16)
    assert z.ACTIVE == schedule["active_masks"]
    z.B63[11] = 4
    z.I = [1 - ((z.ACTIVE[z.row(j)//16] >> (z.row(j)%16)) & 1) for j in z.J]
    z.B = [j for j in z.J if z.free(z.row(j), 0) and j != 1023]
    z.H = [j for j in z.J if z.I[j]]
    assert (len(z.B), len(z.H), len(z.S)) == (220, 811, 744)
    assert sum(z.free(r,c) for r in range(1023) for c in range(27)) == 8246
    assert all(z.I[j] for j in z.J if z.selected(j)) and z.I[1023]
    return links


def certificate(name, n, data):
    # Only the packed operands and the index lists come from the inverse generator.
    end = "theorem nonzero" if name == "Mask" else "theorem slice0"
    table = data[data.index("def rows"):data.index(end)]
    ns = "V2.ZK5.Packed." + name
    lines = ["import Rank5.Product", "", "namespace " + ns,
             "set_option maxRecDepth 4096", table]
    for i in range(0, n, 8):
        width = min(8, n-i)
        lines.append(f"theorem slice{i} : band {n} lhs rhs {i} {width} = true := by decide +kernel")
        if i:
            prev = "slice0" if i == 8 else f"first{i}"
            lines.append(f"theorem first{i+width} : band {n} lhs rhs 0 {i+width} = true :=\n"
                         f"  plus {n} lhs rhs {i} {width} {prev} slice{i}")
    lines += [f"theorem validProduct : valid {n} lhs rhs = true := endBand {n} lhs rhs first{n}",
              f"theorem identity : matrix {n} lhs * inverseTable {n} rhs = 1 :=",
              f"  product {n} lhs rhs (by decide) (by decide) validProduct",
              f"theorem nonzero : (matrix {n} lhs).det ≠ 0 :=",
              f"  certified {n} lhs rhs (by decide) (by decide) validProduct",
              "#print axioms identity", "#print axioms nonzero", "end " + ns, ""]
    return "\n".join(lines)


def generate(exe, dest, check):
    layout()
    path = ROOT/"v2-pin5-evidence/v2_pin5_rank_right_inverse_certificate.json"
    expected = json.loads(path.read_text())["pin5_rank_right_inverse_certificates"]
    dest.mkdir(parents=True, exist_ok=True)
    for item in gen.matrices():
        name, n = item[:2]
        assert verify_right_inverse(*item, exe.resolve()) == expected[name]
        source = certificate(name, n, gen.generate(*item, exe.resolve()))
        out = dest/(name+".lean")
        if check:
            assert out.read_text() == source, name
        else:
            out.write_text(source)
        print(name, hashlib.sha256(source.encode()).hexdigest())


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("exe", type=Path)
    cli.add_argument("dest", type=Path)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    generate(args.exe, args.dest, args.check)
