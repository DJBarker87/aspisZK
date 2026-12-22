"""Generate bounded proofs of the five recorded counter streams."""
import argparse
from hashlib import sha256
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prover9"))
from recording import calls, groups
from record import literal, sha

HEAD = """
namespace V2.Prover14
open V2.Prover8 V2.Prover9 V2.Prover13 V2.ProverRefine2 V2.Sound.RO.Exchange
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
"""
END = "\nend V2.Prover14\n"


def tree(items, op):
    """Use precisely the pairing schedule in prover8/receipt.py."""
    while len(items) > 1:
        items = [op(*items[i:i+2]) for i in range(0, len(items)-1, 2)] + (
            items[-1:] if len(items) % 2 else [])
    return items[0]


def combine(items):
    return tree(items, lambda x, y: f"(merge {x} {y})")


def table(items):
    return tree(items, lambda x, y: f"({x} ++ {y})")


def sources():
    keys = calls()
    first = keys[6][:64]
    shared = sha["compress"](sha["IV"], first)
    defs = ["import Segment14" + HEAD]
    for n, _, _, w in groups:
        defs.append(f"def key_{n} (j : ℕ) := {n}Pre ++ le{8*w} j")
    defs.append(f"""
def common : Bytes := {literal(first)}
def shared : State := #{literal(shared)}
theorem common_step : compress initial common = shared :=
  compression (by decide +kernel)
#print axioms common_step""")
    yield "Common14", "\n".join(defs) + END, 1
    totals = 0
    count = 1
    results = []
    for n, start, size, width in groups:
        modules = []
        chunk = 128 if n == "noise" else 256
        for lo in range(1, size-1, chunk):
            hi = min(lo+chunk, size-1)
            mod = f"Part14_{n}_{lo}"
            modules.append(mod)
            body = ["import Common14" + HEAD, f"namespace {mod}"]
            pieces = []
            for lower in range(lo, hi, 64):
                upper = min(lower+64, hi)
                values = []
                for j in range(lower, upper):
                    msg = keys[start+j]
                    assert msg == keys[start][:-width] + j.to_bytes(width, "little")
                    pad = msg + b"\x80" + bytes((55-len(msg)) % 64) + struct.pack(">Q", 8*len(msg))
                    b = pad[-64:]
                    if n == "noise":
                        assert len(pad) == 128
                        a = pad[:64]
                        s = sha["compress"](sha["IV"], a)
                        body.append(f"""private def a{j} : Bytes := {literal(a)}
private def s{j} : State := #{literal(s)}
private theorem left{j} : compress initial a{j} = s{j} :=
  compression (by decide +kernel)""")
                        init = f"s{j}"
                        rule = f"two (a := a{j}) (b := b{j}) (by decide +kernel) rfl rfl left{j}"
                    elif n == "legacy":
                        assert pad[:-64] == first
                        s, init = shared, "shared"
                        rule = f"two (a := common) (b := b{j}) (by decide +kernel) rfl rfl common_step"
                    else:
                        assert len(pad) == 64
                        s, init = sha["IV"], "initial"
                        rule = f"one (b := b{j}) (by decide +kernel) rfl"
                    t = sha["compress"](s, b)
                    digest = sha256(msg).digest()
                    assert struct.pack(">8I", *t) == digest
                    val = hex(int.from_bytes(digest, "little"))
                    values.append(val)
                    body.append(f"""private def b{j} : Bytes := {literal(b)}
private def t{j} : State := #{literal(t)}
private theorem right{j} : compress {init} b{j} = t{j} :=
  compression (by decide +kernel)
private theorem eq{j} : Sha256.hashBytes (key_{n} {j}) = unpack {val} :=
  ({rule.replace(' (', f' (msg := key_{n} {j}) (', 1)} right{j}).trans (by decide +kernel)""")
                proof = f"(empty key_{n} {upper})"
                for j in reversed(range(lower, upper)):
                    proof = f"(prepend (key := key_{n}) (lo := {j}) eq{j}\n    {proof})"
                body.append(f"""def xs{lower} : List ℕ := [{','.join(values)}]
private theorem piece{lower} : Segment key_{n} {lower} {upper} xs{lower} :=
  {proof}""")
                pieces.append(lower)
            data = table([f"xs{k}" for k in pieces])
            checked = combine([f"piece{k}" for k in pieces])
            body.append(f"""theorem checked : Segment key_{n} {lo} {hi} {data} :=
  {checked}
#print axioms checked
end {mod}""")
            blocks = (hi-lo) * (2 if n == "noise" else 1)
            totals += hi-lo
            count += blocks
            yield mod, "\n\n".join(body) + END, blocks
        imports = "\n".join("import " + m for m in modules)
        joined = combine([m + ".checked" for m in modules])
        yield "Join14_" + n, imports + HEAD + f"""
theorem {n}_all : ∀ j, 0 < j → j < {size-1} →
    sha256Real ({n}Pre ++ le{8*width} j) = {n}At j := by
  have h : Segment key_{n} 1 {size-1} Record.{n} := {joined}
  intro j a b
  rw [{n}At, if_neg (Nat.ne_of_gt a), if_neg (Nat.ne_of_lt b)]
  exact h.2 j a b

#print axioms {n}_all
""" + END, 0
        results.append(n)
    assert (totals, count) == (13977, 22222)
    imports = "\n".join("import Join14_" + n for n in results)
    yield "Interior14", imports + "\nimport Seeds12" + HEAD + """
theorem interior : V2.Prover12.Seeds.Interior :=
  ⟨legacy_all, noise_all, d_all, h1_all, h2_all⟩

theorem answers : Answers sha256Real :=
  V2.Prover12.Seeds.initial_iff_interior.mpr interior

#print axioms interior
#print axioms answers
""" + END, 0


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("src", type=Path)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    rows = []
    for name, data, blocks in sources():
        path = args.src / (name + ".lean")
        if args.check:
            if path.read_text() != data:
                raise ValueError(name)
        else:
            path.write_text(data)
        rows.append(f"{name}\t{blocks}\t{sha256(data.encode()).hexdigest()}\n")
    manifest = args.src.parent / "chunks.tsv"
    if args.check:
        if manifest.read_text() != "".join(rows):
            raise ValueError(manifest)
    else:
        manifest.write_text("".join(rows))
