"""Add assertions to a disposable copy of the PIN-5 native prover."""
import argparse
import ast
import hashlib
import re
import struct
from pathlib import Path


def numbers(s):
    return [int(x) for x in re.findall(r"(\d+)#u32", s)]


def words(s, count):
    return struct.pack(f"<{count}I", *numbers(s))


def generate(src, fixtures):
    withdrawal = (src / "Withdrawal7.lean").read_text()
    rows = []
    for c in range(27):
        col = withdrawal.split(f"def col{c} : List (List ℕ) := ", 1)[1].split("\ndef ", 1)[0]
        rows.extend(x for part in ast.literal_eval(col) for x in part)
    current = withdrawal.split("def current :=", 1)[1].split("\n", 1)[0]
    frontier = withdrawal.split("def before :=", 1)[1].split("\ndef ", 1)[0]
    files = {"rows": struct.pack("<27648I", *rows), "live": words(current + frontier, 210)}
    for label in ("statement", "payment", "afterstate", "proof"):
        files[label] = (fixtures / f"step3_withdrawal_C1_to_C2.{label}.bin").read_bytes()
    if hashlib.sha256(files["proof"]).hexdigest() != "ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f":
        raise ValueError("linked proof")
    args = (src / "Args12.lean").read_text()
    for name, count in dict(alpha=50, z=30, kappa=5, rho=5, pair=20, queries=21).items():
        files[name] = words(args.split(f"  {name} := ", 1)[1].splitlines()[0], count)
    states = (src / "Answers10.lean").read_text().split("state := fun j => blockOfBytes (([\n")[1]
    files["state"] = bytes(ast.literal_eval(states.splitlines()[0].strip().rstrip(",")))
    claim = (src / "Relation11.lean").read_text().split("def claim0 : GNat := ")[1].splitlines()[0]
    lo, hi = ast.literal_eval(claim)
    files["claim"] = struct.pack("<10I", *lo, *hi)
    cubic = (src / "Cubic12.lean").read_text()
    for name, count in [("a", 4), ("b", 5)]:
        for j in range(count):
            key = f"{name}{j}"
            files[key] = words(cubic.split(f"def {key} : Decic := ")[1].splitlines()[0], 10)
    return files


def checks(alpha, z, kappa, rho, pair, queries, state):
    out = []
    for name, values in [("alpha", alpha), ("z", z), ("kappa", [kappa]), ("rho", [rho]),
                         ("pair", pair), ("queries", queries)]:
        size = {"queries": 4, "pair": 40}.get(name, 20)
        for i, expr in enumerate(values):
            out.append(f'    assert_eq!(&{expr}.to_le_bytes()[..], &include_bytes!("p13/{name}")[{i*size}..{(i+1)*size}]);')
    out.append(f'    assert_eq!(&{state}, include_bytes!("p13/state"));')
    return "\n".join(out) + "\n"


def instrument(folder, files):
    root = folder / "crates/aspis-r1-cost-probe"
    src = root / "src"
    prover = src / "f5w24_prover.rs"
    replay = src / "f5w24_one_tx.rs"
    for file, digest in [
        (prover, "ab1d19f19b34e4a6d6410f366af26f6203acc87a30d60e8c022f6fa71ba99f4d"),
        (replay, "bdd20a3d79f77834e019c6ffa730745e68bffba8e1a7dbc4eee2862612218630"),
        (src / "f5w24_verify.rs", "200cd3b188de108b8a949c226736caf62c6682e72fceeb02533959fe8392c465"),
    ]:
        if hashlib.sha256(file.read_bytes()).hexdigest() != digest:
            raise ValueError(file)
    (src / "p13").mkdir()
    for name, data in sorted(files.items()):
        (src / "p13" / name).write_bytes(data)
        print(name, len(data), hashlib.sha256(data).hexdigest())

    def fields(prepared):
        pre = "p." if prepared else ""
        return checks(
            [("p.point_alpha" if prepared else "alpha") + f"[{j}]" for j in range(10)],
            [("p.z[%d]" % j if prepared else f"z{j}") + "." + x for j in range(3) for x in "xy"],
            pre + "kappa", "p.rho" if prepared else "_rho",
            ["p.alpha[0]", "p.alpha[1]"] if prepared else ["alpha0", "alpha1"],
            [pre + f"queries[{j}]" for j in range(21)], "p.state" if prepared else "t.state")

    def insert(s, anchor, code, after=False):
        if s.count(anchor) != 1:
            raise ValueError(anchor)
        return s.replace(anchor, anchor + code if after else code + anchor)

    s = insert(prover.read_text(), "    append_paths(public, hash,", fields(False) +
               '    std::println!("replay fields match, joint {:?}, trace {:?}", ranks, _base_trace_ranks);\n')
    prover.write_text(insert(s, "    let full = build_certificate_and_hints_f5", """
    assert!(fast_sha);
    assert_eq!(prefix.as_slice(), &include_bytes!("p13/proof")[..64472]);
    std::println!("replay prefix matches");
"""))
    s = insert(replay.read_text(), "    let p = PreparedF5W24::from_proof(public, &buf, hash, &mut g)?;\n",
               fields(True) + """
    assert_eq!(buf.len(), 65372);
    assert!(buf[64472..].iter().all(|&x| x == 0));
    assert_eq!(&p.claim.to_le_bytes(), include_bytes!("p13/claim"));
    std::println!("padded preparation and initial claim match");
""", True)
    s = insert(s, "    let lhs1 = cubic_g(alpha[0], merged);", "".join(
        f'    assert_eq!(&merged[{j}].to_le_bytes(), include_bytes!("p13/a{j}"));\n' for j in range(4)))
    s = insert(s, "    let hi = line_sums_half_g(openings, queries, geo, w, line, 1);\n", "".join(
        f'    assert_eq!(&{x}[{j}].to_le_bytes()[..], &include_bytes!("p13/b{j}")[{k}..{k+20}]);\n'
        for x, k in [("lo", 0), ("hi", 20)] for j in range(5)) +
        '    std::println!("joint base and both line arrays match");\n', True)
    replay.write_text(s)
    (root / "examples").mkdir(exist_ok=True)
    (root / "examples/prover13.rs").write_bytes(Path(__file__).with_name("driver.rs").read_bytes())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("tree", type=Path)
    parser.add_argument("src", type=Path)
    parser.add_argument("fixtures", type=Path)
    args = parser.parse_args()
    instrument(args.tree, generate(args.src, args.fixtures))
