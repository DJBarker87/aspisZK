"""Compare selected R3 source definitions with the pinned translations."""
import os
from pathlib import Path
import re

root = Path(os.environ["MAIN"]) / "src"
r3 = Path(os.environ["R3"])
parts = ["AspisV2", "AspisV2Prover", "AspisV2Pool"]
names = {}
for part in parts:
    text = (root / part / "Funs.lean").read_text()
    lines = text.splitlines()
    for i, line in enumerate(lines):
        if line.strip() == "def":
            line += " " + lines[i+1].strip()
        hit = re.match(r"^\s*(?:private\s+|noncomputable\s+)?def\s+([\w.]+)", line)
        if hit:
            for name in {hit[1].split(".")[-1], ".".join(hit[1].split(".")[-2:])}:
                names.setdefault(name, {}).setdefault(part, []).append(i+1)

rows = ["source\tline\tname\t" + "\t".join(parts)]
def add(path, pattern, missing=False, *, prefix="", line_no=None):
    matches = []
    for number, line in enumerate((r3 / path).read_text().splitlines(), 1):
        f = re.search(r"\bfn (\w+)", line)
        if not f or not re.fullmatch(pattern, f[1]):
            continue
        if line_no and number != line_no:
            continue
        name = prefix + f[1]
        matches.append(name)
        hits = names.get(name, {})
        if missing and hits:
            raise ValueError((f[1], hits))
        rows.append("\t".join([path, str(number), name] +
            [",".join(map(str,hits.get(p, []))) or "-" for p in parts]))
    return matches

statement = "crates/aspis-statement/src/"
trace = statement + "pool_v1/f5w24_trace.rs"
prover = "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
assert len(add("v2-browser-wallet/src/local_payment_v2.rs", "dg24|forest24|prepare_24", True)) == 3
assert len(add(trace, "(?:write|build)_.*_24", True)) == 13
assert len(add(trace, "base_column_array|is_free_base_cell_24|apply_hiding_noise_24")) == 3
assert len(add(prover, "start_attempt|finish_(?:c1|c2|folded)|.*_subtrees_range_24|prove_f5w24_with_nonce_store", True)) == 8
# The R3 copies in wallet_driver share the names of the sequential functions.
for number, function in [(1483,"prove_f5w24_attempt"),(1836,"prove_f5w24_with_master_seed"),
                         (2835,"prove_f5w24_attempt"),(2856,"prove_f5w24_with_master_seed")]:
    wallet = number >= 2835
    assert add(prover, function, wallet, prefix="wallet_driver." if wallet else "", line_no=number)
assert add(statement+"pool_v1/f5w24_terminal.rs", "validate_transition_24")
assert add(statement+"pool_v1/f5w24_types.rs","encode_public_bytes",prefix="PairForestTerminalStatement24.")
assert add(statement+"pool_v1/f5w24_types.rs","validate",prefix="PaymentPublic24.",line_no=337)
assert len(add(statement+"poseidon24.rs", "decode_digest24_canonical")) == 1
assert len(add(statement+"pool_v1/f5w24_types.rs", "pair_forest_output_lane_24")) == 1
Path("inventory.tsv").write_text("\n".join(rows)+"\n")
