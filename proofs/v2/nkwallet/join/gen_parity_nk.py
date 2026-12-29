#!/usr/bin/env python3
"""Generate bottom-up exact function parity modules:
  - ProverParityNK.lean: AspisV2ProverPin8.f = AspisV2Prover.f for unchanged prover defs
  - ClientParityNK.lean: AspisV2ClientPin8.f = AspisV2Client.f for unchanged client defs

Every proof unfolds one definition step and rewrites direct callees via previously
proved parity theorems (O(1) unfolding depth, zero deep kernel reduction).
"""
from pathlib import Path
import re
import sys


def parse_defs(path: Path) -> dict[str, tuple[str, str]]:
    """Return {name: (header_and_sig, clean_body)} for every top-level def/abbrev."""
    txt = path.read_text()
    # Find start of each top-level declaration
    pat = re.compile(
        r'^(?:@\[[^\]]+\]\s+)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?(def|abbrev)\s+([A-Za-z0-9_.«»]+)',
        re.M,
    )
    ms = list(pat.finditer(txt))
    defs: dict[str, tuple[str, str]] = {}
    for i, m in enumerate(ms):
        name = m.group(2)
        start = m.start()
        end = ms[i + 1].start() if i + 1 < len(ms) else len(txt)
        chunk = txt[start:end]
        # Stop before any doc comment / set_option / end namespace / structure / inductive
        stop = re.search(r'\n(?:/--|set_option |end AspisV2|structure |inductive |mutual\b)', chunk)
        if stop:
            chunk = chunk[: stop.start()]
        clean = re.sub(r'/--.*?-/', '', chunk, flags=re.S).strip()
        norm = re.sub(r'\s+', ' ', clean)
        defs[name] = (clean, norm)
    return defs


def sanitize(name: str) -> str:
    return re.sub(r'[^A-Za-z0-9_]', '_', name)


def build_module(
    funs7: Path,
    funs8: Path,
    ns7: str,
    ns8: str,
    out_path: Path,
    lean_ns: str,
    roots: list[str],
    extra_imports: list[str],
) -> None:
    d7 = parse_defs(funs7)
    d8 = parse_defs(funs8)

    same_body = {k for k in d8 if k in d7 and d8[k][1] == d7[k][1]}
    all_names = set(d8.keys())

    callees: dict[str, set[str]] = {}
    for k in same_body:
        clean = d8[k][0]
        after = clean.split(":=", 1)[1] if ":=" in clean else clean
        # Also include type signature references
        before = clean.split(":=", 1)[0]
        # Remove the declaration name itself from before
        before_tail = before.split(k, 1)[1] if k in before else before
        toks = set(re.findall(r'[A-Za-z_][A-Za-z0-9_.«»]*', before_tail + " " + after))
        callees[k] = {t for t in toks if t in all_names and t != k}

    # Prune any def that transitively depends on a changed/added def or mutual/recursion
    # (Skip anything with `partial def` or self-recursion, though Aeneas uses `loop` non-recursively)
    clean_set = set(same_body)
    while True:
        bad = {k for k in clean_set if not callees[k].issubset(clean_set)}
        if not bad:
            break
        clean_set -= bad

    # Check requested roots
    missing = [r for r in roots if r not in clean_set]
    if missing:
        print(f"WARNING [{lean_ns}]: roots not in clean_set: {missing}", file=sys.stderr)

    # Topological sort of transitive closure of roots
    order: list[str] = []
    visited: set[str] = set()
    visiting: set[str] = set()

    def dfs(x: str) -> None:
        if x in visited or x not in clean_set:
            return
        if x in visiting:
            raise ValueError(f"Cycle detected at {x}")
        visiting.add(x)
        for y in sorted(callees[x]):
            dfs(y)
        visiting.remove(x)
        visited.add(x)
        order.append(x)

    for r in roots:
        dfs(r)

    lines: list[str] = []
    lines.append(f"import {ns7}.Funs")
    lines.append(f"import {ns8}.Funs")
    for imp in extra_imports:
        lines.append(f"import {imp}")
    lines.append("")
    lines.append("noncomputable section")
    lines.append(f"namespace {lean_ns}")
    lines.append("set_option autoImplicit false")
    lines.append("set_option maxRecDepth 4096")
    lines.append("set_option maxHeartbeats 600000")
    lines.append("")

    thm_name: dict[str, str] = {}
    for idx, name in enumerate(order):
        tname = f"eq_{sanitize(name)}"
        thm_name[name] = tname
        deps = sorted(callees[name])
        clean = d8[name][0]
        # Detect if declaration has universe parameters or implicit/instance args;
        # using `@ns8.name = @ns7.name` works uniformly if there are no free universe vars.
        if not deps:
            proof = f"by unfold {ns8}.{name} {ns7}.{name}; rfl"
        else:
            dep_thms = ", ".join(thm_name[d] for d in deps)
            proof = f"by unfold {ns8}.{name} {ns7}.{name}; simp only [{dep_thms}]; try rfl"
        lines.append(f"theorem {tname} : @{ns8}.{name} = @{ns7}.{name} := {proof}")

    lines.append("")
    for r in roots:
        if r in thm_name:
            lines.append(f"#print axioms {thm_name[r]}")
    lines.append(f"end {lean_ns}")
    lines.append("")

    out_path.write_text("\n".join(lines))
    print(f"Wrote {out_path} with {len(order)} parity theorems ({len([r for r in roots if r in thm_name])}/{len(roots)} roots).")


PROVER_ROOTS = [
    "f5w24_prover.SharedLoPoints.new",
    "aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes",
    "aspis_statement.poseidon24.digest24_canonical",
]

CLIENT_ROOTS = [
    # Trace-building helpers
    "aspis_statement.pool_v1.f5w24_trace.write_sponge_24",
    "aspis_statement.pool_v1.f5w24_trace.write_permutation_24",
    "aspis_statement.pool_v1.f5w24_trace.write_sponge_state_24",
    "aspis_statement.pool_v1.f5w24_trace.note_input_24",
    "aspis_statement.pool_v1.f5w24_trace.ordered_24",
    "aspis_statement.pool_v1.f5w24_trace.write_path_aux_24",
    "aspis_statement.pool_v1.f5w24_trace.write_pair_leaf_24",
    "aspis_statement.pool_v1.f5w24_trace.write_value_aux_24",
    "aspis_statement.pool_v1.f5w24_trace.write_input_occupancy_24",
    "aspis_statement.pool_v1.f5w24_trace.build_late_append_24",
    "aspis_statement.pool_v1.f5w24_trace.Trace24.zero",
    "aspis_statement.pool_v1.f5w24_trace.build_common_24_loop0",
    "aspis_statement.pool_v1.f5w24_trace.build_common_24_loop1",
    "aspis_statement.pool_v1.f5w24_trace.build_common_24_loop2",
    "aspis_statement.pool_v1.f5w24_trace.build_common_24_loop3",
    "aspis_statement.pool_v1.f5w24_trace.build_common_24_loop4",
    "aspis_statement.pool_v1.f5w24_trace.build_common_24_loop5",
    "aspis_statement.pool_v1.f5w24_trace.build_common_24_loop6",
    "aspis_statement.pool_v1.f5w24_trace.build_common_24_loop7",
    "aspis_statement.pool_v1.f5w24_types.PairLeafWitness24.leaf_digest",
    "aspis_statement.pool_v1.f5w24_types.PairLeafWitness24.two_outputs",
    "aspis_statement.pool_v1.f5w24_types.PairLeafWitness24.single_output",
    "aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate",
    "aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes",
    "aspis_statement.poseidon24.digest24_canonical",
    "aspis_statement.poseidon24.extract_packed_salt_24",
    "aspis_statement.poseidon24.pair_forest_global_root_24",
    "aspis_statement.poseidon24.hash_fields_24",
    "aspis_statement.poseidon24.merkle_node_compress_24",
    "aspis_statement.spend.DOMAIN_NOTE",
    "aspis_statement.spend.DOMAIN_NULLIFIER",
    "aspis_statement.spend.VALUE_LIMIT",
    "aspis_statement.poseidon24.DOMAIN_CHANGE_SALT",
    "aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT",
    "f5w24_prover.client_wallet.prepare_24_loop",
    "f5w24_prover.client_wallet.root_and_path_24",
    "f5w24_prover.client_wallet.super_root_siblings_24",
    "f5w24_prover.client_wallet.conserves",
    "f5w24_prover.SharedLoPoints.new",
    "aspis_statement.pool_v1.f5w24_trace.build_transfer_trace_24.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32.call_once",
    "aspis_statement.pool_v1.f5w24_trace.build_withdrawal_trace_24.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32.call_once",
]


def main() -> None:
    if len(sys.argv) != 6:
        raise SystemExit(
            "usage: gen_parity_nk.py <pin7-prover-funs> <pin8-prover-funs> <pin7-client-funs> <pin8-client-funs> <out-dir>"
        )
    p7, p8, c7, c8, out = [Path(a) for a in sys.argv[1:]]
    out.mkdir(parents=True, exist_ok=True)
    build_module(
        p7, p8, "AspisV2Prover", "AspisV2ProverPin8",
        out / "ProverParityNK.lean", "V2.NKWallet.ProverParityNK",
        PROVER_ROOTS, [],
    )
    build_module(
        c7, c8, "AspisV2Client", "AspisV2ClientPin8",
        out / "ClientParityNK.lean", "V2.NKWallet.ClientParityNK",
        CLIENT_ROOTS, [],
    )


if __name__ == "__main__":
    main()
