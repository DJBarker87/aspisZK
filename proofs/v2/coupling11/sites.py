"""Enumerate explicit SHA call sites in the pinned straight-line outer paths."""
from pathlib import Path
import os
import re
from hashlib import sha256

base = Path(os.environ["MAIN"]) / "src"
pins = Path(__file__).resolve().parents[1] / "pin18/pin18-raw-lean.sha256"
manifest = {s.split()[1].split("/raw/")[-1]: s.split()[0] for s in pins.read_text().splitlines()}
core = "aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices"
dispatch = "account_write.invoke_for_return_data_v1"
sha = "solana_sha256_hasher.hashv"
w24 = "pair_forest_w24.process_pair_forest_"
adapter = "r1_pool_adapter_w24.process_w24"

def sites(package, roots):
    name = package + "/Funs.lean"
    raw = (base / name).read_bytes()
    if sha256(raw).hexdigest() != manifest[name]:
        raise ValueError(name)
    lines = raw.decode().splitlines()
    graph = {}
    decl = None
    for n, s in enumerate(lines, 1):
        if s.startswith("/--"):
            decl = None
        if s.startswith("def "):
            decl = s.split()[1]
            graph[decl] = []
        elif decl and s.startswith("  "):
            graph[decl].extend((n, token) for token in re.findall(r"[\w.]+", s) if "." in token)
    # The digest instance is an argument to the metered verifier, not an
    # extra invocation of each of the two methods in its method table.
    if package == "AspisV2":
        arg = "SolanaDigest.Insts.Aspis_coreDigestDigest32"
        if [(f,n) for f,g in graph.items() for n,t in g if t == arg and f == adapter] != [(adapter,52037)]:
            raise ValueError(arg)
        graph[adapter].remove((52037,arg))
    targets = {core, dispatch, sha}
    while True:
        extra = {k for k,g in graph.items() if any(t in targets for _,t in g)}
        if extra <= targets:
            break
        targets.update(extra)
    def walk(fn, stack):
        if fn in (core, dispatch, sha):
            yield fn, stack
            return
        if fn not in graph or len(stack) > 20:
            raise ValueError(fn)
        for line, callee in graph[fn]:
            if callee in targets:
                yield from walk(callee, stack + [(fn,line)])
    for root, expected in roots.items():
        paths = list(walk(root, []))
        for end, stack in paths:
            print(package, root, end, " > ".join(f"{fn}@{n}" for fn,n in stack), sep="\t")
        if [e for e,_ in paths] != expected:
            raise ValueError(root)

sites("AspisV2Pool", {w24 + k + "_w24": [] for k in ("initialize","deposit","checkpoint")} |
      {w24 + "terminal_w24": [sha, sha, dispatch, sha]})
sites("AspisV2", {adapter: [core, sha]})
