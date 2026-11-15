#!/usr/bin/env python3
"""Lane F3: account for every Merkle-node compression of the Pool per run, from the output of f3_pool_trace.

For each run: every F3N record in order (record position, the call chain from the F3BT line after it, left, right,
parent), the first earlier compression in the same run with identical (left, right) if any, and the compression's
"site" (the chain's function names above the node primitive, without line numbers). The summary lists the sites in
order of first appearance with their counts and how many of their compressions repeat an earlier one.

usage: f3_pool_account.py <trace-output.txt> <label> <out-dir>   (writes <label>-nodes.tsv and <label>-summary.json)
"""
import base64
import json
import sys

path, label, outdir = sys.argv[1:4]
runs = {}
order = []
cur = None
pending = None
for line in open(path).read().splitlines():
    if line.startswith("F3HOST begin "):
        cur = line.split(" ", 2)[2]
        runs[cur] = {"nodes": [], "sponges": [], "records": 0, "end": None}
        order.append(cur)
    elif line.startswith("F3HOST end "):
        runs[cur]["end"] = line.split(" ", 3)[3]
        cur = None
    elif cur is None:
        continue
    elif line.startswith("Program data: "):
        runs[cur]["records"] += 1
        f = [base64.b64decode(x) for x in line[len("Program data: "):].split(" ")]
        if f[0] == b"F3N":
            pending = {"kind": "N", "position": runs[cur]["records"] - 1, "left": f[1].hex(), "right": f[2].hex(), "out": f[3].hex()}
        elif f[0] == b"F3S":
            pending = {"kind": "S", "position": runs[cur]["records"] - 1, "domain": f[1].hex(), "length": int.from_bytes(f[2], "little"), "out": f[4].hex()}
        else:
            pending = None
    elif line.startswith("F3BT ") and pending is not None:
        frames = [fr for fr in line[len("F3BT "):].split(" <- ") if fr]
        pending["chain"] = frames
        (runs[cur]["nodes"] if pending["kind"] == "N" else runs[cur]["sponges"]).append(pending)
        pending = None

PRIMITIVES = ("f3_tree::node", "f3_tree::sponge", "merkle_node_compress_v3", "pool_v1_tree_parent", "hash_fields", "hash_note_commitment")


def site(frames):
    names = []
    for fr in frames:
        fn = fr.split("@")[0]
        if any(p in fn for p in PRIMITIVES):
            continue
        names.append(fn)
    return " <- ".join(names)


summary = {"source": path, "runs": {}}
rows = ["run\tnode\trecord_position\tsite\tframes_with_lines\tleft8\tright8\tparent8\tsame_inputs_as_node"]
for name in order:
    r = runs[name]
    seen = {}
    sites = []
    site_index = {}
    for i, n in enumerate(r["nodes"]):
        key = (n["left"], n["right"])
        n["dup_of"] = seen.get(key)
        seen.setdefault(key, i)
        s = site(n["chain"])
        if s not in site_index:
            site_index[s] = len(sites)
            sites.append({"site": s, "count": 0, "repeats_earlier": 0, "repeats_of_sites": {}, "first_node": i})
        g = sites[site_index[s]]
        g["count"] += 1
        if n["dup_of"] is not None:
            g["repeats_earlier"] += 1
            src = site(r["nodes"][n["dup_of"]]["chain"])
            g["repeats_of_sites"][src] = g["repeats_of_sites"].get(src, 0) + 1
        rows.append("\t".join(str(v) for v in [name, i, n["position"], s, " <- ".join(n["chain"]), n["left"][:16], n["right"][:16], n["out"][:16], "-" if n["dup_of"] is None else n["dup_of"]]))
    summary["runs"][name] = {
        "end": r["end"], "node_compressions": len(r["nodes"]), "sponges": [{"site": site(s["chain"]), "domain": s["domain"], "input_length": s["length"]} for s in r["sponges"]],
        "repeating_an_earlier_compression": sum(1 for n in r["nodes"] if n["dup_of"] is not None),
        "sites": sites,
    }
open("%s/%s-nodes.tsv" % (outdir, label), "w").write("\n".join(rows) + "\n")
json.dump(summary, open("%s/%s-summary.json" % (outdir, label), "w"), indent=1)
for name in order:
    s = summary["runs"][name]
    print(label, name, s["end"], "nodes", s["node_compressions"], "repeats", s["repeating_an_earlier_compression"], [(g["count"], g["repeats_earlier"]) for g in s["sites"]])
