"""Generate a separate Lean namespace for the B3 rank and guard lemmas."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys
from certs import ROOT, layout, z

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT/"priv3"))
from layout3 import PIN, rank_source


def specialise(key, s, links):
    if key == "P5/Matrices":
        s = s[:s.index("  [", s.index("def active"))] + "  "+str(z.ACTIVE)+s[s.index("\n\ndef inactive"):]
    if key == "P6/Minors":
        s = s.replace("2 | 45 | 49", "2 | 49").replace("44 | 48", "48").replace("46 | 50", "44 | 45 | 46 | 50")
    if key == "P6/Layout":
        def count(m):
            head, which, start = m.groups()
            n = sum(z.I[int(start):int(start)+16])
            return head + str(n if which == "inactive" else 16-n)
        s = re.sub(r'(private theorem (inactive|active)\d+ : count .*? (\d+) 16 = )\d+', count, s)
    if key == "Priv/P12/WeightsTable":
        rows = [z.I, *z.weights(0)]
        values = [sum(43**k*v[j] for k,v in enumerate(rows)) % z.P for j in z.J]
        start = s.index("  [", s.index("def table"))
        end = s.index("\n\ndef fetch")
        s = s[:start] + ",\n".join("  "+str(values[i:i+64]) for i in range(0,1024,64))+"]"+s[end:]
    if key == "Pin3/Layout":
        s = "import b3model.Base\n" + s[:s.index("/-- For masking")] + "def links := edgesB3" + s[s.index("\n\ndef occupied"):]
        for i in range(0,138,8):
            bits = 0
            for _,_,_,r,_,_,t,_,_ in links[i:i+8]:
                bits |= (1 << r) | (1 << t)
            s = re.sub(rf"Checked \(segment {i} \d+\) 0x\w+",f"Checked (segment {i} {min(8,138-i)}) {bits:#x}",s)
        s = s.replace("length = 139","length = 138").replace("by rw [links, List.length_append, length_edges]; exact rfl","countB3")
    dims = {813:811, 2370:2366, 1626:1622, 422:426}
    if key in ("P6/Joint", "P6/Layout", "Priv/P8/Batch", "Priv/P8/Offset"):
        dims[211] = 213
    s = re.sub(r"\b\d{3,4}\b",lambda m: str(dims.get(int(m[0]),m[0])),s)
    # The two newly inactive rows require four more base draws each.
    for old, new in [(21345,21353),(29591,29599),(151520000,151520128),(525080,525208)]:
        s = re.sub(rf"\b{old}\b", str(new), s)
    return re.sub(r"\bZK\b", "ZK5", s)


def stage(src, check):
    links = layout()
    jobs = {}
    def visit(key):
        if key in jobs:
            return
        path = src/"Rank5"/(key+".lean")
        if key == "Product":
            visit("Priv/P11/Chunk")
            s = (HERE/"Product.lean").read_text()
        elif key in ["Priv/P11/"+x for x in ("D","Mask","Trace","Helper")]:
            visit("Product")
            s = path.read_text()
            assert "theorem identity" in s and "norm_num" not in s and "simp" not in s
            assert all(int(n) <= 8 for n in re.findall(r"band \d+ lhs rhs \d+ (\d+) = true := by decide",s))
        else:
            def imp(m):
                child = m[1].replace(".","/")
                if child in PIN and "namespace V2.ZK" in rank_source(child):
                    visit(child)
                    return "import Rank5."+m[1]
                return m[0]
            s = rank_source(key)
            s = re.sub(r"^import ([\w.]+)", imp, s, flags=re.M)
            s = specialise(key, s, links).replace("import Rank5.ZK5.", "import Rank5.ZK.")
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",s), key
        if check:
            assert path.read_text() == s, key
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(s)
        jobs[key] = sha256(s.encode()).hexdigest()
    for key in ["Priv/P11/"+x for x in ("Mask","Trace","Helper","D")] + ["Pin3/Layout","Pin3/Ranks"]:
        visit(key)
    order = "".join(f"{h}  src/Rank5/{key}.lean\n" for key,h in jobs.items())
    manifest = src.parent/"rank.sha256"
    if check:
        assert manifest.read_text() == order
    else:
        manifest.write_text(order)
    print(len(jobs), "rank modules", sha256(order.encode()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("src", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    stage(args.src, args.check)
