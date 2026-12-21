"""Instantiate the two-lane copy argument with the B3 payment equations."""
import argparse
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def replace_words(s, mapping):
    return re.sub(r"\b("+"|".join(mapping)+r")\b", lambda m: mapping[m[0]], s)


def source(key):
    s = (ROOT/"model/Bridge"/(key+".lean")).read_text()
    # Keep all declarations distinct from the D1 imports of b3model.
    s = s.replace("model.Bridge.", "Rank5.Copy.").replace("Pin3", "B3Copy")
    s = replace_words(s, {k:k.replace("3","5") for k in
        ("Link3","Links3","LogUp3","CopyTests3","copy_links3")})
    s = s.replace("139","138")
    if key == "LogUp":
        s = s.replace("(safe : Safe D m w p)", "(safe : ¬ lost m D.e D.nodes .copy (msg D m w p .copy) (w .copy))")
        s = s.replace("apply safe .copy","apply safe")
    if key == "Air":
        s = s.replace("import model.SpendRelation","import b3model.Values\nimport Rank5.Pin3.Layout")
        s = s[:s.index("def edges")] + """abbrev inactive := V2.ZK5.Concrete.inactive
variable (s : Statement)

""" + s[s.index("theorem constant"):]
        s = s[:s.index("def difference")] + s[s.index("def slots"):]
        s = s[:s.index("/- The fixed")] + s[s.index("def rows"):]
        s = s[:s.index("def relation")] + s[s.index("attribute [local irreducible] lanes"):]
        s = s.replace("attribute [local irreducible] links difference","").replace("copyLane allZero perm","copyLane perm")
        s = s.replace("exact ite_eq_left h", """apply ite_eq_left
  intro i on
  exact h i (by simp only [links, mem_filter, mem_univ, on, and_self])""")
        s = s.replace(" + offset i e k", "")
        s = s.replace("#print axioms distinct", "#print axioms distinctB3")
    if key == "Schedule":
        # The 20 append pairs begin at index 20. One link per pair is off.
        s = re.sub(r"\b21\s*\+", "20 +", s)
        s = replace_words(s, {"119":"118","118":"117","2856":"2832",
                              "516":"512","279":"277","278":"276","237":"235"})
        s += "\n#print axioms V2.Sound.IOP.Payment.B3Copy.compareBound\n"
        s += "#print axioms V2.Sound.IOP.Payment.B3Copy.numeratorBound\n"
    if key == "Degree":
        s = s[:s.index("theorem sentinelD")] + s[s.index("theorem paymentD3"):]
        s = s[:s.index("  fun k => branch")] + """  paymentDB3 s r (widen a (by decide)) b (widen c (by decide))

""" + s[s.index("variable (s : Statement)"):]
        s = s.replace("((h _).add (const _)).right", "(h _).right").replace("#print axioms Degree.sentinelD\n","")
    if key != "LogUp":
        names = "edge edges enabled pattern tag lanes payment".split()
        s = replace_words(s, {**{k:k+"B3" for k in names}, "length_edges":"countB3",
                              "relation":"baseB3","allZero":"differenceB3","distinct":"distinctB3"})
        s = s.replace(".enabledB3", ".enabled").replace("enabledB3 :=", "enabled :=")
        s = re.sub(r"^attribute \[local irreducible\].*$", lambda m: m[0].replace(" inactive",""), s, flags=re.M)
    return s


def stage(src, check):
    lines = []
    for key in ("LogUp","Air","Schedule","Copy","Terminal","Degree","Total"):
        p = src/"Rank5/Copy"/(key+".lean")
        s = source(key)
        assert not re.search(r"\b(sorry|axiom|admit|native_decide)\b",s)
        if check:
            assert p.read_text() == s
        else:
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_text(s)
        lines.append(sha256(s.encode()).hexdigest()+"  src/Rank5/Copy/"+p.name+"\n")
    path = src.parent/"copy.sha256"
    if check:
        assert path.read_text() == "".join(lines)
    else:
        path.write_text("".join(lines))


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("src", type=Path)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    stage(args.src, args.check)
