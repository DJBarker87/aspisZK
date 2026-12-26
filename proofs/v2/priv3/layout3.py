"""Specialise the privacy model in a disjoint Lean namespace for the joint replay."""
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean436"
RANK = LEAN / "Pin3"
PIN = {s[4:-5]: h for h,s in (l.split() for l in (RANK/"sources.sha256").read_text().splitlines())}

def dimensions(key, text):
    dims = {8250:8246, 817:811, 2378:2366, 1634:1622, 414:426,
            29595:29591, 151520064:151520000, 525144:525080, 65334:65326, 522672:522608, 523824:523760}
    if key in {"P6/Joint", "P6/Layout", "Priv/P8/Batch", "Priv/P8/Offset",
               "Priv/P14/RealArith", "Priv/P15/FreeDisjoint", "LogUpPole"}:
        dims[207] = 213
    if key in {"ZK/Ranks", "P4/Minors", "P5/Matrices", "P6/Layout", "P6/Noise", "P6/Guard",
               "Priv/P10/Trace", "Priv/P10/Transform", "Priv/P10/Entries", "Priv/P12/Trace"}:
        dims[221] = 220
    if key == "Priv/P14/Instance":
        dims[2648] = 2636
    return re.sub(r'\b\d+\b', lambda m: str(dims.get(int(m[0]), m[0])) if len(m[0]) < 10 else m[0], text)

def rank_source(key):
    # Reuse the four committed matrices and all the entry checks verbatim.
    # Reconstruct the small layout edits, checking every byte before renaming.
    file = key + ".lean"
    p = RANK / "generated" / file
    if key == "Priv/P12/High": p = RANK / "High.lean"
    if p.exists():
        text = p.read_text()
    else:
        text = dimensions(key, (LEAN / file).read_text())
        if key == "P5/Matrices":
            text = text.replace("6144,4097,2048,6145,0,2048,6145,0", "6144,6145,6144,6145,2049,6144,6145,2049")
            text = text.replace("[1749]", "[725]").replace("r == 11 || ", "")
        if key == "P6/Free":
            text = text.replace("i = 11 ∨ i = 13 then 27", "i = 13 then 27 else if i = 11 then 23")
            text = text.replace("else 246", "else 242")
        if key == "P6/Minors":
            text = text.replace("| 2 | 45 | 49 | 50 => 7", "| 2 | 49 => 7")
            text = text.replace("| 44 | 48 => 8", "| 48 => 8")
            text = text.replace("| 46 => 6", "| 44 | 46 | 50 => 14\n  | 45 => 13")
        if key == "P6/Layout":
            def count(m):
                head, which, start, old = m.groups()
                def swap(r):
                    return sum((r >> (2*i) & 3) << (2*t) for i,t in enumerate([3,4,2,0,1]))
                added = {427, 444, 464, 475, 492, 512, 523}
                removed = {1018}
                delta = (sum(int(start) <= swap(r) < int(start)+16 for r in added)
                         - sum(int(start) <= swap(r) < int(start)+16 for r in removed))
                if which == "common":
                    delta = -sum(int(start) <= swap(r) < int(start)+16 for r in {1019})
                return head + str(int(old) + (delta if which == "active" else -delta if which == "inactive" else delta))
            text = re.sub(r'(private theorem (inactive|common|active)\d+ : count .*? (\d+) 16 = )(\d+)',count,text)
    if hashlib.sha256(text.encode()).hexdigest() != PIN[key]:
        raise ValueError("PIN-5 source mismatch " + key)
    return text

def rank_sources():
    return {key:rank_source(key) for key in PIN}

def part(s, *ranges):
    lines = s.splitlines()
    return ''.join('\n'.join(lines[a-1:b])+'\n' for a,b in ranges)
