"""Render the mathematical constants from the width-24 overlay."""
import argparse
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))
import f5w24_statement as source


def render():
    parts = ['''import P4.Exact

namespace V2.Sound.IOP.Payment

structure Endpoint where
  r : ℕ
  slot : ℕ
  start : ℕ
  width : ℕ

structure Edge where
  kind : ℕ
  level : ℕ
  src : Endpoint
  dst : Endpoint
''']
    def values(name, rows):
        body = ',\n    '.join(str(row) for row in rows)
        parts.append(f'def {name} : List (List ℕ) :=\n  [{body}]\n')
    values('fullConstants', source.EXTERNAL_INITIAL_24 + source.EXTERNAL_FINAL_24)
    values('emptyRoots', source.compute_empty_roots_24())
    assert source.INTERNAL_24 and len(source.INTERNAL_24) == 22
    parts.append(f'def partialConstants : List ℕ :=\n  {source.INTERNAL_24}\n')
    patterns = [(0,24),(0,10),(1,10),(2,10),(10,10),(10,4),(0,6),
                (0,1),(1,1),(2,1),(6,1),(10,1),(12,1)]
    def endpoint(r, slot, pattern):
        start, width = patterns[pattern]
        return f'⟨{r},{slot},{start},{width}⟩'
    edges = []
    for i, (tag, kind, level, a, s, u, b, t, v) in enumerate(source.build_copy_schedule_24()['links']):
        assert tag == 0x44000000+i and patterns[u][1] == patterns[v][1]
        edges.append(f'⟨{kind},{level},{endpoint(a,s,u)},{endpoint(b,t,v)}⟩')
    parts.append('def edges : List Edge :=\n  ['+',\n   '.join(edges)+']\n')
    parts.append('''set_option maxRecDepth 2048 in
theorem length_edges : edges.length = 133 := by decide

def edge (i : Link) : Edge := edges[i.val]'(by rw [length_edges]; exact i.isLt)

#print axioms length_edges
end V2.Sound.IOP.Payment
''')
    return '\n'.join(parts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    dest = Path(__file__).with_name('Parameters.lean')
    if parser.parse_args().check:
        if dest.read_text() != render():
            raise SystemExit('Parameter table differs from the overlay')
    else:
        dest.write_text(render())
