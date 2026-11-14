#!/usr/bin/env python3
"""Lane F3: a deterministic seeded sample of REJECTED mutants from the round gate's mutant corpus.

The corpus is the deployed-settings output of one_tx_mutants (round nx6, rounds/nx6/mutants-deployed.txt): one line
per corrupted proof, "<operation> <mutant name> <verdict> <marks>". Mutants whose verdict is Ok are left out. For each
operation and each rejection class, `per_class` mutants are drawn with random.Random(seed).sample from the class in
corpus order. The corpus's proof-hash header lines are copied so the harness can check its packed proofs.

usage: f3_select_mutants.py <mutants-deployed.txt> <seed> <per_class> <out.tsv>
"""
import random
import sys

src, seed, per, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
lines = open(src).read().splitlines()
headers = [l for l in lines if l.startswith("#")]
classes = {}
for l in lines:
    if not l or l.startswith("#"):
        continue
    w = l.split(" ")
    op, verdict = w[0], w[-2]
    name = " ".join(w[1:-2])
    if verdict == "Ok":
        continue
    classes.setdefault((op, verdict), []).append(name)
rng = random.Random(seed)
rows = []
for key in sorted(classes):
    for name in rng.sample(classes[key], min(per, len(classes[key]))):
        rows.append((key[0], name, key[1]))
with open(out, "w") as f:
    for h in headers:
        f.write(h + "\n")
    f.write("# sample: seed %d, %d per (operation, rejection class), classes %s\n" % (seed, per, " ".join("%s/%s:%d" % (k[0], k[1], len(v)) for k, v in sorted(classes.items()))))
    for r in rows:
        f.write("\t".join(r) + "\n")
print("%d mutants from %d classes" % (len(rows), len(classes)))
