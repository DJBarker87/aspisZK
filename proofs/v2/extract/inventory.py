"""Inventory Aeneas templates without editing the output."""
from collections import Counter
from pathlib import Path
import re
import sys

folder = Path(sys.argv[1])
for kind in ('Types', 'Funs'):
    counts = Counter()
    raw = (folder / (kind + 'External_Template.lean')).read_text()
    print(kind)
    for section in raw.split('/-- [')[1:]:
        name = section.split('\n', 1)[0].removesuffix(':').removesuffix(']')
        crate = name.split('::')[0]
        group = ('Aspis' if crate.startswith('aspis_') else
                 'SDK-runtime' if crate.startswith('solana_') else
                 'std' if crate in ('core', 'alloc', 'std') else 'other')
        for _ in re.finditer(r'^axiom\b', section, re.M):
            print(group, name, sep='\t')
            counts[group] += 1
    assert sum(counts.values()) == len(re.findall(r'^axiom\b', raw, re.M))
    print(dict(counts))
    body = (folder / (kind + '.lean')).read_text()
    for token in ('sorry', 'axiom', 'opaque'):
        print(token, len(re.findall(r'\b' + token + r'\b', body)))
