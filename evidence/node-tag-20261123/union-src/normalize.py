#!/usr/bin/env python3
"""Normalize only generated Source comment prefixes; verify exact reconstruction."""
import hashlib
import pathlib
import re
import sys

raw, dest = map(pathlib.Path, sys.argv[1:3])
dest.mkdir(parents=True, exist_ok=True)
pattern = re.compile(rb"(?m)^(\s*Source: ')(/[^'\n]*?/src-roots)(/[^'\n]*', lines [^\n]*)$")
for name in ('TypesExternal.lean', 'Types.lean', 'FunsExternal.lean', 'Funs.lean'):
    data = (raw / name).read_bytes()
    matches = list(pattern.finditer(data))
    prefixes = {m.group(2) for m in matches}
    assert len(prefixes) <= 1
    # Generated Source lines must sit within nested Lean block comments.
    depth = 0
    pos = 0
    for m in matches:
        chunk = data[pos:m.start()]
        for token in re.finditer(rb'/\-|\-/', chunk):
            depth += 1 if token.group() == b'/-' else -1
            assert depth >= 0
        assert depth > 0, (name, m.start())
        pos = m.end()
    output = data
    if prefixes:
        prefix = next(iter(prefixes))
        output = pattern.sub(lambda m: m.group().replace(prefix, b'<SOURCE_TREE>'), data)
    if prefixes:
        assert output.replace(b'<SOURCE_TREE>', next(iter(prefixes))) == data
    else:
        assert output == data
    if prefixes:
        assert next(iter(prefixes)) not in output
    (dest / name).write_bytes(output)
    print(name, hashlib.sha256(data).hexdigest(), hashlib.sha256(output).hexdigest(), len(matches))
