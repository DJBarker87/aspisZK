"""Interpret the owning array iterator by its remaining elements."""
from hashlib import sha256
from pathlib import Path
import re
import sys

base = Path(sys.argv[1]) / "AspisV2Client"
path = base / "TypesExternal.lean"
source = path.read_bytes()
assert sha256(source).hexdigest() == '1498fe81ba7e2469efd0166d2e9a8a61a9f3b792fb7174390dfccf4a2f2d5606'
old = 'axiom core.array.iter.IntoIter (T : Type _) (N : Std.Usize) : Type'
assert source.decode().count(old) == 1
path.write_text(source.decode().replace(old,
    'def core.array.iter.IntoIter (T : Type) (_N : Std.Usize) : Type := List T'))

path = base / "FunsExternal.lean"
text = path.read_text()
for name, body in {
    'Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter': 'fun a => ok a.val',
    'core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next': """
  fun it => match (it : List T) with
    | [] => ok (none, it)
    | x :: xs => ok (some x, xs)""",
}.items():
    pattern = r'^axiom\s+(' + re.escape(name) + r'\b.*?)(?=\n\n)'
    text, n = re.subn(pattern, lambda m: 'def ' + m[1] + ' := ' + body, text, flags=re.M|re.S)
    assert n == 1, name
path.write_text(text)
