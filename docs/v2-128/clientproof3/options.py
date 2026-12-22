"""Interpret the two Rust Option operations in the client library template."""
from hashlib import sha256
from pathlib import Path
import re
import sys

path = Path(sys.argv[1]) / "AspisV2Client/FunsExternal.lean"
source = path.read_bytes()
assert sha256(source).hexdigest() == '697606ff7745b4306af6189d5adb90fec48b28c805be04174a6fe8ef49632367'
text = source.decode()
# Equality follows refine/library.py. On Some, and_then calls the original
# translated closure, including its checked addition and failure behaviour.
for name, body in {
    'core.option.Option.and_then': """
  fun o f => match o with
    | none => ok none
    | some x => opsfunctionFnOnceFTupleTOptionInst.call_once f x""",
    'core.option.Option.Insts.CoreCmpPartialEqOption.eq': """
  fun a b => match a, b with
    | some x, some y => cmpPartialEqInst.eq x y
    | none, none => ok true
    | _, _ => ok false""",
}.items():
    pattern = r'^axiom\s+(' + re.escape(name) + r'\b.*?)(?=\n\n)'
    text, count = re.subn(pattern, lambda m: 'def ' + m[1] + ' := ' + body, text, flags=re.M|re.S)
    assert count == 1, name
path.write_text(text)
