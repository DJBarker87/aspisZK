"""Check ordered body tokens independently of the history generator.

After undoing the Plan primitives and reinstating dictionary arguments,
compare against the emitted source, including control-flow and data tokens.
Only whitespace and the type annotation for pts are immaterial here.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys

DICT = "aspis_coredigestDigest32Inst"
METHODS = {"askDigest": DICT + ".digest", "askInto": DICT + ".digest_into"}
LOCAL = {"Plan.repeatLoop": "loop", "pure": "ok", "sha": DICT}
IDENT = re.compile(r"[\w.]+|[^\s]")


def bodies(source):
    for match in re.finditer(r"^def\s+(\S+)(.*?)(?=\n\n)", source, re.M | re.S):
        head, sep, body = match[2].partition("  := do\n")
        if sep:
            yield match[1], head, body


def check(src):
    source = (src / "AspisV2/Funs.lean").read_bytes()
    if sha256(source).hexdigest() != "d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1":
        raise ValueError("wrong Funs.lean")
    emitted = {name: body for name, sig, body in bodies(source.decode())
               if name.startswith("aspis_r1_cost_probe.f5w24_") and DICT in sig
               and not name.endswith(".call_once")}
    inverse = {name.split(".", 2)[2].replace(".", "_"): name for name in emitted}
    if len(emitted) != 48 or len(inverse) != len(emitted):
        raise ValueError(list(emitted))
    seen = set()
    calls = 0
    for index in range(1, 49):
        name, _, body = next(bodies((src / f"Observe{index}.lean").read_text()))
        original = inverse[name]
        if original in seen:
            raise ValueError(original)
        seen.add(original)
        body = body.replace("let pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize :=",
                            "let pts :=")
        restored = []
        for token in IDENT.findall(body):
            if token in inverse:
                restored.extend([inverse[token], DICT])
            elif token in METHODS:
                restored.append(METHODS[token])
                calls += 1
            else:
                restored.append(LOCAL.get(token, token))
        expected = IDENT.findall(emitted[original])
        if restored != expected:
            raise ValueError(f"observation differs in {original}")
    if seen != set(emitted) or calls != 44:
        raise ValueError("incomplete observation set")
    print(f"Matched {len(seen)} bodies with {calls} digest expressions.")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
