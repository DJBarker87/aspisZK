"""Fill five standard library slots in an isolated copy of the Aeneas template."""
from hashlib import sha256
from pathlib import Path
import re
import sys

path = Path(sys.argv[1]) / "AspisV2/FunsExternal.lean"
source = path.read_bytes()
assert sha256(source).hexdigest() == '55183fd49641edf1f4a36ee6ec2d7c0548d9fb0b4ceffaf8b793ae3399c96181'
text = source.decode()
definitions = {
    'Slice.Insts.CoreCmpPartialEqArray.' + op:
        f'fun s a => core.slice.cmp.PartialEqSlice.{op} cmpPartialEqInst s a.to_slice'
    for op in ('eq', 'ne')
}
definitions.update({
    'core.option.Option.Insts.CoreCmpPartialEqOption.eq': """
  fun a b => match a, b with
    | some x, some y => cmpPartialEqInst.eq x y
    | none, none => ok true
    | _, _ => ok false""",
    'core.option.Option.Insts.CoreOpsTry_traitTry.branch': """
  fun o => do
    let r ← core.option.Option.ok_or o ()
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | .Continue x => ok (.Continue x)
    | .Break _ => ok (.Break none)""",
    'core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual': """
  fun o => do
    let r ← core.option.Option.ok_or o ()
    let v ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame Unit) r
    match v with
    | .Ok x => ok (some x)
    | .Err _ => ok none""",
})
for name, body in definitions.items():
    pat = r'^axiom\s+(' + re.escape(name) + r'\b.*?)(?=\n\n)'
    text, n = re.subn(pat, lambda m: 'def ' + m[1] + ' := ' + body, text, flags=re.M|re.S)
    assert n == 1, name
path.write_text(text)
