"""Expose the two computed vectors before the final writes in the PIN-5 builder."""
from pathlib import Path
from hashlib import sha256
import os
from textwrap import dedent, indent

p = Path(os.environ["MAIN"])/"src/AspisV2Prover/Funs.lean"
assert sha256(p.read_bytes()).hexdigest() == "16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267"
raw = p.read_text()
name = 'f5w24_one_tx.build_certificate_and_hints_f5'
i = raw.index('def '+name+'\n')
src = raw[i:raw.index('\n/--',i)]
a = src.index('                      let i11 ←')
b = src.index('                    | core.ops.control_flow.ControlFlow.Break', a)
ty = '(alloc.vec.Vec Std.U8)'
fields = (src[:a].replace(name+'\n','materials15\n',1)
          + '                      ok (core.result.Result.Ok (buf2, cert1, val1))\n' + src[b:])
fields = fields.replace(ty, 'Materials15')
assert fields.count('Materials15') == 9
out = """import Writes13
open Aeneas Aeneas.Std Result ControlFlow Error
noncomputable section
namespace AspisV2Prover
set_option linter.unusedVariables false
set_option linter.style.whitespace false
open alloc.vec
abbrev Materials15 := Vec U8 × Vec U8 × Vec U8
""" + fields + """
def write15 (i1 : Usize) (buf2 cert1 val1 : Vec U8) :
    Result (core.result.Result (Vec U8) verifier.Error) := do
""" + indent(dedent(src[a:b]),'  ') + """
end AspisV2Prover
"""
Path('src/Materials15.lean').write_text(out)
