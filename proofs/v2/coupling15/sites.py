"""Select the exact SHA-256 inputs in the two PIN-5 translations."""
from pathlib import Path
from hashlib import sha256
import os
from textwrap import dedent, indent

v = Path(__file__).resolve().parents[1]
def body(package, name):
    raw = (Path(os.environ["MAIN"])/"src"/package/"Funs.lean").read_bytes()
    assert any(line.startswith(sha256(raw).hexdigest()) and line.endswith('/'+package+'/Funs.lean')
               for line in (v/'pin18/pin18-raw-lean.sha256').read_text().splitlines())
    s = raw.decode()
    i = s.index('def '+name+'\n')
    return s[i:s.index('\n/--',i)]

pool = 'AspisV2Pool'
carrier = body(pool,'pair_forest.check_delivery_carrier_bytes_v1')
i = carrier.index('                            let h ← solana_sha256_hasher.hashv s7')
dispatch = carrier[:i].replace('pair_forest.check_delivery_carrier_bytes_v1','inspect15')
dispatch = dispatch.replace('core.result.Result Unit','core.result.Result (Slice (Slice U8))')
dispatch += '                            ok (core.result.Result.Ok s7)\n'
end = indent(dedent(carrier[i:]),'  ')
binding = body(pool,'pair_forest_w24.binding_24')
i = binding.index('    lift (Array.to_slice\n      (Array.make 28#usize')
j = binding.index('  let s1 ←',i)
tag = binding[i:j].strip()[5:]
adapter = body("AspisV2","r1_pool_adapter_w24.binding_24")
assert tag in adapter
Path('src/Sites15.lean').write_text("""import Campaign14
open Aeneas Aeneas.Std Result ControlFlow Error
noncomputable section
namespace AspisV2Pool
set_option linter.unusedVariables false
set_option linter.style.whitespace false
def tag15 : Slice U8 :=
  """+tag+'\n\n'+dispatch+"""
abbrev Check15 := Result (core.result.Result Unit solana_program_error.ProgramError)
def check15 (expected_digest : Array U8 32#usize) (s7 : Slice (Slice U8)) : Check15 := do
"""+end+"""
end AspisV2Pool
""")
