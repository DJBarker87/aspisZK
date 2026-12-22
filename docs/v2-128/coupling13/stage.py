"""Cut the PIN-5 translated attempt just before the certificate call.

The four intermediate definitions retain the original result type. On success
the first component is the prefix. Lean checks the cuts against the originals.
"""
from pathlib import Path
from hashlib import sha256
import os
import re

raw = (Path(os.environ['MAIN']) / 'src/AspisV2Prover/Funs.lean').read_bytes()
if sha256(raw).hexdigest() != '6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8':
    raise ValueError('prover translation')
src = raw.decode()
out = Path('src')
header = """import Running
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
noncomputable section
namespace AspisV2Prover
"""
defs = []
proofs = []
previous = ''
for name in ('append_paths','prove_opening','commit_helpers','prove_f5w24_attempt'):
    original = 'f5w24_prover.' + name
    start = src.index('def ' + original + '\n')
    body = src[start:src.index('\n/--',start)].strip()
    signature = body.split(' :\n  Result (core.result.Result')[0].split('\n',1)[1]
    args = ' '.join(re.findall(r'\((\w+|«\w+») :', signature))
    if not previous:
        a = body.index('let s3 := alloc.vec.Vec.deref prefix3')
        b = body.index('\n            | core.ops.control_flow.ControlFlow.Break', a)
        body = body[:a] + 'ok (core.result.Result.Ok (prefix3, ranks))' + body[b:]
    else:
        body,n = re.subn(r'f5w24_prover\.' + previous + r'(?=\s)',previous+'13',body)
        if n != (2 if name == 'commit_helpers' else 1):
            raise ValueError(name,n)
    defs.append(body.replace('def '+original, 'def '+name+'13',1))
    intro = f"""theorem {name}_split
{signature} :
    Split13 aspis_coredigestDigest32Inst «public» hash
      ({name}13 {args}) ({original} {args}) := by
  unfold {name}13 {original}
"""
    previous = name
    proofs.append(intro)
def save(name, text):
    (out/(name+'.lean')).write_text('\n'.join(line.rstrip() for line in text.splitlines())+'\n')
save('Cut13',header+'\n\n'.join(defs)+'\nend AspisV2Prover\n')
here = Path(__file__).resolve().parent
blocks = (here/'Split13.in').read_text().split('-- next theorem\n')
if len(blocks)!=5:
    raise ValueError('expected four proofs')
save('Split13',blocks[0]+''.join(a+b for a,b in zip(proofs,blocks[1:])))

# Generalise the certificate proof to arbitrary public statements and expose
# both written lengths. No fixture data enters the new conclusion.
preserve = (here.parent/'prover14/Preserve14.lean').read_bytes()
if sha256(preserve).hexdigest() != '88272df528746fa19396c59d328f175f7f9a161289c0da6f2759806060cb686d':
    raise ValueError('certificate proof')
c = preserve.decode().replace('namespace V2.Prover14','namespace V2.Prover13')
c = c[:c.index('attribute [local')] + c[c.index('namespace Back'):]
c = c.replace('open V2.Prover7.Withdrawal (stmt recovered statement master)',
              'open aspis_statement.pool_v1.f5w24_types')
c = c.replace('theorem preserves {H : Type}', 'theorem writes (stmt : PairForestTerminalStatement24) {H : Type}')
c = c.replace('out.val.take 64472 = s.val := by','''s.val.length = 64472 ∧ ∃ cert hints : List U8,
      cert.length = 480 ∧ hints.length = 420 ∧ out.val = s.val ++ cert ++ hints := by''')
c = c[:c.index('  rw [vh w')] + """
  have size := (copied hw).trans lh
  rw [l3] at size
  refine ⟨n,c.val,w.val,len,size,?_⟩
  rw [vh w ((copied hw).trans lh),UScalar.ofNatCore_val_eq,cval]
  have first : b2.val.take 64472 = s.val := by
    rw [pad,List.take_append_of_le_length (by rw [n]),List.take_of_length_le (by rw [n])]
  rw [first]
  have upto : (s.val ++ c.val).length = 64952 := by rw [List.length_append,n,len]; rfl
  exact congrArg (fun t => t ++ w.val) (by rw [← upto,List.take_left])

#print axioms writes
end Back
end
end V2.Prover13
"""
save('Writes13',c)
