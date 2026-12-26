"""Factor the unpadded nodes out of all four PIN-5 attempt stages."""
from pathlib import Path
import re
from textwrap import indent, dedent
from hashlib import sha256

out = Path("src")
def read(name):
    return (out/(name+'.lean')).read_text()
def write(name, s):
    (out/(name+'.lean')).write_text(s)
def between(s,a,b):
    i=s.index(a)
    return s[i:s.index(b,i)]

s = read('Cut13')
frag = between(s,'        let i ← Array.index_usize','\ndef prove_opening13')
s = s.replace(frag, '        ok (core.result.Result.Ok («prefix»,mp,mp1,mp2,ranks))\n')
names = ['append_paths','prove_opening','commit_helpers','prove_f5w24_attempt']
def change(t):
    for n in names:
        t=t.replace(n+'13',n+'15')
    return t
s = change(s)
s,n = re.subn(r'\(\(alloc.vec.Vec Std.U8\) × \(Array Std.Usize\s+4#usize\)\)', 'PathData15', s)
assert n >= 4
s=s.replace('import Running','import Split13').replace('namespace AspisV2Prover',"""namespace AspisV2Prover
open alloc.vec
abbrev PathData15 := Vec U8 × Vec U8 × Vec U8 × Vec U8 × Array Usize 4#usize

def slots15 («prefix» mp mp1 mp2 : Vec U8) (ranks : Array Usize 4#usize) :
    Result Answer13 := do
"""+indent(dedent(frag),'  ')+"""
abbrev Pieces15 := core.result.Result PathData15 verifier.Error
def assemble15 : Pieces15 → Result Answer13
  | .Err e => .ok (.Err e)
  | .Ok (b,x,y,z,r) => slots15 b x y z r
""")
write('Paths15',s)

proof = read('Split13')
pre = """import Paths15
noncomputable section
namespace AspisV2Prover
open Aeneas Aeneas.Std
set_option maxRecDepth 4096
set_option maxHeartbeats 1450000

def Split15 (pre : Result Pieces15) (full : Result Answer13) :=
  full = Std.bind pre assemble15

private theorem same15 {B : Type _} {x : Result B}
    {k : B → Result Pieces15} {l : B → Result Answer13}
    (h : ∀ b, Split15 (k b) (l b)) :
    Split15 (Std.bind x k) (Std.bind x l) := by
  unfold Split15 at *
  rw [Std.bind_assoc]
  exact congrArg (Std.bind x) (funext h)

private theorem early15 (e : verifier.Error) :
    Split15 (.ok (.Err e)) (.ok (.Err e)) := by
  unfold Split15
  rw [bind_ok]
  rfl

"""
proof = between(proof,'local macro "advance13','private theorem early13') + proof[proof.index('local macro "exit13'):]
proof = change(proof.replace('Split13 aspis_coredigestDigest32Inst «public» hash','Split15'))
for n in names:
    proof = re.sub(r'f5w24_prover\.'+n+r'(?=\s)',n+'13',proof)
for n in ['same','early','exit','follow','advance','Split']:
    proof=proof.replace(n+'13',n+'15')
proof=proof.replace('  follow15 4\n  follow15 3\n  follow15 3\n  unfold Split15','  advance15 1 as u\n  unfold Split15')
write('NodeSplit15',pre+proof.replace('_split','_nodes'))

parts = (Path(__file__).resolve().parents[1]/'prover-refine5/WireAssemblyPart1.lean').read_text()
write('Slot15',"""import NodeSplit15
import Layout14
noncomputable section
namespace V2.Coupling.Fifteen
open Aeneas Aeneas.Std AspisV2Prover ProverRefine2 ProverRefine4
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
""" + between(parts,'private theorem usize_sub_wrap_eq','private theorem usize_eq_ok')
    + between(parts,'theorem vec_deref_val_w','/-! ### 2.')
    + between(parts,'theorem append_slot_refines','theorem exchange_line_val').split('/-')[0]
    + """
#print axioms append_slot_refines
end V2.Coupling.Fifteen
""")
