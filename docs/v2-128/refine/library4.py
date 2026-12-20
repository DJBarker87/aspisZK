"""Implement four more slots after library.py, in a separate emission copy."""
from hashlib import sha256
from pathlib import Path
import re
import sys

path = Path(sys.argv[1]) / 'AspisV2/FunsExternal.lean'
source = path.read_bytes()
assert sha256(source).hexdigest() == 'ba86a34a4948ed7fda35c96a69ba1240c9ac4a52692f5894ad236b4a70b7e29e'
text = source.decode()
helpers = """
def verifierMap {T : Type _} {F : Type _} {U : Type _} (f : core.ops.function.FnMut F T U) :
    List T → F → Result (List U)
  | [], _ => ok []
  | x :: xs, state => do
    let pair ← f.call_mut state x
    let rest ← verifierMap f xs pair.2
    ok (pair.1 :: rest)

def verifierChunks {T : Type _} (s : Slice T) (n : Usize) :
    Slice (Array T n) × Slice T :=
  let count := s.val.length / n.val
  let chunk := fun i : Fin count =>
    Array.make n ((s.val.drop (i.val*n.val)).take n.val) (by
      have h := Nat.le_trans (Nat.mul_le_mul_right n.val i.isLt) (Nat.div_mul_le_self s.val.length n.val)
      rw [Nat.succ_mul] at h
      rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)])
  (Slice.from (List.ofFn chunk) (by
     rw [List.length_ofFn]
     exact Nat.le_trans (Nat.div_le_self _ _) s.property),
   Slice.from (s.val.drop (count*n.val)) (by
     rw [List.length_drop]
     exact Nat.le_trans (Nat.sub_le _ _) s.property))

"""
text = text.replace("open AspisV2\n", "open AspisV2\n" + helpers, 1)
definitions = {
    'core.array.Array.map': """
  fun a initial => do
    let xs ← verifierMap opsfunctionFnMutFTupleTUInst a.val initial
    if h : xs.length = N.val then ok (Array.make N xs h) else fail .panic""",
    'core.slice.Slice.as_chunks': """
  fun s => if N.val = 0 then fail .panic else ok (verifierChunks s N)""",
    'alloc.vec.Vec.as_slice': 'fun v => ok (alloc.vec.Vec.deref v)',
    # Only the scratch vector of arrays of five u64s is dropped by the verifier.
    'core.mem.drop': 'fun _ => ok ()',
}
for name, body in definitions.items():
    pat = r'^axiom\s+(' + re.escape(name) + r'\b.*?)(?=\n\n)'
    text, count = re.subn(pat, lambda m: 'def ' + m[1] + ' := ' + body, text, flags=re.M|re.S)
    assert count == 1, name
path.write_text(text)
