"""Factor the single iteration of each translated range loop. Lean checks the factorisation."""
import hashlib
from pathlib import Path
from textwrap import indent, dedent

root = Path(__file__).resolve().parent.parent
raw = (root / "xclient/raw/AspisV2Client/Funs.lean").read_bytes()
assert hashlib.sha256(raw).hexdigest() == "dd53cea737fcbf5d69d37506cb7166d2fb2ab2134fe8bfe9b5cf02dce7a83d6c"
print("""import Interval
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
abbrev Roots := alloc.vec.Vec (Array U8 32#usize)
abbrev Output := alloc.vec.Vec U8
abbrev Channels := Array (alloc.vec.Vec speed_kernels.m31_simd.M31x4) 4#usize
abbrev Block := BlockDomainF5 × Output × Channels ×
  alloc.vec.Vec speed_kernels.m31_simd.M31x4 × Roots × Roots × Output
""")
for name, suffix, typ, parts, args in [
    ("inner", "c1_subtrees_range_24_loop0_loop0", "Roots × Output", "v1 out", "i iter v v1 out"),
    ("c1", "c1_subtrees_range_24_loop0", "Block", "bdf v1 a v2 v3 v4 out",
     "i iter n v bdf v1 a v2 v3 v4 salt_seed c1_packed n1 subtrees_per_block out"),
    ("c2", "c2_subtrees_range_24_loop0", "Block", "bdf v1 a v2 v3 v4 out",
     "i iter n v bdf v1 a v2 v3 v4 salt_seed c2_packed n1 subtrees_per_block out"),
    ("folded", "folded_subtrees_range_24_loop", "WorkerScratch24 × Output",
     "ws out", "iter ws salt_seed q1_packed active_subtrees out"),
]:
    body = raw.decode().split("def f5w24_prover."+suffix+".body\n", 1)[1].split("\n\n", 1)[0]
    params = body.split("(iter :", 1)[0].rstrip()
    index, branch = body.split("| some ", 1)[1].split(" =>\n", 1)
    assert branch.endswith("))") and branch.count("ok (cont (iter1,") == 1
    step = indent(dedent(branch[:-1].replace("ok (cont (iter1,", "ok (")), "  ")
    call = args.replace("iter","{ start := lo, «end» := hi }")
    fixed = " ".join(w for w in args.split() if w != "iter" and w not in parts.split())
    state = ", ".join(parts.split())
    print(f"""
section
variable
{params}

def {name}Step ({index} : Usize) (s : {typ}) : Result ({typ}) := do
  let ({state}) := s
{step}

def {name}Run (lo hi : Usize) (s : {typ}) : Result ({typ}) :=
  let ({state}) := s
  {suffix} {call}

theorem {name}Iter : Iterates ({name}Run {fixed}) ({name}Step {fixed}) where
  empty := by
    intro lo s
    obtain ⟨{state}⟩ := s
    unfold {name}Run {suffix}
    dsimp only
    rw [loop.eq_1]
    simp only [{suffix}.body, ended, uncurry, bind_ok]
  next := by
    intro lo hi lt s
    obtain ⟨{state}⟩ := s
    unfold {name}Run {suffix}
    dsimp only
    rw [loop.eq_1]
    simp only [{suffix}.body, more lo hi lt, {name}Step, uncurry, bind_ok, Std.bind_assoc, lift]

theorem {name}Split (lo mid hi : Usize) (l : lo.val ≤ mid.val) (r : mid.val ≤ hi.val)
    (s : {typ}) :
    {name}Run {fixed} lo hi s =
      Std.bind ({name}Run {fixed} lo mid s) ({name}Run {fixed} mid hi) :=
  split ({name}Iter {fixed}) lo mid hi l r s

#print axioms {name}Split
end""")
print("end V2.ClientProof.Interval")
