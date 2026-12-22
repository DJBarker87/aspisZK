"""Cut the pinned terminal function after its copy evaluator and prove the cut by rfl."""
import argparse
from hashlib import sha256
from pathlib import Path
from terminal import part


def source(funs):
    data = funs.read_bytes()
    if sha256(data).hexdigest() != '6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8':
        raise ValueError('unexpected PIN-5 prover translation')
    raw = data.decode().split('def aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24\n',1)[1]
    typ, body = raw.split('  := do\n',1)
    before, rest = body.split('      let q4 ← Array.index_usize wide 12#usize',1)
    after, errors = rest.split('    | core.ops.control_flow.ControlFlow.Break residual',1)
    errors = errors.split('/--',1)[0]
    front = 'def front\n'+typ.split(' :\n  Result')[0]+"""
  (k : Array Quintic 7#usize → Array Quintic 24#usize → Quintic → Quintic →
      CopyPairTerminal24 → Result (core.result.Result Quintic Unit)) :
  Result (core.result.Result Quintic Unit) := do
"""+before+"""      k poseidon semantic h1_z h2_z copy
    | core.ops.control_flow.ControlFlow.Break residual"""+errors
    tail = """def suffix (alpha : Array Quintic 10#usize) (wide : Array Quintic 17#usize)
    (poseidon : Array Quintic 7#usize) (semantic : Array Quintic 24#usize) (h1_z h2_z : Quintic)
    (copy : CopyPairTerminal24) : Result (core.result.Result Quintic Unit) := do
      let q4 ← Array.index_usize wide 12#usize"""+after
    head = """import Horner8
namespace V2.Prover8.Term
open Aeneas Aeneas.Std AspisV2Prover V2.Sound Aeneas.Std.Result
open V2.ProverRefine2 V2.ProverRefine3
open aspis_core.field aspis_core.field.quintic aspis_statement.pool_v1.f5w24_terminal
open aspis_statement.pool_v1.f5w24_copy
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem canon_quintic_one : CanonF Quintic.ONE := by
  rw [Quintic.ONE]; unfold CanonF CanonM31; decide

theorem absF_one : absF Quintic.ONE = 1 := by
  rw [Quintic.ONE]; simp [absF, limb, absM31, eval5]
"""
    num = part("SelectorsRefine","theorem usize_size_ge","theorem usize_sub_val_le")
    eq = part("SelectorsRefine","private theorem equality_value_loop_refines","/-! ### 6.")
    eq = eq.replace("if_pos","ite_eq_left").replace("if_neg","ite_eq_right")
    outcome = part("ExecutionTotal","theorem outcome","theorem realised_loop")
    outcome = outcome.replace("theorem outcome","private theorem outcome {α : Type}")
    rand = part("TerminalRefine","private theorem z_rand_from_fn_refines","private theorem terminal_loop1")
    rand = rand.replace('private theorem','theorem')
    end = """
theorem cut (stmt : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (claims : Array (Array Quintic 30#usize) 3#usize)
    (pt : Array Quintic 10#usize) (wide : Array Quintic 17#usize) :
    terminal_f5w24 stmt claims pt wide = front stmt claims pt wide (suffix pt wide) := rfl

#print axioms cut
#print axioms equality_value_24_refines
#print axioms z_rand_from_fn_refines
end
end V2.Prover8.Term
"""
    return "\n".join([head,num,eq,outcome,rand,front,tail,end])


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("--check", action="store_true")
    p.add_argument("--funs", type=Path, default=Path("src/AspisV2Prover/Funs.lean"))
    args = p.parse_args()
    data = source(args.funs)
    if args.check:
        if data != args.output.read_text():
            raise SystemExit("suffix source differs")
    else:
        args.output.write_text(data)
