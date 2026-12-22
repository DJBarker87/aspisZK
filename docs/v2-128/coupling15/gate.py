"""Split the translated computation immediately before the two rank tests."""
from pathlib import Path
from textwrap import dedent, indent

root = Path('src')
s = (root/'Paths15.lean').read_text()
head = s[:s.index('abbrev PathData15')].replace('import Split13','import NodeSplit15')
body = s[s.index('def prove_opening15'):]
start = body.index('        let b ← f5w24_rank.hiding_rank_f5')
yes = body.index('            let i3 ← f5w24_format.OFF_CERTIFICATE',start)
end = body.index('\n          | core.ops.control_flow.ControlFlow.Break',yes)
stop = body.index('        else ok (core.result.Result.Err verifier.Error.Rejected)',end)
stop = body.index('\n',stop)
tail = indent(dedent(body[yes:end]),'          ')
code = body[:start]+"""        ok (core.result.Result.Ok (Gate15.mk ranks d12 d13 val val2 (fun _ => do
"""+tail.rstrip()+')))'+body[stop:]
code = code.replace('PathData15','Gate15')
# Keep the return type of the continuation unchanged.
code = code.replace(tail.rstrip().replace('PathData15','Gate15'),tail.rstrip())
def rename(t):
    for name in ['prove_opening','commit_helpers','prove_f5w24_attempt']:
        t = t.replace(name+'15',name+'Gate')
    return t

(root/'Gate15.lean').write_text(head+"""
structure Gate15 where
  ranks : Array Usize 4#usize
  a : aspis_core.field.decic.Decic
  b : aspis_core.field.decic.Decic
  w : f5w24_weights.PointWeightsF5W24
  q : Array U32 21#usize
  next : Unit → Result Pieces15

abbrev Checkpoint15 := core.result.Result Gate15 verifier.Error
def resume15 : Checkpoint15 → Result Pieces15
  | .Err e => .ok (.Err e)
  | .Ok g => do
    let test ← f5w24_rank.hiding_rank_f5 g.ranks g.a g.b
    if test then
      let s ← lift (Array.to_slice g.q)
      let r ← f5w24_rank.trace_guard_w24 g.w s 3#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => g.next ()
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          PathData15 (core.convert.FromSame verifier.Error) residual
    else ok (core.result.Result.Err verifier.Error.Rejected)

"""+rename(code))

p = (root/'NodeSplit15.lean').read_text()
p = p[:p.index('theorem append_paths_nodes')]+p[p.index('theorem prove_opening_nodes'):]
p = p.replace('import Paths15','import Gate15').replace('Result Pieces15','Result Checkpoint15')
p = p.replace('Result Answer13','Result Pieces15').replace('assemble15','resume15')
p = rename(p)
for n in ['prove_opening','commit_helpers','prove_f5w24_attempt']:
    p = p.replace(n+'13',n+'15')
p = p[:p.index('  advance15 8 as b')]+"""  advance15 7 as r
  unfold Split15
  rw [bind_ok]
  rfl

"""+p[p.index('theorem commit_helpers_nodes'):]
for n in ['advance','follow','same','early','exit','Split']:
    p = p.replace(n+'15',n+'Gate')
p = p.replace('#print axioms append_paths_nodes\n','').replace('_nodes','_gate')
(root/'GateSplit15.lean').write_text(p)
