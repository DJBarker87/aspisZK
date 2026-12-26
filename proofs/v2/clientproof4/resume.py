"""Separate each translated continuation immediately before building secrets."""
from pathlib import Path
import hashlib
import os
from textwrap import dedent, indent

v2 = Path(__file__).resolve().parents[1]
print("""import ClientPrefix
import ClientReady
noncomputable section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.proofs false
set_option pp.maxSteps 150
""")
for client in [True,False]:
    name = 'Client' if client else 'Prover'
    base = v2/'xclient/raw' if client else Path(os.environ['PIN5_BASE'])/'src'
    path = base/('AspisV2'+name)/'Funs.lean'
    sha = ('dd53cea737fcbf5d69d37506cb7166d2fb2ab2134fe8bfe9b5cf02dce7a83d6c' if client else
           '16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267')
    assert hashlib.sha256(path.read_bytes()).hexdigest() == sha
    fn = 'ProverSessionC1.start_attempt' if client else 'prove_f5w24_attempt'
    src = path.read_text().split('def f5w24_prover.'+fn+'\n')[1].split('\n\n')[0]
    before = src.split('  (seed :')[0]
    after = src.split('  (seed : Array Std.U8 32#usize)')[1].split('  := do')[0]
    tail = src[src.index('    let attempt ←'):src.rindex('\n  | core.ops.control_flow.ControlFlow.Break')]
    print(f"""namespace AspisV2{name}
def f5w24_prover.resume
{before}  (val : alloc.vec.Vec U8) (inputs : V2.ClientProof.Seeded.Inputs){after}  := do
  let (a,a1,ctx_bytes,binding,a2,a3) := inputs
  let context ← aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1 a a1
{indent(dedent(tail),'  ')}
end AspisV2{name}""")
    abs = 'ClientProof.Shared' if client else 'Coupling'
    print(f"""namespace V2
open Lean
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let _ ← ({abs}.abstractHash ``AspisV2{name}.f5w24_prover.resume
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {{}}
end V2""")
    prefix = ('ClientHash.' if client else 'OpenHash.')+'AspisV2'+name+'.f5w24_prover.'
    args = 's t' if client else '(pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi ()'
    params = '' if client else '(lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)'
    encoded = 's' if client else '(statement s)'
    print(f"""namespace V2.ClientProof.Seeded
open Coupling Sound.RO Sound.RO.Exchange ProverRefine2 AspisV2{name}

theorem factor{name} (H : MultiRho3.Hash) (s : CPublic) (t : CTrace)
    {params} (seed : Block) (v : alloc.vec.Vec U8)
    (enc : {encoded}.encode_public_bytes = .ok (.Ok v)) :
    {prefix}{fn} (host H) (fast H) {args} seed =
      Std.bind (from{name} H v seed) ({prefix}resume (host H) (fast H) {args} v) := by
  unfold {prefix}{fn}
  rw [enc,bind_ok]
  conv =>
    rhs
    simp only [from{name},lift,bind_ok,Std.bind_assoc]
  delta {prefix}resume
  simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    lift,bind_ok,uncurry]
  rfl

#print axioms factor{name}
end V2.ClientProof.Seeded""")
