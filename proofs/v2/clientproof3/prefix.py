"""Extract the two prefixes after successful public encoding and before reservation."""
import hashlib
from pathlib import Path
import os

client = Path(__file__).resolve().parents[1] / 'xclient/raw/AspisV2Client/Funs.lean'
prover = Path(os.environ['PIN5_BASE']) / 'src/AspisV2Prover/Funs.lean'
print("""import Sessions
import Encoding
noncomputable section
namespace V2.ClientProof.Seeded
open Aeneas Aeneas.Std Coupling Sound.RO Sound.RO.Exchange ProverRefine2
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
abbrev Inputs := Block × Block × Array U8 81#usize × Block × Block × Block
variable (H : MultiRho3.Hash)
""")
for path, name, fn, sha in [
    (client, 'Client', 'ProverSessionC1.start_attempt', 'dd53cea737fcbf5d69d37506cb7166d2fb2ab2134fe8bfe9b5cf02dce7a83d6c'),
    (prover, 'Prover', 'prove_f5w24_attempt', '16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267')]:
    assert hashlib.sha256(path.read_bytes()).hexdigest() == sha
    source = path.read_text().split('def f5w24_prover.'+fn+'\n')[1]
    start = source.index('    let s := alloc.vec.Vec.deref val')
    part = source[start:source.index('    let attempt ←', start)]
    print(f'open AspisV2{name} in')
    print(f'def from{name} (val : alloc.vec.Vec U8) (seed : Block) : Result Inputs := do')
    if name == 'Client':
        inst = 'f5w24_prover.Host.Insts.Aspis_coreDigestDigest32'
        assert part.count(inst) == 5
        part = part.replace(inst+'.digest', 'digest.digest').replace(inst, 'digest')
        print('    let digest := ClientHash.AspisV2Client.'+inst+' (host H) (fast H)')
    else:
        print('    let aspis_coredigestDigest32Inst := pureDigest32 (block ∘ H)')
        print('    let hash := ()')
    print(part, end='')
    print('    Result.ok (a, a1, ctx_bytes, binding, a2, a3)\n')

print("""theorem sameContext (a b : Block) :
    (do let x ← AspisV2Client.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1 a b
        x.encode) =
    (do let y ← AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1 a b
        y.encode) := by
  simp only [AspisV2Client.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,bind_ok,bind_tc_ok]
  with_unfolding_all rfl

theorem samePrefix (val : alloc.vec.Vec U8) (seed : Block) :
    fromClient H val seed = fromProver H val seed := by
  simp only [fromClient,fromProver,lift,bind_ok,
    AspisV2Client.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1]
  with_unfolding_all rfl

theorem retryInputs (s : CPublic) (master : Digest) (i : Fin 8) (val : alloc.vec.Vec U8)
    (encoded : s.encode_public_bytes = .ok (.Ok val)) :
    (statement s).encode_public_bytes = .ok (.Ok val) ∧
    (do let bytes ← OpenHash.V2.Retry5.seedAt (host H) (fast H) (block master) (idx i)
        fromProver H val bytes) = fromClient H val (block (MultiRho3.attemptSeed H master i)) := by
  constructor
  · exact (encode s).trans encoded
  rw [Coupling.seed,bind_ok,samePrefix]

#print axioms retryInputs
#print axioms sameContext
#print axioms samePrefix
end V2.ClientProof.Seeded""")
