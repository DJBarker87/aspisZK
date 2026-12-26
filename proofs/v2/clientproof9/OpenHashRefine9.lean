import AttemptComposeRefine
import ArithGeneralise
import Seeded15
import BitReversalCore8
import Obligations8

open Lean in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let (_, seen) ← (V2.Coupling.abstractHash
      ``V2.ProverRefine4.prove_f5w24_attempt_refines_wire
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
    logInfo m!"OpenHashRefine9 rechecked {(seen.toList.filter (·.2)).length} declarations"

noncomputable section
namespace V2.ClientProof.OpenHashRefine9
open Aeneas Aeneas.Std AspisV2Prover alloc.vec f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.Coupling V2.Coupling.Thirteen V2.Coupling.Fourteen V2.Coupling.Fifteen
open V2.ClientProof.Obligations8
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-! ## Random-Oracle Abstraction (`OpenHash`) of Single-Attempt Prover Refinement

Using `V2.Coupling.abstractHash` (`coupling/Parametric.lean`) and the 2-field `OraclePair`
generalization (dropping the unused `O = sha256Real` equality inside the random-oracle model),
we obtain `OpenHash.V2.ProverRefine4.prove_f5w24_attempt_refines_wire` parameterized by any
random oracle `H : MultiRho3.Hash`:
1. `openHash_oraclePair_proved`: discharges `OpenHash.V2.ProverRefine4.OraclePair` unconditionally
   for every `H : MultiRho3.Hash` with zero external axioms (`⟨pureDigest32_spec _, fun _ => rfl⟩`).
2. `openHash_attempt_eq_trial`: identifies the `OpenHash`-abstracted attempt directly with
   `Fourteen.trial H p tr s lo hi i` by `rfl`.
3. `concrete_sha256_eq_trial`: for the concrete SHA-256 step, uses the adopted random-oracle
   model (`HostOracle (block ∘ H)` and `FastOracle (block ∘ H)`) already in `coupling15/Seeded15.lean`. -/

/-- Unconditional discharge of the two-field random-oracle contract `OpenHash.OraclePair`
for every `H : MultiRho3.Hash` (zero external axioms). -/
theorem openHash_oraclePair_proved (H : MultiRho3.Hash) :
    OpenHash.V2.ProverRefine4.OraclePair (host H) (fast H)
      (pureDigest32 (Coupling.block ∘ H)) () (Coupling.block ∘ H) :=
  ⟨pureDigest32_spec (Coupling.block ∘ H), fun _ => rfl⟩

/-- The `OpenHash`-abstracted `prove_f5w24_attempt` is definitionally `Fourteen.trial`. -/
theorem openHash_attempt_eq_trial
    (H : MultiRho3.Hash)
    (p : PairForestTerminalStatement24) (tr : Trace24)
    (s : Digest) (lo hi : SharedLoPoints) (i : Fin 8) :
    OpenHash.AspisV2Prover.f5w24_prover.prove_f5w24_attempt (host H) (fast H)
      (pureDigest32 (Coupling.block ∘ H)) p tr lo hi ()
      (Coupling.block (MultiRho3.attemptSeed H s i)) =
    trial H p tr s lo hi i := rfl

/-- Concrete SHA-256 step using the adopted random-oracle model (`HostOracle` and `FastOracle`)
already in `coupling15/Seeded15.lean`. -/
theorem concrete_sha256_eq_trial
    (H : MultiRho3.Hash)
    (hh : HostOracle (Coupling.block ∘ H))
    (hf : FastOracle (Coupling.block ∘ H))
    (p : PairForestTerminalStatement24) (tr : Trace24)
    (s : Digest) (lo hi : SharedLoPoints) (i : Fin 8) :
    trial H p tr s lo hi i =
      prove_f5w24_attempt (pureDigest32 (Coupling.block ∘ H)) p tr lo hi ()
        (Coupling.block (MultiRho3.attemptSeed H s i)) :=
  native H p tr s lo hi i hh hf

#print axioms openHash_oraclePair_proved
#print axioms openHash_attempt_eq_trial
#print axioms concrete_sha256_eq_trial
end V2.ClientProof.OpenHashRefine9
