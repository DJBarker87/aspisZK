import nkwallet.join.GateSplit15NK
import nkwallet.join.Seeded15NK
open Lean in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let _ ← (V2.Coupling.NK.abstractHash
      ``AspisV2ProverPin8.prove_f5w24_attempt_gate
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}

noncomputable section
namespace V2.Coupling.NK.Fifteen
open Aeneas Aeneas.Std AspisV2Prover alloc.vec f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open Sound.RO Sound.RO.Exchange ProverRefine2 Thirteen Fourteen
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online R3.Stop12
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option autoImplicit false
variable (H : MultiRho3.Hash) (p : PairForestTerminalStatement24) (tr : Trace24)
  (s : Digest) (lo hi : SharedLoPoints) (i : Fin 8)
local notation "N" => nodes H p tr s lo hi i
local notation "alg" => V2.ProverRefine2.NK.pureDigest32 (V2.Coupling.NK.block ∘ H)
def checkpoint := OpenHashPin8.AspisV2ProverPin8.prove_f5w24_attemptGate (host H) (fast H)
  alg p tr lo hi () (block (MultiRho3.attemptSeed H s i))
local notation "A" => checkpoint H p tr s lo hi i

theorem splitGate : N = Std.bind A AspisV2ProverPin8.resume15 :=
  OpenHashPin8.AspisV2ProverPin8.prove_f5w24_attempt_gate (host H) (fast H)
    alg p tr lo hi () (block (MultiRho3.attemptSeed H s i))

def joint (g : AspisV2ProverPin8.Gate15) := AspisV2ProverPin8.f5w24_rank.hiding_rank_f5 g.ranks g.a g.b
def columns (g : AspisV2ProverPin8.Gate15) := AspisV2ProverPin8.f5w24_rank.trace_guard_w24 g.w (Array.to_slice g.q) 3#usize
attribute [local irreducible] checkpoint nodes trial before
  AspisV2ProverPin8.f5w24_rank.hiding_rank_f5 AspisV2ProverPin8.f5w24_rank.trace_guard_w24

theorem rankStep {g : AspisV2ProverPin8.Gate15} (hit : A = .ok (.Ok g)) :
    (joint g = .ok false → N = .ok (.Err .Rejected)) ∧
    (joint g = .ok true →
      (columns g = .ok (.Err .Rejected) → N = .ok (.Err .Rejected)) ∧
      (∀ v, columns g = .ok (.Ok v) → N = g.next ())) := by
  rw [splitGate,hit,bind_ok]
  simp only [AspisV2ProverPin8.resume15,joint,columns]
  constructor
  · intro h
    rw [h,bind_ok]
    rfl
  intro h
  simp only [h,bind_ok,bind_lift,ite_true]
  constructor
  · intro bad
    simp [bad,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · intro v pass
    simp [pass,core.result.Result.Insts.CoreOpsTry.branch]

theorem stopEarly (err : verifier.Error) (h : N = .ok (.Err err)) :
    trial H p tr s lo hi i = .ok (.Err err) := by
  apply Thirteen.early
  rw [splitNodes,h,bind_ok]
  rfl
#print axioms splitGate
#print axioms rankStep
#print axioms stopEarly
end V2.Coupling.NK.Fifteen
