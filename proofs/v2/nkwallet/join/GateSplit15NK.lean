import nkwallet.join.Gate15NK
noncomputable section
open AspisV2Prover
namespace AspisV2ProverPin8
open Aeneas Aeneas.Std
set_option maxRecDepth 4096
set_option maxHeartbeats 1450000

def SplitGate (pre : Result Checkpoint15) (full : Result Pieces15) :=
  full = Std.bind pre resume15

private theorem sameGate {B : Type _} {x : Result B}
    {k : B → Result Checkpoint15} {l : B → Result Pieces15}
    (h : ∀ b, SplitGate (k b) (l b)) :
    SplitGate (Std.bind x k) (Std.bind x l) := by
  unfold SplitGate at *
  rw [Std.bind_assoc]
  exact congrArg (Std.bind x) (funext h)

private theorem earlyGate (e : verifier.Error) :
    SplitGate (.ok (.Err e)) (.ok (.Err e)) := by
  unfold SplitGate
  rw [bind_ok]
  rfl

local macro "advanceGate " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine sameGate ?_
      intro $x:ident)

local macro "exitGate" : tactic =>
  `(tactic| exact earlyGate _)

local macro "followGate " n:num : tactic =>
  `(tactic| (
    advanceGate $n as x
    cases x
    case Break r =>
      cases r with
      | Ok z => cases z
      | Err e =>
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        refine sameGate ?_
        intro _
        exitGate))

theorem prove_opening_gate
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (hash : H) (fast_sha : Bool) (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints)
  (c1_salt_seed : Array Std.U8 32#usize) (c2_salt_seed : Array Std.U8 32#usize)
  (folded_salt_seed : Array Std.U8 32#usize)
  (c1_tree : f5w24_prover.PrunedArityTree)
  (base_coeffs : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
  (d_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
  (c2_tree : f5w24_prover.PrunedArityTree)
  (h1_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
  (h2_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
  (sem_bytes : alloc.vec.Vec Std.U8) (state3 : Array Std.U8 32#usize)
  (alpha : Array aspis_core.field.quintic.Quintic 10#usize)
  (z0 : aspis_core.field.quintic.QuinticCirclePoint)
  (z1 : aspis_core.field.quintic.QuinticCirclePoint)
  (z2 : aspis_core.field.quintic.QuinticCirclePoint) :
    SplitGate
      (prove_openingGate aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs c2_tree h1_coeffs h2_coeffs sem_bytes state3 alpha z0 z1 z2) (prove_opening15 aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs c2_tree h1_coeffs h2_coeffs sem_bytes state3 alpha z0 z1 z2) := by
  unfold prove_openingGate prove_opening15
  followGate 18
  followGate 19
  followGate 21
  advanceGate 7 as r
  unfold SplitGate
  rw [bind_ok]
  rfl

theorem commit_helpers_gate
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (hash : H) (fast_sha : Bool) (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints)
  (c1_salt_seed : Array Std.U8 32#usize) (c2_salt_seed : Array Std.U8 32#usize)
  (folded_salt_seed : Array Std.U8 32#usize)
  (c1_tree : f5w24_prover.PrunedArityTree)
  (base_coeffs : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
  (d_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
  (public_bytes : alloc.vec.Vec Std.U8)
  (noised : aspis_statement.pool_v1.f5w24_trace.Trace24)
  (base_rows : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
  (d_rows : Array aspis_core.field.quintic.Quintic 1024#usize)
  (h1_pad_rows : Array aspis_core.field.quintic.Quintic 1024#usize)
  (h2_pad_rows : Array aspis_core.field.quintic.Quintic 1024#usize) :
    SplitGate
      (commit_helpersGate aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows) (commit_helpers15 aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows) := by
  unfold commit_helpersGate commit_helpers15
  followGate 14
  followGate 4
  followGate 4
  followGate 4
  advanceGate 1 as slot
  cases «public».payment
  all_goals
    followGate 15
    followGate 4
    followGate 3
    followGate 5
    followGate 3
    followGate 5
    advanceGate 5 as b
    cases b
    case true => exitGate
    followGate 3
    advanceGate 1 as opt
    cases opt
    case none => exitGate
    advanceGate 4 as y
    apply prove_opening_gate

theorem prove_f5w24_attempt_gate
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
  (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints) (hash : H)
  (seed : Array Std.U8 32#usize) :
    SplitGate
      (prove_f5w24_attemptGate aspis_coredigestDigest32Inst «public» trace shared1024 shared256 hash seed) (prove_f5w24_attempt15 aspis_coredigestDigest32Inst «public» trace shared1024 shared256 hash seed) := by
  unfold prove_f5w24_attemptGate prove_f5w24_attempt15
  followGate 3
  followGate 24
  followGate 3
  followGate 3
  followGate 5
  followGate 4
  followGate 4
  followGate 13
  followGate 8
  apply commit_helpers_gate

#print axioms prove_opening_gate
#print axioms commit_helpers_gate
#print axioms prove_f5w24_attempt_gate
end AspisV2ProverPin8
