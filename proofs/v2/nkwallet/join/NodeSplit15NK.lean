import nkwallet.join.Paths15NK
noncomputable section
open AspisV2Prover
namespace AspisV2ProverPin8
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

local macro "advance15 " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine same15 ?_
      intro $x:ident)

local macro "exit15" : tactic =>
  `(tactic| exact early15 _)

local macro "follow15 " n:num : tactic =>
  `(tactic| (
    advance15 $n as x
    cases x
    case Break r =>
      cases r with
      | Ok z => cases z
      | Err e =>
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        refine same15 ?_
        intro _
        exit15))

theorem append_paths_nodes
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
  (folded_tree : f5w24_prover.PrunedArityTree)
  (q1 : alloc.vec.Vec aspis_core.field.decic.Decic)
  (queries : Array Std.U32 21#usize) (ranks : Array Std.Usize 4#usize)
  («prefix» : alloc.vec.Vec Std.U8) :
    Split15
      (append_paths15 aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs c2_tree h1_coeffs h2_coeffs folded_tree q1 queries ranks «prefix») (append_paths13 aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs c2_tree h1_coeffs h2_coeffs folded_tree q1 queries ranks «prefix») := by
  unfold append_paths15 append_paths13
  advance15 3 as x
  cases x
  case none => exit15
  advance15 2 as x
  cases x
  case none => exit15
  advance15 2 as x
  cases x
  case none => exit15
  advance15 1 as u
  unfold Split15
  rw [bind_ok]
  rfl

theorem prove_opening_nodes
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
    Split15
      (prove_opening15 aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs c2_tree h1_coeffs h2_coeffs sem_bytes state3 alpha z0 z1 z2) (prove_opening13 aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs c2_tree h1_coeffs h2_coeffs sem_bytes state3 alpha z0 z1 z2) := by
  unfold prove_opening15 prove_opening13
  follow15 18
  follow15 19
  follow15 21
  advance15 8 as b
  cases b
  case false => exit15
  follow15 3
  follow15 18
  apply append_paths_nodes

theorem commit_helpers_nodes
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
    Split15
      (commit_helpers15 aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows) (commit_helpers13 aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows) := by
  unfold commit_helpers15 commit_helpers13
  follow15 14
  follow15 4
  follow15 4
  follow15 4
  advance15 1 as slot
  cases «public».payment
  all_goals
    follow15 15
    follow15 4
    follow15 3
    follow15 5
    follow15 3
    follow15 5
    advance15 5 as b
    cases b
    case true => exit15
    follow15 3
    advance15 1 as opt
    cases opt
    case none => exit15
    advance15 4 as y
    apply prove_opening_nodes

theorem prove_f5w24_attempt_nodes
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
  (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints) (hash : H)
  (seed : Array Std.U8 32#usize) :
    Split15
      (prove_f5w24_attempt15 aspis_coredigestDigest32Inst «public» trace shared1024 shared256 hash seed) (prove_f5w24_attempt13 aspis_coredigestDigest32Inst «public» trace shared1024 shared256 hash seed) := by
  unfold prove_f5w24_attempt15 prove_f5w24_attempt13
  follow15 3
  follow15 24
  follow15 3
  follow15 3
  follow15 5
  follow15 4
  follow15 4
  follow15 13
  follow15 8
  apply commit_helpers_nodes

#print axioms append_paths_nodes
#print axioms prove_opening_nodes
#print axioms commit_helpers_nodes
#print axioms prove_f5w24_attempt_nodes
end AspisV2ProverPin8
