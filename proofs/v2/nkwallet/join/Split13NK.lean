import nkwallet.join.Cut13NK
open Aeneas Aeneas.Std
noncomputable section
open AspisV2Prover
namespace AspisV2ProverPin8
open aspis_statement.pool_v1.f5w24_types alloc.vec
set_option maxRecDepth 4096
set_option maxHeartbeats 1450000

abbrev Answer13 := core.result.Result (Vec U8 × Array Usize 4#usize) verifier.Error

def certify13 {H : Type} (inst : aspis_core.digest.Digest32 H)
    (pub : PairForestTerminalStatement24) (hash : H) : Answer13 → Result Answer13
  | .Err e => .ok (.Err e)
  | .Ok (buf,ranks) => do
    let r ← f5w24_one_tx.build_certificate_and_hints_f5 inst pub (Vec.deref buf) hash
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | .Continue val => Result.ok (.Ok (val,ranks))
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        ((Vec U8) × (Array Usize 4#usize)) (core.convert.FromSame verifier.Error) residual

def Split13 {H : Type} (inst : aspis_core.digest.Digest32 H)
    (pub : PairForestTerminalStatement24) (hash : H)
    (pre full : Result Answer13) := full = Std.bind pre (certify13 inst pub hash)

private theorem same13 {H B : Type} {inst : aspis_core.digest.Digest32 H}
    {pub : PairForestTerminalStatement24} {hash : H} {x : Result B}
    {k l : B → Result Answer13} (h : ∀ b, Split13 inst pub hash (k b) (l b)) :
    Split13 inst pub hash (Std.bind x k) (Std.bind x l) := by
  unfold Split13 at *
  rw [Std.bind_assoc]
  exact congrArg (Std.bind x) (funext h)

local macro "advance13 " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine same13 ?_
      intro $x:ident)

private theorem early13 {H : Type} {inst : aspis_core.digest.Digest32 H}
    {pub : PairForestTerminalStatement24} {hash : H} (e : verifier.Error) :
    Split13 inst pub hash (.ok (.Err e)) (.ok (.Err e)) := by
  unfold Split13
  rw [bind_ok]
  rfl

local macro "exit13" : tactic =>
  `(tactic| exact early13 _)

local macro "follow13 " n:num : tactic =>
  `(tactic| (
    advance13 $n as x
    cases x
    case Break r =>
      cases r with
      | Ok z => cases z
      | Err e =>
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        refine same13 ?_
        intro _
        exit13))

theorem append_paths_split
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
    Split13 aspis_coredigestDigest32Inst «public» hash
      (append_paths13 aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs c2_tree h1_coeffs h2_coeffs folded_tree q1 queries ranks «prefix») (f5w24_prover.append_paths aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs c2_tree h1_coeffs h2_coeffs folded_tree q1 queries ranks «prefix») := by
  unfold append_paths13 f5w24_prover.append_paths
  advance13 3 as x
  cases x
  case none => exit13
  advance13 2 as x
  cases x
  case none => exit13
  advance13 2 as x
  cases x
  case none => exit13
  follow13 4
  follow13 3
  follow13 3
  unfold Split13
  rw [bind_ok]
  rfl

theorem prove_opening_split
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
    Split13 aspis_coredigestDigest32Inst «public» hash
      (prove_opening13 aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs c2_tree h1_coeffs h2_coeffs sem_bytes state3 alpha z0 z1 z2) (f5w24_prover.prove_opening aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs c2_tree h1_coeffs h2_coeffs sem_bytes state3 alpha z0 z1 z2) := by
  unfold prove_opening13 f5w24_prover.prove_opening
  follow13 18
  follow13 19
  follow13 21
  advance13 8 as b
  cases b
  case false => exit13
  follow13 3
  follow13 18
  apply append_paths_split

theorem commit_helpers_split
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
    Split13 aspis_coredigestDigest32Inst «public» hash
      (commit_helpers13 aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows) (f5w24_prover.commit_helpers aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows) := by
  unfold commit_helpers13 f5w24_prover.commit_helpers
  follow13 14
  follow13 4
  follow13 4
  follow13 4
  advance13 1 as slot
  cases «public».payment
  all_goals
    follow13 15
    follow13 4
    follow13 3
    follow13 5
    follow13 3
    follow13 5
    advance13 5 as b
    cases b
    case true => exit13
    follow13 3
    advance13 1 as opt
    cases opt
    case none => exit13
    advance13 4 as y
    apply prove_opening_split

theorem prove_f5w24_attempt_split
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
  (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints) (hash : H)
  (seed : Array Std.U8 32#usize) :
    Split13 aspis_coredigestDigest32Inst «public» hash
      (prove_f5w24_attempt13 aspis_coredigestDigest32Inst «public» trace shared1024 shared256 hash seed) (f5w24_prover.prove_f5w24_attempt aspis_coredigestDigest32Inst «public» trace shared1024 shared256 hash seed) := by
  unfold prove_f5w24_attempt13 f5w24_prover.prove_f5w24_attempt
  follow13 3
  follow13 24
  follow13 3
  follow13 3
  follow13 5
  follow13 4
  follow13 4
  follow13 13
  follow13 8
  apply commit_helpers_split

#print axioms append_paths_split
#print axioms prove_opening_split
#print axioms commit_helpers_split
#print axioms prove_f5w24_attempt_split
end AspisV2ProverPin8
