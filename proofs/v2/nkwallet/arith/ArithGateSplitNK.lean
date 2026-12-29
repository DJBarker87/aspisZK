import nkwallet.arith.CheckpointsNK
import nkwallet.arith.ProverLeafNK

/-!
# V2-PIN-8 Monadic Gate-Split Factorisations (`ArithGateSplitNK`)

Ports the pure monadic prefix factorisations of `docs/v2-128/arith/ArithGateSplit.lean`
to `AspisV2ProverPin8` (`4c82b27d`) and `CheckpointsNK`:
- `attemptNK_eq_bind_beforeHelpersNK`: factors `AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt`
  through `AspisV2ProverPin8.beforeHelpersNK` followed by `commit_helpers`.
- `commitHelpersNK_eq_bind_beforeOpeningNK`: factors `AspisV2ProverPin8.f5w24_prover.commit_helpers`
  through `AspisV2ProverPin8.beforeOpeningNK` followed by `prove_opening`.
-/

noncomputable section
namespace AspisV2ProverPin8
open Aeneas Aeneas.Std AspisV2Prover
set_option maxRecDepth 4096
set_option maxHeartbeats 1450000

private theorem samePreNK {A B C : Type _} {x : Result C}
    {f : C → Result A} {g : C → Result B} {m : A → Result B}
    (h : ∀ c, g c = Std.bind (f c) m) :
    Std.bind x g = Std.bind (Std.bind x f) m := by
  rw [Std.bind_assoc]
  exact congrArg (Std.bind x) (funext h)

local macro "advSplitNK " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine samePreNK ?_
      intro $x:ident)

local macro "folSplitNK " n:num : tactic =>
  `(tactic| (
    advSplitNK $n as x
    cases x
    case Break r =>
      cases r with
      | Ok z => cases z
      | Err e =>
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        refine samePreNK ?_
        intro _
        rw [bind_ok]))

/-- Factor `AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt` through `beforeHelpersNK`
followed by `AspisV2ProverPin8.f5w24_prover.commit_helpers`. -/
theorem attemptNK_eq_bind_beforeHelpersNK
    {H : Type _} (inst : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (hash : H) (seed : Array Std.U8 32#usize) :
    AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt inst pub trace shared1024 shared256 hash seed =
      Std.bind (beforeHelpersNK inst pub trace shared1024 shared256 hash seed) fun r =>
        match r with
        | .Ok u => AspisV2ProverPin8.f5w24_prover.commit_helpers inst pub hash true shared1024 shared256
            u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2
        | .Err e => Result.ok (.Err e) := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt beforeHelpersNK
  folSplitNK 3
  folSplitNK 24
  folSplitNK 3
  folSplitNK 3
  folSplitNK 5
  folSplitNK 4
  folSplitNK 4
  folSplitNK 13
  folSplitNK 8
  rw [bind_ok]

/-- Factor `AspisV2ProverPin8.f5w24_prover.commit_helpers` through `beforeOpeningNK`
followed by `AspisV2ProverPin8.f5w24_prover.prove_opening`. -/
theorem commitHelpersNK_eq_bind_beforeOpeningNK
    {H : Type _} (inst : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (hash : H) (fast_sha : Bool)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (c1_salt_seed c2_salt_seed folded_salt_seed : Array Std.U8 32#usize)
    (c1_tree : f5w24_prover.PrunedArityTree)
    (base_coeffs : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
    (d_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
    (public_bytes : alloc.vec.Vec Std.U8)
    (noised : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (base_rows : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
    (d_rows h1_pad_rows h2_pad_rows : Array aspis_core.field.quintic.Quintic 1024#usize) :
    AspisV2ProverPin8.f5w24_prover.commit_helpers inst pub hash fast_sha shared1024 shared256
      c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
      public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
      Std.bind (beforeOpeningNK inst pub hash fast_sha shared1024 shared256
        c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
        public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows) fun r =>
        match r with
        | .Ok o => AspisV2ProverPin8.f5w24_prover.prove_opening inst pub hash fast_sha shared1024 shared256
            c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
            o.c2 o.a1 o.a2 o.sem o.state o.alpha o.z0 o.z1 o.z2
        | .Err e => Result.ok (.Err e) := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_helpers beforeOpeningNK
  folSplitNK 14
  folSplitNK 4
  folSplitNK 4
  folSplitNK 4
  advSplitNK 1 as slot
  cases pub.payment
  all_goals
    folSplitNK 15
    folSplitNK 4
    folSplitNK 3
    folSplitNK 5
    folSplitNK 3
    folSplitNK 5
    advSplitNK 5 as b
    cases b
    case true => simp only [↓reduceIte]; rw [bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    folSplitNK 3
    advSplitNK 1 as opt
    cases opt
    case none => simp only; rw [bind_ok]
    simp only
    advSplitNK 4 as y
    rw [bind_ok]

#print axioms attemptNK_eq_bind_beforeHelpersNK
#print axioms commitHelpersNK_eq_bind_beforeOpeningNK

end AspisV2ProverPin8
