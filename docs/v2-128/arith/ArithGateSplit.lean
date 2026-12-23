import Ranks15
import Checkpoints6
import Seeded15
import ArithGeneralise

noncomputable section
namespace AspisV2Prover
open Aeneas Aeneas.Std
set_option maxRecDepth 4096
set_option maxHeartbeats 1450000

private theorem samePre {A B C : Type _} {x : Result C}
    {f : C → Result A} {g : C → Result B} {m : A → Result B}
    (h : ∀ c, g c = Std.bind (f c) m) :
    Std.bind x g = Std.bind (Std.bind x f) m := by
  rw [Std.bind_assoc]
  exact congrArg (Std.bind x) (funext h)

private theorem earlyErr {A B : Type _} (e : verifier.Error)
    (k : A → Result (core.result.Result B verifier.Error)) :
    Result.ok (core.result.Result.Err e) =
      Std.bind (Result.ok (core.result.Result.Err e)) fun r => match r with
        | .Ok a => k a
        | .Err e => Result.ok (.Err e) := by
  rw [bind_ok]

local macro "advSplit " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine samePre ?_
      intro $x:ident)

local macro "folSplit " n:num : tactic =>
  `(tactic| (
    advSplit $n as x
    cases x
    case Break r =>
      cases r with
      | Ok z => cases z
      | Err e =>
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        refine samePre ?_
        intro _
        rw [bind_ok]))

/-- Factor `prove_f5w24_attemptGate` through `beforeHelpers` followed by `commit_helpersGate`. -/
theorem attemptGate_eq_bind_beforeHelpers
    {H : Type _} (inst : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (hash : H) (seed : Array Std.U8 32#usize) :
    prove_f5w24_attemptGate inst pub trace shared1024 shared256 hash seed =
      Std.bind (beforeHelpers inst pub trace shared1024 shared256 hash seed) fun r =>
        match r with
        | .Ok u => commit_helpersGate inst pub hash true shared1024 shared256
            u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2
        | .Err e => Result.ok (.Err e) := by
  unfold prove_f5w24_attemptGate beforeHelpers
  folSplit 3
  folSplit 24
  folSplit 3
  folSplit 3
  folSplit 5
  folSplit 4
  folSplit 4
  folSplit 13
  folSplit 8
  rw [bind_ok]

/-- Factor `commit_helpersGate` through `beforeOpening` followed by `prove_openingGate`. -/
theorem commitHelpersGate_eq_bind_beforeOpening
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
    commit_helpersGate inst pub hash fast_sha shared1024 shared256
      c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
      public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
      Std.bind (beforeOpening inst pub hash fast_sha shared1024 shared256
        c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
        public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows) fun r =>
        match r with
        | .Ok o => prove_openingGate inst pub hash fast_sha shared1024 shared256
            c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
            o.c2 o.a1 o.a2 o.sem o.state o.alpha o.z0 o.z1 o.z2
        | .Err e => Result.ok (.Err e) := by
  unfold commit_helpersGate beforeOpening
  folSplit 14
  folSplit 4
  folSplit 4
  folSplit 4
  advSplit 1 as slot
  cases pub.payment
  all_goals
    folSplit 15
    folSplit 4
    folSplit 3
    folSplit 5
    folSplit 3
    folSplit 5
    advSplit 5 as b
    cases b
    case true => simp only [↓reduceIte]; rw [bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    folSplit 3
    advSplit 1 as opt
    cases opt
    case none => simp only; rw [bind_ok]
    simp only
    advSplit 4 as y
    rw [bind_ok]

/-- Factor `f5w24_prover.commit_helpers` through `beforeOpening` followed by `f5w24_prover.prove_opening`. -/
theorem commitHelpers_eq_bind_beforeOpening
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
    f5w24_prover.commit_helpers inst pub hash fast_sha shared1024 shared256
      c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
      public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
      Std.bind (beforeOpening inst pub hash fast_sha shared1024 shared256
        c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
        public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows) fun r =>
        match r with
        | .Ok o => f5w24_prover.prove_opening inst pub hash fast_sha shared1024 shared256
            c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
            o.c2 o.a1 o.a2 o.sem o.state o.alpha o.z0 o.z1 o.z2
        | .Err e => Result.ok (.Err e) := by
  unfold f5w24_prover.commit_helpers beforeOpening
  folSplit 14
  folSplit 4
  folSplit 4
  folSplit 4
  advSplit 1 as slot
  cases pub.payment
  all_goals
    folSplit 15
    folSplit 4
    folSplit 3
    folSplit 5
    folSplit 3
    folSplit 5
    advSplit 5 as b
    cases b
    case true => simp only [↓reduceIte]; rw [bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    folSplit 3
    advSplit 1 as opt
    cases opt
    case none => simp only; rw [bind_ok]
    simp only
    advSplit 4 as y
    rw [bind_ok]

#print axioms attemptGate_eq_bind_beforeHelpers
#print axioms commitHelpersGate_eq_bind_beforeOpening
#print axioms commitHelpers_eq_bind_beforeOpening
end AspisV2Prover

open Lean in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let a := mkFVar (← mkFreshFVarId)
    let b := mkFVar (← mkFreshFVarId)
    let _ ← (do
      V2.Coupling.abstractHash ``AspisV2Prover.attemptGate_eq_bind_beforeHelpers a b
      V2.Coupling.abstractHash ``AspisV2Prover.commitHelpersGate_eq_bind_beforeOpening a b
      V2.Coupling.abstractHash ``AspisV2Prover.commitHelpers_eq_bind_beforeOpening a b
    ).run {}

#print axioms OpenHash.AspisV2Prover.attemptGate_eq_bind_beforeHelpers
#print axioms OpenHash.AspisV2Prover.commitHelpersGate_eq_bind_beforeOpening
#print axioms OpenHash.AspisV2Prover.commitHelpers_eq_bind_beforeOpening
