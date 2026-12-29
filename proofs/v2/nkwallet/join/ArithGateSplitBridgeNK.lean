import nkwallet.join.Ranks15NK
import nkwallet.arith.ArithGateSplitNK

/-!
# V2-PIN-8 Gate-Split Monadic Factorisations (`ArithGateSplitBridgeNK`)

Factors `AspisV2ProverPin8.prove_f5w24_attemptGate` through `beforeHelpersNK` followed by
`commit_helpersGate`, and `commit_helpersGate` through `beforeOpeningNK` followed by
`prove_openingGate`, and abstracts them via `V2.Coupling.NK.abstractHash` into the
`OpenHashPin8` namespace shared with `Ranks15NK` and `Decision15NK`.
-/

noncomputable section
namespace AspisV2ProverPin8
open Aeneas Aeneas.Std AspisV2Prover
set_option maxRecDepth 4096
set_option maxHeartbeats 1450000

private theorem samePreGateNK {A B C : Type _} {x : Result C}
    {f : C → Result A} {g : C → Result B} {m : A → Result B}
    (h : ∀ c, g c = Std.bind (f c) m) :
    Std.bind x g = Std.bind (Std.bind x f) m := by
  rw [Std.bind_assoc]
  exact congrArg (Std.bind x) (funext h)

local macro "advSplitGateNK " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine samePreGateNK ?_
      intro $x:ident)

local macro "folSplitGateNK " n:num : tactic =>
  `(tactic| (
    advSplitGateNK $n as x
    cases x
    case Break r =>
      cases r with
      | Ok z => cases z
      | Err e =>
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        refine samePreGateNK ?_
        intro _
        rw [bind_ok]))

/-- Factor `AspisV2ProverPin8.prove_f5w24_attemptGate` through `beforeHelpersNK`
followed by `AspisV2ProverPin8.commit_helpersGate`. -/
theorem attemptGateNK_eq_bind_beforeHelpersNK
    {H : Type _} (inst : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (hash : H) (seed : Array Std.U8 32#usize) :
    prove_f5w24_attemptGate inst pub trace shared1024 shared256 hash seed =
      Std.bind (beforeHelpersNK inst pub trace shared1024 shared256 hash seed) fun r =>
        match r with
        | .Ok u => commit_helpersGate inst pub hash true shared1024 shared256
            u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2
        | .Err e => Result.ok (.Err e) := by
  unfold prove_f5w24_attemptGate beforeHelpersNK
  folSplitGateNK 3
  folSplitGateNK 24
  folSplitGateNK 3
  folSplitGateNK 3
  folSplitGateNK 5
  folSplitGateNK 4
  folSplitGateNK 4
  folSplitGateNK 13
  folSplitGateNK 8
  rw [bind_ok]

/-- Factor `AspisV2ProverPin8.commit_helpersGate` through `beforeOpeningNK`
followed by `AspisV2ProverPin8.prove_openingGate`. -/
theorem commitHelpersGateNK_eq_bind_beforeOpeningNK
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
      Std.bind (beforeOpeningNK inst pub hash fast_sha shared1024 shared256
        c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
        public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows) fun r =>
        match r with
        | .Ok o => prove_openingGate inst pub hash fast_sha shared1024 shared256
            c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
            o.c2 o.a1 o.a2 o.sem o.state o.alpha o.z0 o.z1 o.z2
        | .Err e => Result.ok (.Err e) := by
  unfold commit_helpersGate beforeOpeningNK
  folSplitGateNK 14
  folSplitGateNK 4
  folSplitGateNK 4
  folSplitGateNK 4
  advSplitGateNK 1 as slot
  cases pub.payment
  all_goals
    folSplitGateNK 15
    folSplitGateNK 4
    folSplitGateNK 3
    folSplitGateNK 5
    folSplitGateNK 3
    folSplitGateNK 5
    advSplitGateNK 5 as b
    cases b
    case true => simp only [↓reduceIte]; rw [bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    folSplitGateNK 3
    advSplitGateNK 1 as opt
    cases opt
    case none => simp only; rw [bind_ok]
    simp only
    advSplitGateNK 4 as y
    rw [bind_ok]

#print axioms attemptGateNK_eq_bind_beforeHelpersNK
#print axioms commitHelpersGateNK_eq_bind_beforeOpeningNK
end AspisV2ProverPin8

open Lean in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let a := mkFVar (← mkFreshFVarId)
    let b := mkFVar (← mkFreshFVarId)
    let _ ← (do
      V2.Coupling.NK.abstractHash ``AspisV2ProverPin8.attemptGateNK_eq_bind_beforeHelpersNK a b
      V2.Coupling.NK.abstractHash ``AspisV2ProverPin8.commitHelpersGateNK_eq_bind_beforeOpeningNK a b
      V2.Coupling.NK.abstractHash ``AspisV2ProverPin8.commitHelpersNK_eq_bind_beforeOpeningNK a b
    ).run {}

#print axioms OpenHashPin8.AspisV2ProverPin8.attemptGateNK_eq_bind_beforeHelpersNK
#print axioms OpenHashPin8.AspisV2ProverPin8.commitHelpersGateNK_eq_bind_beforeOpeningNK
#print axioms OpenHashPin8.AspisV2ProverPin8.commitHelpersNK_eq_bind_beforeOpeningNK
