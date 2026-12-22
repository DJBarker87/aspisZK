import Withdrawal9

namespace V2.Prover12
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7.Withdrawal V2.ProverRefine4 V2.Prover9
open f5w24_prover alloc.vec
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- If the translated continuation returns, the checkpoint either returns a value
or propagates the very same Rust error. -/
def Stops {A : Type} (p : Exec A) (q : Exec Output9) : Prop :=
  ∀ o, q = .ok o → (∃ a, p = .ok (.Ok a)) ∨ ∃ e, p = .ok (.Err e) ∧ o = .Err e

theorem bind_stops {A B : Type} {x : Result B} {k : B → Exec A} {l : B → Exec Output9}
    (h : ∀ b, Stops (k b) (l b)) : Stops (bind x k) (bind x l) := by
  intro o run
  obtain ⟨b,e,rest⟩ := V2.Prover8.Term.bind_result run
  rw [e,bind_ok]
  exact h b o rest

theorem stopped {A : Type} (e : verifier.Error) :
    Stops (A := A) (.ok (.Err e)) (.ok (.Err e)) :=
  fun _ run => .inr ⟨e,rfl,(Result.ok_injective run).symm⟩

local macro "advanceBy " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine bind_stops ?_
      intro $x:ident)

local macro "follow " n:num : tactic =>
  `(tactic| (
    advanceBy $n as x
    cases x
    case Break r =>
      cases r with
      | Ok z => cases z
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact stopped _))

variable {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (l h : SharedLoPoints) (u : HelpersIn)

theorem path_stops (v : OpeningIn)
    (z : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize)
    (kappa rho : aspis_core.field.quintic.Quintic)
    (pair : Array aspis_core.field.decic.Decic 2#usize) (state : Array U8 32#usize)
    (folded : PrunedArityTree) (q : Vec aspis_core.field.decic.Decic)
    (queries : Array U32 21#usize) (ranks : Array Usize 4#usize) (buf : Vec U8) :
    Stops
      (beforeCert v.alpha z kappa rho pair state inst stmt hash true l h u.salt1 u.salt2
        u.salt3 u.c1 u.coeffs u.dc v.c2 v.a1 v.a2 folded q queries ranks buf)
      (append_paths inst stmt hash true l h u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc
        v.c2 v.a1 v.a2 folded q queries ranks buf) := by
  unfold beforeCert append_paths
  advanceBy 3 as x
  cases x
  case none => exact stopped _
  advanceBy 2 as x
  cases x
  case none => exact stopped _
  advanceBy 2 as x
  cases x
  case none => exact stopped _
  follow 4
  follow 3
  follow 3
  exact fun _ _ => .inl ⟨_,rfl⟩

theorem opening_stops (v : OpeningIn) :
    Stops (openAt inst hash l h u v)
      (prove_opening inst stmt hash true l h u.salt1 u.salt2 u.salt3 u.c1 u.coeffs
        u.dc v.c2 v.a1 v.a2 v.sem v.state v.alpha v.z0 v.z1 v.z2) := by
  unfold openAt beforeReplay prove_opening
  follow 18
  follow 19
  follow 21
  advanceBy 8 as b
  cases b
  case false => exact stopped _
  follow 3
  follow 18
  exact path_stops inst hash l h u v _ _ _ _ _ _ _ _ _ _

def first := beforeOpening inst stmt hash true l h u.salt1 u.salt2 u.salt3 u.c1 u.coeffs
  u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2

theorem helper_stops : Stops (first inst hash l h u) (atHelper inst hash l h u) := by
  unfold first beforeOpening atHelper commit_helpers
  follow 14
  follow 4
  follow 4
  follow 4
  follow 16
  follow 4
  follow 3
  follow 5
  follow 3
  follow 5
  advanceBy 5 as b
  cases b
  case true => exact stopped _
  follow 3
  advanceBy 1 as opt
  cases opt
  case none => exact stopped _
  advanceBy 4 as y
  exact fun _ _ => .inl ⟨_,rfl⟩


local macro "pass " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine same ?_
      intro $x:ident)

local macro "through " n:num : tactic =>
  `(tactic| (
    pass $n as x
    cases x
    case Break r =>
      intro a run
      cases r with
      | Ok z => cases z
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run))

theorem helper_eq :
    Follows (fun v out => out = prove_opening inst stmt hash true l h u.salt1 u.salt2
      u.salt3 u.c1 u.coeffs u.dc v.c2 v.a1 v.a2 v.sem v.state v.alpha v.z0 v.z1 v.z2)
      (first inst hash l h u) (atHelper inst hash l h u) := by
  unfold first beforeOpening atHelper commit_helpers
  through 14
  through 4
  through 4
  through 4
  through 16
  through 4
  through 3
  through 5
  through 3
  through 5
  pass 5 as b
  cases b
  case true => intro a e; cases Result.ok_injective e
  through 3
  pass 1 as opt
  cases opt
  case none => intro a e; cases Result.ok_injective e
  pass 4 as y
  intro a e
  have eq := core.result.Result.Ok.inj (Result.ok_injective e)
  subst a
  rfl

theorem replay_stops :
    Stops (replayInput inst hash stmt l h u) (atHelper inst hash l h u) := by
  change Stops (continueAt (first inst hash l h u) (openAt inst hash l h u)) _
  intro o run
  rcases helper_stops inst hash l h u o run with ⟨v,hv⟩|⟨e,he,eq⟩
  · rw [hv,continueAt_ok]
    rw [helper_eq inst hash l h u v hv] at run
    exact opening_stops inst hash l h u v o run
  · exact .inr ⟨e, by rw [he,continueAt,bind_ok],eq⟩

#print axioms replay_stops
#print axioms helper_stops
#print axioms opening_stops
end
end V2.Prover12
