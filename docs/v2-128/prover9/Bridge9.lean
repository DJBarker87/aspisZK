import Paths9

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7.Withdrawal V2.ProverRefine4
open f5w24_prover alloc.vec
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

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

variable {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (l h : SharedLoPoints) (u : HelpersIn)

def openAt (v : OpeningIn) :=
  beforeReplay inst stmt hash true l h u.salt1 u.salt2 u.salt3 u.c1 u.coeffs
    u.dc v.c2 v.a1 v.a2 v.sem v.state v.alpha v.z0 v.z1 v.z2

theorem opening (v : OpeningIn) :
    Follows (finish inst hash) (openAt inst hash l h u v)
      (prove_opening inst stmt hash true l h u.salt1 u.salt2 u.salt3 u.c1 u.coeffs
        u.dc v.c2 v.a1 v.a2 v.sem v.state v.alpha v.z0 v.z1 v.z2) := by
  unfold openAt beforeReplay prove_opening
  through 18
  through 19
  through 21
  pass 8 as b
  cases b
  case false => intro a e; cases Result.ok_injective e
  through 3
  through 18
  exact paths inst hash l h u v _ _ _ _ _ _ _ _ _ _

def atHelper := commit_helpers inst stmt hash true l h u.salt1 u.salt2 u.salt3 u.c1
    u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2

theorem helpers :
    Follows (fun v => Follows (finish inst hash) (openAt inst hash l h u v))
      (beforeOpening inst stmt hash true l h u.salt1 u.salt2 u.salt3 u.c1 u.coeffs
        u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2) (atHelper inst hash l h u) := by
  unfold beforeOpening atHelper commit_helpers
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
  exact opening inst hash l h u _

theorem from_replay :
    Follows (finish inst hash) (replayInput inst hash stmt l h u) (atHelper inst hash l h u) := by
  intro r reached
  unfold replayInput continueAt at reached
  obtain ⟨v,hv,hr⟩ := V2.Prover8.Term.bind_result reached
  cases v with
  | Err e => cases Result.ok_injective hr
  | Ok v => exact helpers inst hash l h u v hv r hr

#print axioms opening
#print axioms helpers
#print axioms from_replay
end
end V2.Prover9
