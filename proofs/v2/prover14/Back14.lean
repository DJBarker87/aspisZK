import Certificate14

namespace V2.Prover14.Back
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7.Withdrawal V2.ProverRefine4 V2.Prover9
open f5w24_prover alloc.vec
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open V2.Prover12 f5w24_one_tx

variable {H : Type} {inst : aspis_core.digest.Digest32 H} {hash : H}

/-- A successful attempt must have returned the certificate of the checkpoint buffer. -/
def Returns (inst : aspis_core.digest.Digest32 H) (hash : H)
    (p : Exec ReplayIn) (q : Exec Output9) : Prop :=
  ∀ proof ranks, q = .ok (.Ok (proof,ranks)) → ∃ a, p = .ok (.Ok a) ∧
    build_certificate_and_hints_f5 inst stmt (Vec.deref a.buf) hash = .ok (.Ok proof)

theorem bind_result {B : Type} {x : Result B} {k : B → Exec ReplayIn} {l : B → Exec Output9}
    (h : ∀ b, Returns inst hash (k b) (l b)) : Returns inst hash (bind x k) (bind x l) := by
  intro proof ranks run
  obtain ⟨b,e,rest⟩ := V2.Prover8.Term.bind_result run
  rw [e,bind_ok]
  exact h b proof ranks rest

theorem stopped (e : verifier.Error) :
    Returns inst hash (.ok (.Err e)) (.ok (.Err e)) :=
  fun _ _ run => by cases Result.ok_injective run

local macro "advanceBy " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine bind_result ?_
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

variable (inst : aspis_core.digest.Digest32 H) (hash : H)
    (l h : SharedLoPoints) (u : HelpersIn)

theorem path_result (v : OpeningIn)
    (z : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize)
    (kappa rho : aspis_core.field.quintic.Quintic)
    (pair : Array aspis_core.field.decic.Decic 2#usize) (state : Array U8 32#usize)
    (folded : PrunedArityTree) (q : Vec aspis_core.field.decic.Decic)
    (queries : Array U32 21#usize) (ranks : Array Usize 4#usize) (buf : Vec U8) :
    Returns inst hash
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
  intro proof ranks' run
  refine ⟨_,rfl,?_⟩
  obtain ⟨res,e,rest⟩ := V2.Prover8.Term.bind_result run
  cases res with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
  | Ok out =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    exact e.trans (by rw [rest.1])

theorem opening_result (v : OpeningIn) :
    Returns inst hash (openAt inst hash l h u v)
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
  exact path_result inst hash l h u v _ _ _ _ _ _ _ _ _ _

theorem replay_result :
    Returns inst hash (replayInput inst hash stmt l h u) (atHelper inst hash l h u) := by
  change Returns inst hash (continueAt (first inst hash l h u) (openAt inst hash l h u)) _
  intro proof ranks run
  rcases helper_stops inst hash l h u _ run with ⟨v,hv⟩|⟨e,he,eq⟩
  · rw [hv,continueAt_ok]
    rw [helper_eq inst hash l h u v hv] at run
    exact opening_result inst hash l h u v proof ranks run
  · cases eq

#print axioms replay_result
#print axioms path_result
#print axioms opening_result
end
end V2.Prover14.Back
