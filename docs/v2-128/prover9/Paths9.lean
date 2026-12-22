import Sum9

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7.Withdrawal V2.ProverRefine4
open aspis_statement.pool_v1.f5w24_types f5w24_prover alloc.vec
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

abbrev Output9 := Vec U8 × Array Usize 4#usize
abbrev Exec (α : Type) := Result (core.result.Result α verifier.Error)

def Follows {A : Type} (f : A → Exec Output9 → Prop) (p : Exec A) (q : Exec Output9) :=
  ∀ a, p = .ok (.Ok a) → f a q

theorem same {A B : Type} {f : A → Exec Output9 → Prop} {x : Result B}
    {k : B → Exec A} {l : B → Exec Output9} (h : ∀ b, Follows f (k b) (l b)) :
    Follows f (bind x k) (bind x l) := by
  intro a run
  obtain ⟨b,eq,ok⟩ := V2.Prover8.Term.bind_result run
  rw [eq,bind_ok]
  exact h b a ok

variable {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)

def finish (r : ReplayIn) (out : Exec Output9) : Prop :=
  ∀ proof, f5w24_one_tx.build_certificate_and_hints_f5 inst stmt (Vec.deref r.buf) hash =
    Result.ok (.Ok proof) → ∃ ranks, out = .ok (.Ok (proof,ranks))

theorem paths (lo hi : SharedLoPoints) (u : HelpersIn) (v : OpeningIn)
    (z : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize)
    (kappa rho : aspis_core.field.quintic.Quintic)
    (pair : Array aspis_core.field.decic.Decic 2#usize) (state : Array U8 32#usize)
    (folded : PrunedArityTree) (q : Vec aspis_core.field.decic.Decic)
    (queries : Array U32 21#usize) (ranks : Array Usize 4#usize) (buf : Vec U8) :
    Follows (finish inst hash)
      (beforeCert v.alpha z kappa rho pair state inst stmt hash true lo hi u.salt1 u.salt2
        u.salt3 u.c1 u.coeffs u.dc v.c2 v.a1 v.a2 folded q queries ranks buf)
      (append_paths inst stmt hash true lo hi u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc
        v.c2 v.a1 v.a2 folded q queries ranks buf) := by
  unfold beforeCert append_paths
  iterate 3
    refine same ?_
    intro x
  cases x
  case none => intro a e; cases Result.ok_injective e
  iterate 2
    refine same ?_
    intro x
  cases x
  case none => intro a e; cases Result.ok_injective e
  iterate 2
    refine same ?_
    intro x
  cases x
  case none => intro a e; cases Result.ok_injective e
  iterate 4
    refine same ?_
    intro x
  cases x
  case Break r =>
    intro a run
    cases r with
    | Ok x => cases x
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  iterate 3
    refine same ?_
    intro x
  cases x
  case Break r =>
    intro a run
    cases r with
    | Ok x => cases x
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  iterate 3
    refine same ?_
    intro x
  cases x
  case Break r =>
    intro a run
    cases r with
    | Ok x => cases x
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  intro a run
  have e := core.result.Result.Ok.inj (Result.ok_injective run)
  subst a
  intro proof cert
  refine ⟨ranks,?_⟩
  dsimp only at cert ⊢
  rw [cert,bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]

#print axioms paths
end
end V2.Prover9
