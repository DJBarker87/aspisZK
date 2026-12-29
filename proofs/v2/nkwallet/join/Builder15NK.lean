import nkwallet.join.Materials15NK
noncomputable section
namespace V2.Coupling.NK.Fifteen
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 alloc.vec AspisV2ProverPin8.f5w24_one_tx
open aspis_statement.pool_v1.f5w24_types V2.ProverRefine4.NK V2.Prover13.NK
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000
set_option autoImplicit false

def store : core.result.Result Materials15 verifier.Error → Exec (Vec U8)
  | .Err e => .ok (.Err e)
  | .Ok (b,c,h) => write15 64472#usize b c h

def factors (m : Exec Materials15) (r : Exec (Vec U8)) := r = Std.bind m store

private theorem pass {A : Type} {x : Result A} {f : A → Exec Materials15}
    {g : A → Exec (Vec U8)} (p : ∀ a, factors (f a) (g a)) :
    factors (Std.bind x f) (Std.bind x g) := by
  unfold factors at *
  rw [Std.bind_assoc]
  exact congrArg (Std.bind x) (funext p)

private theorem skip (e : verifier.Error) : factors (.ok (.Err e)) (.ok (.Err e)) := by
  unfold factors
  rw [bind_ok]
  rfl

local macro "steps15 " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine pass ?_
      intro $x:ident)

local macro "branch15 " n:num : tactic =>
  `(tactic| (
    steps15 $n as x
    cases x
    case Break r =>
      cases r with
      | Ok z => cases z
      | Err e =>
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        refine pass ?_
        intro _
        exact skip _))

variable {H : Type} (alg : aspis_core.digest.Digest32 H)
    (p : PairForestTerminalStatement24) (s : Slice U8) (h : H)
theorem factor : factors (materials15 alg p s h) (build_certificate_and_hints_f5 alg p s h) := by
  unfold materials15 build_certificate_and_hints_f5
  rw [fmt_off_certificate,bind_ok,bind_ok]
  split
  · exact skip _
  steps15 4 as pair
  cases pair
  branch15 1
  branch15 2
  branch15 2
  branch15 6
  branch15 2
  steps15 1 as triple
  rcases triple with ⟨_,_,_⟩
  steps15 1 as b
  cases b
  case true => exact skip _
  branch15 6
  branch15 6
  branch15 2
  steps15 10 as x
  cases x
  steps15 4 as y
  unfold factors
  rw [bind_ok]
  rfl

private theorem step {A : Type} {x : Result A} {k : A → Exec Materials15}
    {out : Materials15} {p : Prop} (h : ∀ b, k b = .ok (.Ok out) → p) :
    Aeneas.Std.bind x k = .ok (.Ok out) → p := by
  intro e
  obtain ⟨b,_,rest⟩ := V2.Prover8.Term.NK.bind_result e
  exact h b rest

local macro "passB " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine step ?_
      intro $x:ident)

local macro "goB " n:num : tactic =>
  `(tactic| (
    passB $n as x
    cases x
    case Break r =>
      intro run
      cases r with
      | Ok z => cases z
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run))

theorem padding {buf c g : Vec U8}
    (ok : materials15 alg p s h = .ok (.Ok (buf,c,g))) :
    s.val.length = 64472 ∧ buf.val = s.val ++ List.replicate 900 0#u8 := by
  unfold materials15 at ok
  rw [fmt_off_certificate,bind_ok] at ok
  split at ok
  · cases Result.ok_injective ok
  rename_i size
  simp at size
  have n : s.val.length = 64472 := size
  let pb := UScalar.ofNatCore 65372 (usize_lt_pow_big _ (by decide))
  let buf0 := Vec.with_capacity U8 pb
  obtain ⟨b1,e1,v1⟩ := vec_extend_u8 buf0 s (by simp [buf0,Vec.with_capacity,Vec.new,n])
  have l1 : b1.val.length = 64472 := by rw [v1]; simp [buf0,Vec.with_capacity,Vec.new,n]
  have pbv : pb.val = 65372 := rfl
  obtain ⟨b2,e2,v2⟩ := vec_resize_u8_ok b1 pb 0#u8 (by rw [l1,pbv]; decide) (by rw [pbv]; decide)
  have pad : b2.val = s.val ++ List.replicate 900 0#u8 := by
    rw [v2,l1,pbv,v1]; simp [buf0,Vec.with_capacity,Vec.new]
  dsimp only [buf0,pb] at e1 e2
  rw [fmt_proof_bytes,bind_ok] at ok
  dsimp only at ok
  rw [e1,bind_ok,e2,bind_ok] at ok
  suffices buf = b2 by rw [this]; exact ⟨n,pad⟩
  revert ok
  passB 1 as pair
  cases pair
  goB 1
  goB 2
  goB 2
  goB 6
  goB 2
  passB 1 as triple
  rcases triple with ⟨_,_,_⟩
  passB 1 as b
  cases b
  case true => intro e; cases Result.ok_injective e
  goB 6
  goB 6
  goB 2
  passB 10 as x
  cases x
  passB 4 as y
  intro eq
  exact (congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective eq))).symm

#print axioms factor
#print axioms padding
end V2.Coupling.NK.Fifteen
