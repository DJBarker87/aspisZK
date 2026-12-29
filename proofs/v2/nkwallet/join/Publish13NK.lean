import nkwallet.join.Split13NK
import nkwallet.join.Writes13NK

open Lean in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let _ ← (V2.Coupling.NK.abstractHash
      ``AspisV2ProverPin8.prove_f5w24_attempt_split
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}

noncomputable section
namespace V2.Coupling.NK.Thirteen
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 AspisV2ProverPin8.f5w24_prover AspisV2ProverPin8.f5w24_one_tx alloc.vec AspisV2Prover.f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open Sound.RO Sound.RO.Exchange V2.ProverRefine2 V2.ProverRefine2.NK
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

variable (H : MultiRho3.Hash) (pub : PairForestTerminalStatement24) (tr : Trace24)
    (s : Digest) (lo hi : SharedLoPoints) (i : Fin 8)
local notation "alg" => pureDigest32 (block ∘ H)
local notation "T" => trial H pub tr s lo hi i

def before (j : Fin 8) : Retry5.NK.Trial :=
  OpenHashPin8.AspisV2ProverPin8.prove_f5w24_attempt13 (host H) (fast H) alg pub tr lo hi ()
    (block (MultiRho3.attemptSeed H s j))

local notation "B" => before H pub tr s lo hi i
def tailCall (buf : Vec U8) := build_certificate_and_hints_f5 alg pub (Vec.deref buf) ()

theorem exactSplit : T = Std.bind B (certify13 alg pub ()) :=
  OpenHashPin8.AspisV2ProverPin8.prove_f5w24_attempt_split (host H) (fast H) alg pub tr lo hi ()
    (block (MultiRho3.attemptSeed H s i))

theorem early (e : verifier.Error) (h : B = .ok (.Err e)) : T = .ok (.Err e) := by
  rw [exactSplit,h,bind_ok]; rfl

-- Either layer of Aeneas failure short-circuits the tail call.
theorem interrupt : (B = .div → T = .div) ∧ ∀ e, B = .fail e → T = .fail e := by
  rw [exactSplit]
  exact ⟨fun h => by rw [h,bind_div],fun e h => by rw [h,bind_fail]⟩

variable (buf : Vec U8) (r : Array Usize 4#usize)
def attach (r : Array Usize 4#usize) : core.result.Result (Vec U8) verifier.Error → Answer13
  | .Ok out => .Ok (out,r)
  | .Err e => .Err e

theorem finalCall (h : B = .ok (.Ok (buf,r))) :
    T = Std.bind (tailCall H pub buf) (fun a => Result.ok (attach r a)) := by
  rw [exactSplit,h,bind_ok,certify13,tailCall]
  apply congrArg (Std.bind _)
  funext a
  cases a <;> simp [core.result.Result.Insts.CoreOpsTry.branch,attach,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem failure (e : verifier.Error) :
    T = .ok (.Err e) ↔ B = .ok (.Err e) ∨
      ∃ b ranks, B = .ok (.Ok (b,ranks)) ∧ tailCall H pub b = .ok (.Err e) := by
  constructor
  · intro h
    have run := (exactSplit H pub tr s lo hi i).symm.trans h
    obtain ⟨x,hx,hc⟩ := Prover8.Term.NK.bind_result run
    cases x with
    | Err err =>
      have eq : err = e := core.result.Result.Err.inj (Result.ok_injective hc)
      exact .inl (eq ▸ hx)
    | Ok pair =>
      obtain ⟨b,k⟩ := pair
      rw [finalCall H pub tr s lo hi i b k hx] at h
      obtain ⟨a,ha,eq⟩ := Prover8.Term.NK.bind_result h
      cases a with
      | Ok out => cases Result.ok_injective eq
      | Err err =>
        have same : err = e := core.result.Result.Err.inj (Result.ok_injective eq)
        exact .inr ⟨b,k,hx,same ▸ ha⟩
  · rintro (h | ⟨b,k,hx,ht⟩)
    · exact early H pub tr s lo hi i e h
    · rw [finalCall H pub tr s lo hi i b k hx,ht,bind_ok]; rfl

theorem publication (out : Vec U8) :
    T = .ok (.Ok (out,r)) ↔ ∃ b, B = .ok (.Ok (b,r)) ∧
      tailCall H pub b = .ok (.Ok out) ∧ b.val.length = 64472 ∧
      ∃ cert hints : List U8, cert.length = 480 ∧ hints.length = 420 ∧
        out.val = b.val ++ cert ++ hints := by
  constructor
  · intro h
    obtain ⟨x,hx,hc⟩ := Prover8.Term.NK.bind_result ((exactSplit H pub tr s lo hi i).symm.trans h)
    cases x with
    | Err err => cases Result.ok_injective hc
    | Ok pair =>
      obtain ⟨b,k⟩ := pair
      rw [finalCall H pub tr s lo hi i b k hx] at h
      obtain ⟨a,ha,eq⟩ := Prover8.Term.NK.bind_result h
      cases a with
      | Err err => cases Result.ok_injective eq
      | Ok y =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective eq))
        refine ⟨b,hx,ha,?_⟩
        have w := Prover13.NK.Back.writes pub alg () (Vec.deref b) _ ha
        simpa [Vec.deref] using w
  · rintro ⟨b,hb,ht,_⟩
    rw [finalCall H pub tr s lo hi i b r hb,ht,bind_ok]; rfl

#print axioms exactSplit
#print axioms early
#print axioms interrupt
#print axioms finalCall
#print axioms failure
#print axioms publication
end V2.Coupling.NK.Thirteen
