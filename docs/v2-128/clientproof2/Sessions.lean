import ClientDispatch
noncomputable section
namespace V2.ClientProof.Dispatch
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
open V2.ClientProof.Interval (pos Seed Output)
open Coordinator (Next Response convert)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

-- The scheduler may choose different workspaces at each reached submission.
abbrev Allocation := (p : Phase) → Slice U8 → Seed → Resources p
variable (H : MultiRho3.Hash) (alloc : Allocation)

-- Interpret one return from the translated session, preserving early exits.
def branch {S : Type} (op : Next S) (submit : S → Slice U8 → Seed → Session) : Session :=
  match op.match with
  | .ok (.Ok (state,data,salt)) => submit state data.deref salt
  | .ok (.Err e) => .stop (convert (.Err e))
  | .vis (.fail e) _ => .stop (.fail e)
  | .div => .stop .div

def receive (k : Slice U8 → Session) (answer : Result V2.ClientProof.Interval.Answer) : Session :=
    match answer.match with
    | .ok (.Ok out,_) => k out.deref
    | .ok (.Err e,_) => .stop (convert (.Err e))
    | .vis (.fail e) _ => .stop (.fail e)
    | .div => .stop .div

def send (parallel : Bool) (p : Phase) (bytes : Slice U8) (salt : Seed)
    (k : Slice U8 → Session) : Session :=
  let r := alloc p bytes salt
  if parallel then
    if h : Ready H r bytes salt then
      .submit p (sweepJob H r bytes salt h) (k ∘ Coordinator.slice)
    else .stop .div
  else
    receive k (work H p r.initial bytes salt 0#usize (pos (units p)))

def reached {S : Type} (op : Next S) (p : Phase) (k : S → Slice U8 → Prop) : Prop :=
  ∀ state data salt, op = .ok (.Ok (state,data,salt)) →
    ∃ h : Ready H (alloc p data.deref salt) data.deref salt,
      k state (whole H _ _ _ h).deref

theorem next {S : Type} (op : Next S) (p : Phase) (plan : Plan)
    (f : Bool → S → Slice U8 → Session)
    (good : reached H alloc op p fun state v =>
      run plan (f true state v) = serial (f false state v)) :
    run plan (branch op (fun x b s => send H alloc true p b s (f true x))) =
    serial (branch op (fun x b s => send H alloc false p b s (f false x))) := by
  unfold Next at op
  cases op with
  | div => rfl
  | vis e k => cases e; rfl
  | ret r =>
    cases r with
    | Err e => rfl
    | Ok z =>
      obtain ⟨x,data,salt⟩ := z
      obtain ⟨h,agree⟩ := good x data salt rfl
      obtain ⟨last,full⟩ := h.2.1.choose_spec
      simp only [branch,Result.match.ok,send,Bool.false_eq_true,ite_false,ite_true]
      rw [dite_eq_left h,Fourteen.Worker.run,Function.comp_apply,deliver,full,receive,Result.match.ok]
      exact agree

local notation "start" => ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt (host H) (fast H)
local notation "one" => ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.finish_c1 (host H) (fast H)
local notation "two" => ClientHash.AspisV2Client.f5w24_prover.ProverSessionC2.finish_c2 (host H) (fast H)
local notation "lastStage" => ClientHash.AspisV2Client.f5w24_prover.ProverSessionFolded.finish_folded (host H) (fast H)
variable (s : CPublic) (t : CTrace) (seed : Seed)

def stages (parallel : Bool) : Session :=
  branch (start s t seed) fun x a sa => send H alloc parallel .c1 a sa fun va =>
  branch (one x va) fun y b sb => send H alloc parallel .c2 b sb fun vb =>
  branch (two y vb) fun z c sc => send H alloc parallel .folded c sc fun vc =>
  Coordinator.finish (lastStage z vc)

def prepared : Prop :=
  reached H alloc (start s t seed) .c1 fun x va =>
  reached H alloc (one x va) .c2 fun y vb =>
  reached H alloc (two y vb) .folded fun _ _ => True

theorem sequential (plan : Plan) (h : prepared H alloc s t seed) :
    run plan (stages H alloc s t seed true) = serial (stages H alloc s t seed false) := by
  unfold prepared reached at h
  unfold stages
  let f := fun (_ : Bool) z vc => Coordinator.finish (lastStage z vc)
  let g := fun par y vb => branch (two y vb) fun z c sc => send H alloc par .folded c sc (f par z)
  let m := fun par x va => branch (one x va) fun y b sb => send H alloc par .c2 b sb (g par y)
  apply next H alloc _ .c1 plan m
  intro x a sa ha
  obtain ⟨u,h1⟩ := h x a sa ha
  refine ⟨u,?_⟩
  apply next H alloc _ .c2 plan g
  intro y b sb hb
  obtain ⟨v,h2⟩ := h1 y b sb hb
  refine ⟨v,?_⟩
  apply next H alloc _ .folded plan f
  intro z c sc hc
  obtain ⟨w,_⟩ := h2 z c sc hc
  exact ⟨w,session plan _⟩

#print axioms sequential
end V2.ClientProof.Dispatch
