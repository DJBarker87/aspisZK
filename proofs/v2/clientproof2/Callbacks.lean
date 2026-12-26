import ClientDriver
noncomputable section
namespace V2.ClientProof.Driver
open Aeneas Aeneas.Std AspisV2Client f5w24_prover wallet_driver
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
open V2.ClientProof.Interval (Seed Output)
open Coordinator (Next Response convert finish tag)
open Dispatch (Allocation Ready whole reached prepared)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

abbrev Submit := Selected → U8 → Slice U8 → Slice U8 →
  Result (core.result.Result Output AspisV2Client.verifier.Error)
variable (H : MultiRho3.Hash) (alloc : Allocation) (commit : Selected) (submit : Submit)

def Delivers := ∀ p bytes salt (h : Ready H (alloc p bytes salt) bytes salt),
  submit commit (tag p) bytes salt.to_slice = .ok (.Ok (whole H _ _ _ h))

local notation "start" => ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt (host H) (fast H)
local notation "one" => ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.finish_c1 (host H) (fast H)
local notation "two" => ClientHash.AspisV2Client.f5w24_prover.ProverSessionC2.finish_c2 (host H) (fast H)
local notation "lastStage" => ClientHash.AspisV2Client.f5w24_prover.ProverSessionFolded.finish_folded (host H) (fast H)

def stage {S : Type} (op : Next S) (p : Phase) (k : S → Slice U8 → Result Response) :
    Result Response := do
  let r ← op
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue z =>
    let (x,b,s) := z
    let bytes ← lift s.to_slice
    let reply ← submit commit (tag p) b.deref bytes
    let cf' ← core.result.Result.Insts.CoreOpsTry.branch reply
    match cf' with
    | .Continue v => k x v.deref
    | .Break e =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) e
  | .Break e =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) e

def serialStage {S : Type} (op : Next S) (p : Phase) (f : S → Slice U8 → Session) :=
  Dispatch.branch op fun x b s => Dispatch.send H alloc false p b s (f x)

theorem agrees (delivery : Delivers H alloc commit submit) {S : Type} (op : Next S)
    (p : Phase) (k : S → Slice U8 → Result Response) (f : S → Slice U8 → Session)
    (ok : reached H alloc op p fun x v => serial (finish (k x v)) = serial (f x v)) :
    serial (finish (stage commit submit op p k)) = serial (serialStage H alloc op p f) := by
  unfold Next at op
  cases op with
  | div => simp only [stage,bind_div]; rfl
  | vis e k => cases e; simp only [stage,bind_vis]; rfl
  | ret r =>
    cases r with
    | Err e =>
      simp only [stage,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      rfl
    | Ok z =>
      obtain ⟨x,b,s⟩ := z
      obtain ⟨h,e⟩ := ok x b s rfl
      obtain ⟨last,full⟩ := h.2.1.choose_spec
      simp only [stage,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        lift,uncurry,delivery p b.deref s h]
      simp only [serialStage,Dispatch.branch,Result.match.ok,Dispatch.send,
        Bool.false_eq_true,ite_false]
      rw [full]
      simp only [Dispatch.receive,Result.match.ok]
      exact e

variable (s : CPublic) (t : CTrace) (seed : Seed) (lo hi : SharedLoPoints) (hash : Host)

def attempt (reserve : Seed → Result Store.Reply) :=
  interpret reserve submit start one two lastStage s t lo hi hash seed

theorem contEq {α β : Type} {a : Result α} {f g : α → Result β} (e : ∀ z, f z = g z) :
    Std.bind a f = Std.bind a g := congrArg (Std.bind a) (funext e)

theorem accepted (delivery : Delivers H alloc commit submit) (ready : prepared H alloc s t seed)
    (reserve : Seed → Result Store.Reply) (hr : reserve seed = .ok (.Ok (some commit))) :
    serial (finish (attempt H submit s t seed lo hi hash reserve)) =
      serial (Dispatch.stages H alloc s t seed false) := by
  let c := fun z v => finish (lastStage z v)
  have e : attempt H submit s t seed lo hi hash reserve =
      stage commit submit (start s t seed) .c1 fun x va =>
      stage commit submit (one x va) .c2 fun y vb =>
      stage commit submit (two y vb) .folded lastStage := by
    simp only [attempt,interpret,hr,stage,tag,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.Insts.CoreCloneClone.clone,uncurry,lift]
    repeat
      apply contEq
      intro r
      apply contEq
      intro branch
      cases branch <;> simp only; try rfl
  rw [e]
  unfold prepared reached at ready
  let g := fun y vb => serialStage H alloc (two y vb) .folded c
  let m := fun x va => serialStage H alloc (one x va) .c2 g
  apply agrees H alloc commit submit delivery _ .c1 _ m
  intro x a sa ha
  obtain ⟨u,h1⟩ := ready x a sa ha
  refine ⟨u,?_⟩
  apply agrees H alloc commit submit delivery _ .c2 _ g
  intro y b sb hb
  obtain ⟨v,h2⟩ := h1 y b sb hb
  refine ⟨v,?_⟩
  apply agrees H alloc commit submit delivery _ .folded _ c
  intro z d sd hd
  obtain ⟨w,_⟩ := h2 z d sd hd
  exact ⟨w,rfl⟩

#print axioms accepted
end V2.ClientProof.Driver
