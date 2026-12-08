import PlatformWord
import R2LAsmStatement
import ProgramFuel

/-!
# Fix32ObjCorePack — Family-Free Emitted `client-quick` `one_tx::pack` Query Bound (`≤ 136`)

Family-free port of `PvFinalPackCore` importing ONLY `PlatformWord`, `R2LAsmStatement`,
and `ProgramFuel` (ZERO `FixQuickPublication`, `FixWrapTheorem`, `MsFinal*`, `R2LPAll*`,
`MultiStartPrivacy`, or `WireMultiStartPrivacy`).

Proves DIRECTLY on the Aeneas-emitted `client-quick` functions (`ProverAspis/Funs.lean`)
that `verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H` is simulated by an
explicit `HonestCall.Program Bytes State _` making at most **136** oracle queries on EVERY
input `(pub, proof)` and EVERY oracle `H : Bytes → State`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.Fix32Core

open Aeneas Aeneas.Std Result ProverAspis Classical
open HonestCall ManySpend.FiniteTree ManySpend.TraceFold
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.R2L PTOP.R2L.Asm

/-! ## 1. Compositional `OracleBounded` / `OracleBoundedRes` Framework -/

/-- Sequential composition of oracle query trees (`Program Q A`). -/
def progBind {Q A α β : Type} : Program Q A α → (α → Program Q A β) → Program Q A β
  | .done a, k => k a
  | .ask q next, k => .ask q (fun ans => progBind (next ans) k)

theorem evalProgram_progBind {Q A α β : Type} (H : Q → A)
    (p : Program Q A α) (k : α → Program Q A β) :
    evalProgram H (progBind p k) = evalProgram H (k (evalProgram H p)) := by
  induction p with
  | done a => rfl
  | ask q next ih => exact ih (H q)

theorem queries_progBind {Q A α β : Type} (H : Q → A)
    (p : Program Q A α) (k : α → Program Q A β) :
    queries H (progBind p k) = queries H p + queries H (k (evalProgram H p)) := by
  induction p with
  | done a => simp [progBind, queries, evalProgram]
  | ask q next ih =>
    simp only [progBind, queries, evalProgram]
    rw [ih (H q)]
    omega

/-- `OracleBounded f B`: `f : Hash → α` is computed by a single `Program Bytes State α`
making at most `B` oracle queries on every oracle `H`. -/
def OracleBounded {α : Type} (f : Hash → α) (B : Nat) : Prop :=
  ∃ prog : Program Bytes State α,
    (∀ H, evalProgram H prog = f H) ∧
    (∀ H, queries H prog ≤ B)

def resMap {α β : Type} (f : α → β) (r : Aeneas.Std.Result α) : Aeneas.Std.Result β :=
  Aeneas.Std.bind r (fun a => Aeneas.Std.Result.ok (f a))

theorem result_vis_eq_fail {α : Type} (i : RustEffect.Input)
    (k : RustEffect.Output i → Aeneas.Std.Result α) :
    ∃ e, Aeneas.Std.Result.vis i k = Aeneas.Std.Result.fail e := by
  cases i with
  | fail e =>
    refine ⟨e, ?_⟩
    rw [Aeneas.Std.Result.fail_eq_vis]
    congr 1
    funext x
    exact PEmpty.elim x

theorem resMap_ok {α β : Type} (f : α → β) (a : α) :
    resMap f (Aeneas.Std.Result.ok a) = Aeneas.Std.Result.ok (f a) := by
  simp [resMap]

theorem resMap_id {α : Type} (r : Aeneas.Std.Result α) : resMap (fun x => x) r = r := by
  cases r with
  | ret a => simp [resMap]
  | vis i k =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k
    rw [he]; simp [resMap]
  | div => simp [resMap]

theorem resMap_bind {α β γ : Type} (f : α → β) (r : Aeneas.Std.Result α)
    (k : β → Aeneas.Std.Result γ) :
    (resMap f r >>= k) = (r >>= fun a => k (f a)) := by
  cases r with
  | ret a => simp [resMap, bind_tc_eq]
  | vis i k' =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k'
    rw [he]; simp [resMap, bind_tc_eq]
  | div => simp [resMap, bind_tc_eq]

theorem resMap_std_bind {α β γ : Type} (f : α → β) (r : Aeneas.Std.Result α)
    (k : β → Aeneas.Std.Result γ) :
    Aeneas.Std.bind (resMap f r) k = Aeneas.Std.bind r (fun a => k (f a)) := by
  cases r with
  | ret a => simp [resMap]
  | vis i k' =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k'
    rw [he]; simp [resMap]
  | div => simp [resMap]

theorem std_bind_assoc {α β γ : Type} (r : Result α) (f : α → Result β) (g : β → Result γ) :
    Aeneas.Std.bind (Aeneas.Std.bind r f) g = Aeneas.Std.bind r (fun a => Aeneas.Std.bind (f a) g) := by
  cases r with
  | ret a => simp only [bind_ok]
  | vis i k =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k
    rw [he]; simp only [bind_fail]
  | div => simp only [bind_div]

theorem res_ok_inj {α : Type} {a b : α} (h : ok a = ok b) : a = b := by
  have hm := congrArg Result.match h
  simp only [Result.match.ok] at hm
  cases hm; rfl

theorem res_bind_eq_ok {α β : Type} {r : Result α} {k : α → Result β} {b : β}
    (h : Aeneas.Std.bind r k = ok b) : ∃ a, r = ok a ∧ k a = ok b := by
  cases r with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k' => obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he] at h; simp at h
  | div => simp at h

theorem resMap_std_bind_right {α β γ : Type} (f : β → γ) (r : Result α) (k : α → Result β) :
    resMap f (Aeneas.Std.bind r k) = Aeneas.Std.bind r (fun a => resMap f (k a)) := by
  simp only [resMap, std_bind_assoc]

/-- `OracleBoundedRes liftVal f B`: `f : Hash → Result β` factors as `resMap (fun a => liftVal a H) (g H)`
for an `OracleBounded g B` function `g : Hash → Result α`. -/
def OracleBoundedRes {α β : Type} (liftVal : α → Hash → β)
    (f : Hash → Aeneas.Std.Result β) (B : Nat) : Prop :=
  ∃ g : Hash → Aeneas.Std.Result α,
    OracleBounded g B ∧
    ∀ H, f H = resMap (fun a => liftVal a H) (g H)

/-- Trivial lifter for `Hash`-independent result types. -/
abbrev idLift (α : Type) : α → Hash → α := fun a _ => a

theorem obRes_iff_ob {α : Type} (f : Hash → Result α) (B : Nat) :
    OracleBoundedRes (idLift α) f B ↔ OracleBounded f B := by
  constructor
  · rintro ⟨g, hg, heq⟩
    have hfg : g = f := funext fun H => by rw [heq H, resMap_id]
    rwa [← hfg]
  · intro hf
    exact ⟨f, hf, fun H => (resMap_id (f H)).symm⟩

theorem ob_const {α : Type} (a : α) : OracleBounded (fun _ => a) 0 :=
  ⟨.done a, fun _ => rfl, fun _ => Nat.zero_le _⟩

theorem ob_map {α β : Type} (h : α → β) {f : Hash → α} {B : Nat}
    (hf : OracleBounded f B) : OracleBounded (fun H => h (f H)) B := by
  rcases hf with ⟨p, hev, hq⟩
  refine ⟨progBind p (fun a => .done (h a)), ?_, ?_⟩
  · intro H; rw [evalProgram_progBind, hev H]; rfl
  · intro H; rw [queries_progBind]; simp [queries, hq H]

theorem ob_mono {α : Type} {f : Hash → α} {B1 B2 : Nat}
    (hf : OracleBounded f B1) (hle : B1 ≤ B2) : OracleBounded f B2 := by
  rcases hf with ⟨p, hev, hq⟩
  exact ⟨p, hev, fun H => (hq H).trans hle⟩

theorem obRes_mono {α β : Type} {liftVal : α → Hash → β} {f : Hash → Result β} {B1 B2 : Nat}
    (hf : OracleBoundedRes liftVal f B1) (hle : B1 ≤ B2) : OracleBoundedRes liftVal f B2 := by
  rcases hf with ⟨g, hg, heq⟩
  exact ⟨g, ob_mono hg hle, heq⟩

theorem obRes_const {α : Type} (r : Result α) :
    OracleBoundedRes (idLift α) (fun _ => r) 0 :=
  ⟨fun _ => r, ob_const r, fun _ => (resMap_id r).symm⟩

theorem obRes_const_lift {α β : Type} (liftVal : α → Hash → β) (r : Result α) :
    OracleBoundedRes liftVal (fun H => resMap (fun a => liftVal a H) r) 0 :=
  ⟨fun _ => r, ob_const r, fun _ => rfl⟩

theorem obRes_ok_lift {α β : Type} (liftVal : α → Hash → β) (a : α) :
    OracleBoundedRes liftVal (fun H => ok (liftVal a H)) 0 :=
  ⟨fun _ => ok a, ob_const (ok a), fun H => (resMap_ok (fun x => liftVal x H) a).symm⟩

theorem obRes_digest (parts : Slice (Slice U8)) :
    OracleBoundedRes (idLift (Array U8 32#usize))
      (fun H => Asm.oracleDigest.digest H parts) 1 := by
  rw [obRes_iff_ob]
  refine ⟨.ask (Asm.digestAddress parts) (fun st => .done (ok (Asm.sourceState st))), ?_, ?_⟩
  · intro H; rfl
  · intro H; simp [queries]

theorem obRes_digest_into (parts : Slice (Slice U8)) (out : Array U8 32#usize) :
    OracleBoundedRes (idLift (Array U8 32#usize))
      (fun H => Asm.oracleDigest.digest_into H parts out) 1 := by
  rw [obRes_iff_ob]
  refine ⟨.ask (Asm.digestAddress parts) (fun st => .done (ok (Asm.sourceState st))), ?_, ?_⟩
  · intro H; rfl
  · intro H; simp [queries]

theorem obRes_bind {α₁ β₁ α₂ β₂ : Type}
    {lift1 : α₁ → Hash → β₁} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result β₁} {k : β₁ → Hash → Result β₂} {B1 B2 : Nat}
    (hf : OracleBoundedRes lift1 f B1)
    (hk : ∀ a, OracleBoundedRes lift2 (fun H => k (lift1 a H) H) B2) :
    OracleBoundedRes lift2 (fun H => f H >>= fun x => k x H) (B1 + B2) := by
  rcases hf with ⟨gf, ⟨pf, hfev, hfq⟩, hfeq⟩
  choose gk hgk hkeq using hk
  choose pk hkev hkq using hgk
  refine ⟨fun H => gf H >>= fun a => gk a H, ?_, ?_⟩
  · refine ⟨progBind pf (fun r => match r.match with
      | .ok a => pk a
      | .vis i _ => match i with | .fail e => .done (Result.fail e)
      | .div => .done Result.div), ?_, ?_⟩
    · intro H
      rw [evalProgram_progBind, hfev H]
      cases h : gf H with
      | ret a =>
        dsimp only
        rw [h]
        simp only [Result.match.ok, bind_tc_eq, bind_ok]
        exact hkev a H
      | vis i k' =>
        dsimp only
        rw [h]
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'
        rw [he]
        simp only [Result.match.fail, evalProgram, bind_tc_eq, bind_fail]
      | div =>
        dsimp only
        rw [h]
        simp only [Result.match.div, evalProgram, bind_tc_eq, bind_div]
    · intro H
      rw [queries_progBind, hfev H]
      have h1 := hfq H
      cases h : gf H with
      | ret a =>
        simp only [Result.match.ok]
        have h2 := hkq a H; omega
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'
        rw [he]
        simp only [Result.match.fail, queries]; omega
      | div =>
        simp only [Result.match.div, queries]; omega
  · intro H
    dsimp only
    rw [hfeq H, resMap_bind]
    cases h : gf H with
    | ret a =>
      simp only [bind_tc_eq, bind_ok]
      exact hkeq a H
    | vis i k' =>
      obtain ⟨e, he⟩ := result_vis_eq_fail i k'
      rw [he]
      simp [resMap, bind_tc_eq, bind_fail]
    | div =>
      simp [resMap, bind_tc_eq, bind_div]

theorem obRes_bind_sub {α₁ β₁ α₂ β₂ : Type}
    {lift1 : α₁ → Hash → β₁} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result β₁} {k : β₁ → Hash → Result β₂} {B1 B : Nat}
    (hf : OracleBoundedRes lift1 f B1)
    (hle : B1 ≤ B)
    (hk : ∀ a, OracleBoundedRes lift2 (fun H => k (lift1 a H) H) (B - B1)) :
    OracleBoundedRes lift2 (fun H => f H >>= fun x => k x H) B :=
  obRes_mono (obRes_bind hf hk) (by omega)

theorem obRes_bind_id_sub {α₁ α₂ β₂ : Type}
    {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result α₁} {k : α₁ → Hash → Result β₂} {B1 B : Nat}
    (hf : OracleBoundedRes (idLift α₁) f B1)
    (hle : B1 ≤ B)
    (hk : ∀ a, OracleBoundedRes lift2 (fun H => k a H) (B - B1)) :
    OracleBoundedRes lift2 (fun H => f H >>= fun x => k x H) B :=
  obRes_bind_sub hf hle hk

theorem from_residual_never {α E : Type} (r : core.result.Result Never E) :
    ∃ e : E, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame E) r = ok (core.result.Result.Err e) := by
  cases r with
  | Ok n => cases n
  | Err e =>
    refine ⟨e, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_tc_eq, bind_ok]

theorem obRes_bind_const {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    (r : Result α₁) {k : α₁ → Hash → Result β₂} {B : Nat}
    (hk : ∀ a, OracleBoundedRes lift2 (fun H => k a H) B) :
    OracleBoundedRes lift2 (fun H => r >>= fun a => k a H) B := by
  simpa [Nat.zero_add] using
    (obRes_bind (lift1 := idLift α₁) (lift2 := lift2) (B1 := 0) (B2 := B)
      (obRes_const r) hk)

theorem obRes_ite {α β : Type} {liftVal : α → Hash → β}
    (c : Prop) [Decidable c] {f g : Hash → Result β} {B : Nat}
    (hf : c → OracleBoundedRes liftVal f B)
    (hg : ¬ c → OracleBoundedRes liftVal g B) :
    OracleBoundedRes liftVal (fun H => if c then f H else g H) B := by
  by_cases hc : c
  · simpa [hc] using hf hc
  · simpa [hc] using hg hc

theorem obRes_congr {α β : Type} {liftVal : α → Hash → β} {f g : Hash → Result β} {B : Nat}
    (hfg : ∀ H, f H = g H) (hg : OracleBoundedRes liftVal g B) :
    OracleBoundedRes liftVal f B := by
  rcases hg with ⟨gg, hgg, hgeq⟩
  exact ⟨gg, hgg, fun H => by rw [hfg H, hgeq H]⟩

theorem res_bind_congr_ok {α β : Type} (r : Result α) {k1 k2 : α → Result β}
    (h : ∀ a, r = ok a → k1 a = k2 a) :
    (r >>= k1) = (r >>= k2) := by
  cases r with
  | ret a => simp only [bind_tc_eq, bind_ok]; exact h a rfl
  | vis i k =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k
    rw [he]; simp only [bind_tc_eq, bind_fail]
  | div => simp only [bind_tc_eq, bind_div]

theorem res_bind_congr_ok' {α β : Type} (r : Result α) {k1 k2 : α → Result β}
    (h : ∀ a, r = ok a → k1 a = k2 a) :
    Aeneas.Std.bind r k1 = Aeneas.Std.bind r k2 := by
  simpa only [bind_tc_eq] using res_bind_congr_ok r h

theorem obRes_loop_step {α β γ : Type} {liftVal : α → Hash → β}
    (body : γ → Hash → Result (ControlFlow γ β)) (x : γ) (B : Nat)
    (h : OracleBoundedRes liftVal (fun H => body x H >>= fun cf => match cf with
      | .cont y => loop (fun z => body z H) y
      | .done r => ok r) B) :
    OracleBoundedRes liftVal (fun H => loop (fun z => body z H) x) B := by
  refine obRes_congr (fun H => ?_) h
  rw [loop]
  simp only [bind_tc_eq]
  apply res_bind_congr_ok'; intro cf _
  cases cf <;> rfl

theorem loop_step_2 {α β δ : Type} (f : α → β → Result (ControlFlow (α × β) δ))
    (a : α) (b : β) :
    loop (fun (x, y) => f x y) (a, b) =
      Aeneas.Std.bind (f a b) (fun cf => match cf with
        | .cont (a', b') => loop (fun (x, y) => f x y) (a', b')
        | .done r => ok r) := by
  rw [loop]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

theorem loop_step_3 {α β γ δ : Type} (f : α → β → γ → Result (ControlFlow (α × β × γ) δ))
    (a : α) (b : β) (c : γ) :
    loop (fun (x, y, z) => f x y z) (a, b, c) =
      Aeneas.Std.bind (f a b c) (fun cf => match cf with
        | .cont (a', b', c') => loop (fun (x, y, z) => f x y z) (a', b', c')
        | .done r => ok r) := by
  rw [loop]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

theorem loop_step_4 {α β γ δ ε : Type} (f : α → β → γ → δ → Result (ControlFlow (α × β × γ × δ) ε))
    (a : α) (b : β) (c : γ) (d : δ) :
    loop (fun (x, y, z, w) => f x y z w) (a, b, c, d) =
      Aeneas.Std.bind (f a b c d) (fun cf => match cf with
        | .cont (a', b', c', d') => loop (fun (x, y, z, w) => f x y z w) (a', b', c', d')
        | .done r => ok r) := by
  rw [loop]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

theorem loop_step_5 {α β γ δ ε ζ : Type}
    (f : α → β → γ → δ → ε → Result (ControlFlow (α × β × γ × δ × ε) ζ))
    (a : α) (b : β) (c : γ) (d : δ) (e : ε) :
    loop (fun (x, y, z, w, u) => f x y z w u) (a, b, c, d, e) =
      Aeneas.Std.bind (f a b c d e) (fun cf => match cf with
        | .cont (a', b', c', d', e') => loop (fun (x, y, z, w, u) => f x y z w u) (a', b', c', d', e')
        | .done r => ok r) := by
  rw [loop]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

theorem loop_step_6 {α β γ δ ε ζ η : Type}
    (f : α → β → γ → δ → ε → ζ → Result (ControlFlow (α × β × γ × δ × ε × ζ) η))
    (a : α) (b : β) (c : γ) (d : δ) (e : ε) (g : ζ) :
    loop (fun (x, y, z, w, u, v) => f x y z w u v) (a, b, c, d, e, g) =
      (f a b c d e g >>= fun cf => match cf with
        | .cont (a', b', c', d', e', g') => loop (fun (x, y, z, w, u, v) => f x y z w u v) (a', b', c', d', e', g')
        | .done r => ok r) := by
  rw [loop]; simp only [bind_tc_eq]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

theorem loop_step_7 {α β γ δ ε ζ η θ : Type}
    (f : α → β → γ → δ → ε → ζ → η → Result (ControlFlow (α × β × γ × δ × ε × ζ × η) θ))
    (a : α) (b : β) (c : γ) (d : δ) (e : ε) (g : ζ) (h : η) :
    loop (fun (x, y, z, w, u, v, t) => f x y z w u v t) (a, b, c, d, e, g, h) =
      (f a b c d e g h >>= fun cf => match cf with
        | .cont (a', b', c', d', e', g', h') =>
          loop (fun (x, y, z, w, u, v, t) => f x y z w u v t) (a', b', c', d', e', g', h')
        | .done r => ok r) := by
  rw [loop]; simp only [bind_tc_eq]; apply res_bind_congr_ok'; intro cf _; cases cf <;> rfl

theorem prod_match_mk {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    (let (x, y) := (a, b); f x y) = f a b := rfl

theorem opt_match_none {α β : Type} (n : β) (s : α → β) :
    (match (none : Option α) with | none => n | some a => s a) = n := rfl

theorem opt_match_some {α β : Type} (a : α) (n : β) (s : α → β) :
    (match (some a : Option α) with | none => n | some x => s x) = s a := rfl

theorem cf_match_done {α β γ : Type} (r : β) (fc : α → γ) (fd : β → γ) :
    (match (ControlFlow.done r : ControlFlow α β) with | .cont a => fc a | .done b => fd b) = fd r := rfl

theorem cf_match_cont {α β γ : Type} (a : α) (fc : α → γ) (fd : β → γ) :
    (match (ControlFlow.cont a : ControlFlow α β) with | .cont x => fc x | .done b => fd b) = fc a := rfl

/-! ## 2. Lifters for `Transcript`, `SemanticTranscript`, and `r1_semantic.Verified` -/

abbrev TrData := Array U8 32#usize

def liftTr (st : TrData) (H : Hash) : transcript.Transcript Hash :=
  { state := st, hash := H }

def liftTrPair (α : Type) (p : α × TrData) (H : Hash) : α × transcript.Transcript Hash :=
  (p.1, liftTr p.2 H)

structure SemData where
  state : Array U8 32#usize
  next_row : U8

def liftSem (s : SemData) (H : Hash) : r1_wire.SemanticTranscript Hash :=
  { state := s.state, hash := H, next_row := s.next_row }

theorem sem_state_ob (s : SemData) :
    OracleBoundedRes (idLift (Array U8 32#usize))
      (fun H => r1_wire.SemanticTranscript.impl.state Asm.oracleDigest (liftSem s H)) 0 := by
  unfold r1_wire.SemanticTranscript.impl.state liftSem
  exact obRes_const (ok s.state)

def liftSemRes (r : core.result.Result SemData r1_wire.Error) (H : Hash) :
    core.result.Result (r1_wire.SemanticTranscript Hash) r1_wire.Error :=
  match r with
  | .Ok s => .Ok (liftSem s H)
  | .Err e => .Err e

def liftSemPair (α : Type) (p : α × SemData) (H : Hash) : α × r1_wire.SemanticTranscript Hash :=
  (p.1, liftSem p.2 H)

abbrev VerData := r1_semantic.Verified Unit

def liftVer (v : VerData) (H : Hash) : r1_semantic.Verified Hash :=
  { v with transcript := { v.transcript with hash := H } }

def liftVerRes (r : core.result.Result VerData r1_wire.Error) (H : Hash) :
    core.result.Result (r1_semantic.Verified Hash) r1_wire.Error :=
  match r with
  | .Ok v => .Ok (liftVer v H)
  | .Err e => .Err e

def dummyUnitDigest : aspis_core.digest.Digest32 Unit where
  coremarkerCopyInst := { cloneInst := { clone := fun _ => ok () } }
  digest _ _ := ok (Array.repeat 32#usize 0#u8)
  digest_into _ _ out := ok out

/-! ## 3. Small `Usize` / `Range` Loop Helpers (using `I1.PlatformWord64`) -/

theorem pv_usize_numBits (_platform : I1.PlatformWord64) : 32 ≤ UScalarTy.Usize.numBits :=
  PlatformWord.usize_numBits_ge_32

theorem pv_usize_max_ge (_platform : I1.PlatformWord64) : 1000000 ≤ UScalar.max .Usize := by
  have hm := PlatformWord.uscalar_usize_max_ge
  omega

theorem pv_usize_wrapping_add_val (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 1000000) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b (by omega)

def pvMkUsize (n : Nat) : Usize :=
  ⟨BitVec.ofNat System.Platform.numBits n⟩

theorem pvMkUsize_val (_platform : I1.PlatformWord64) (n : Nat) (hn : n < 1000000) :
    (pvMkUsize n).val = n := by
  change (BitVec.ofNat System.Platform.numBits n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact PlatformWord.mod_two_pow_numBits_of_lt_2_32 (by omega)

theorem pv_range_next_lt (platform : I1.PlatformWord64)
    (s e : Usize) (hlt : s.val < e.val) (he : e.val < 1000000) :
    ∃ s' : Usize, s'.val = s.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
        ok (some s, { start := s', «end» := e }) := by
  have hm := pv_usize_max_ge platform
  have hmax : s.val < UScalar.max .Usize := by omega
  let s' := pvMkUsize (s.val + 1)
  have hs'v : s'.val = s.val + 1 := pvMkUsize_val platform (s.val + 1) (by omega)
  refine ⟨s', hs'v, ?_⟩
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hmax, hlt, bind_tc_eq, bind_ok]
  apply UScalar.eq_of_val_eq
  rw [hs'v]
  exact Usize.ofNatCore_val_eq _

theorem pv_range_next_ge (s e : Usize) (hge : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  have hnotlt : ¬ (s.val < e.val) := by omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, hnotlt]

/-! ## 4. `Transcript` & `SemanticTranscript` Query Bounds -/

theorem transcript_new_ob (st : Array U8 32#usize) (variant : transport.Variant) :
    OracleBoundedRes liftTr
      (fun H => transcript.Transcript.new Asm.oracleDigest H st variant) 1 := by
  unfold transcript.Transcript.new
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro s2
  refine obRes_bind_sub (obRes_digest s2) (by decide) fun a => ?_
  exact obRes_ok_lift liftTr a

theorem transcript_resume_ob (st : Array U8 32#usize) :
    OracleBoundedRes liftTr
      (fun H => transcript.Transcript.resume Asm.oracleDigest H st) 0 := by
  unfold transcript.Transcript.resume
  exact obRes_ok_lift liftTr st

theorem transcript_absorb_ob (st : TrData) (row : U8) (payload : Slice U8) :
    OracleBoundedRes liftTr
      (fun H => transcript.Transcript.absorb Asm.oracleDigest (liftTr st H) row payload) 1 := by
  unfold transcript.Transcript.absorb liftTr
  dsimp only
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro s3
  refine obRes_bind_sub (obRes_digest s3) (by decide) fun a => ?_
  exact obRes_ok_lift liftTr a

theorem transcript_block_ob (st : TrData) (row : U8) (payload : Slice U8) :
    OracleBoundedRes (liftTrPair (Array U8 32#usize))
      (fun H => transcript.Transcript.block Asm.oracleDigest (liftTr st H) row payload) 3 := by
  unfold transcript.Transcript.block
  refine obRes_bind_sub (transcript_absorb_ob st row payload) (by decide) fun st1 => ?_
  dsimp only [liftTr]
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro s2
  refine obRes_bind_sub (obRes_digest s2) (by decide) fun blk => ?_
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro s5
  refine obRes_bind_sub (obRes_digest s5) (by decide) fun a => ?_
  exact obRes_ok_lift (liftTrPair (Array U8 32#usize)) (blk, a)

theorem transcript_scalar_k_ob (st : TrData) (row : U8) (payload : Slice U8) :
    OracleBoundedRes (liftTrPair aspis_core.field.QM31)
      (fun H => transcript.Transcript.scalar_k Asm.oracleDigest (liftTr st H) row payload) 3 := by
  unfold transcript.Transcript.scalar_k
  refine obRes_bind_sub (transcript_block_ob st row payload) (by decide) fun p => ?_
  rcases p with ⟨a, st1⟩
  dsimp only [liftTrPair]
  apply obRes_bind_const; intro out
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  exact obRes_ok_lift (liftTrPair aspis_core.field.QM31) (out, st1)

theorem transcript_scalar_ob (st : TrData) (row : U8) (payload : Slice U8) (nonzero : Bool) :
    OracleBoundedRes (liftTrPair aspis_core.field.wide_exact.WideExact)
      (fun H => transcript.Transcript.scalar Asm.oracleDigest (liftTr st H) row payload nonzero) 3 := by
  unfold transcript.Transcript.scalar
  refine obRes_bind_sub (transcript_block_ob st row payload) (by decide) fun p => ?_
  rcases p with ⟨blk, st1⟩
  dsimp only [liftTrPair]
  apply obRes_bind_const; intro out
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  exact obRes_ok_lift (liftTrPair aspis_core.field.wide_exact.WideExact) (out, st1)

theorem transcript_queries_ob (st : TrData) (row : U8) (payload : Slice U8) :
    OracleBoundedRes (liftTrPair (core.result.Result (Array U32 22#usize) verifier.Error))
      (fun H => transcript.Transcript.queries Asm.oracleDigest (liftTr st H) row payload) 17 := by
  unfold transcript.Transcript.queries
  refine obRes_bind_sub (transcript_absorb_ob st row payload) (by decide) fun st1 => ?_
  dsimp only [liftTr]
  repeat (
    first
    | (apply obRes_bind_const; intro _)
    | (refine obRes_bind_id_sub (obRes_digest _) (by decide) fun _ => ?_)
    | (split)
    | (exact obRes_mono (obRes_ok_lift (liftTrPair _) (_, _)) (Nat.zero_le _))
  )

theorem sem_new_ob (pubBytes : Slice U8) (c1Root : Array U8 32#usize) :
    OracleBoundedRes liftSemRes
      (fun H => r1_wire.SemanticTranscript.new Asm.oracleDigest H pubBytes c1Root) 1 := by
  unfold r1_wire.SemanticTranscript.new
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro cf
  cases cf with
  | Continue val =>
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro s3
    refine obRes_bind_id_sub (obRes_digest s3) (by decide) fun a1 => ?_
    exact obRes_ok_lift liftSemRes (core.result.Result.Ok ⟨a1, 0#u8⟩)
  | Break residual =>
    obtain ⟨e, he⟩ := from_residual_never (α := r1_wire.SemanticTranscript Hash) residual
    refine obRes_congr (fun _ => he) ?_
    exact obRes_mono (obRes_ok_lift liftSemRes (core.result.Result.Err e)) (Nat.zero_le _)

theorem sem_sample_block_validated_ob (s : SemData) (row : U8) (framed : Slice U8) :
    OracleBoundedRes (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
      (fun H => r1_wire.SemanticTranscript.sample_block_validated Asm.oracleDigest (liftSem s H) row framed) 3 := by
  unfold r1_wire.SemanticTranscript.sample_block_validated liftSem
  dsimp only
  apply obRes_ite
  · intro _
    exact obRes_mono
      (obRes_ok_lift (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
        (core.result.Result.Err (r1_wire.Error.RowOrder s.next_row row), s)) (Nat.zero_le _)
  · intro _
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro s2
    refine obRes_bind_id_sub (obRes_digest s2) (by decide) fun absorbed => ?_
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro s5
    refine obRes_bind_id_sub (obRes_digest s5) (by decide) fun blk => ?_
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro s8
    refine obRes_bind_id_sub (obRes_digest s8) (by decide) fun a => ?_
    apply obRes_bind_const; intro i1
    exact obRes_ok_lift (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
      (core.result.Result.Ok blk, ⟨a, i1⟩)

theorem sem_semantic_validated_ob (s : SemData) (rec : r1_wire.ValidatedRecord) :
    OracleBoundedRes (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
      (fun H => r1_wire.SemanticTranscript.semantic_validated Asm.oracleDigest (liftSem s H) rec) 3 := by
  unfold r1_wire.SemanticTranscript.semantic_validated
  apply obRes_bind_const; intro row
  apply obRes_ite
  · intro _
    exact obRes_mono
      (obRes_ok_lift (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
        (core.result.Result.Err r1_wire.Error.InvalidRow, s)) (Nat.zero_le _)
  · intro _
    apply obRes_bind_const; intro framed
    refine obRes_bind_sub (sem_sample_block_validated_ob s row framed) (by decide) fun p => ?_
    rcases p with ⟨r, s1⟩
    dsimp only [liftSemPair]
    apply obRes_bind_const; intro cf
    cases cf with
    | Continue val =>
      apply obRes_bind_const; intro q
      exact obRes_ok_lift (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
        (core.result.Result.Ok q, s1)
    | Break residual =>
      apply obRes_bind_const; intro r1
      exact obRes_ok_lift (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error)) (r1, s1)

theorem sem_circle_validated_ob (s : SemData) (rec : r1_wire.ValidatedRecord) :
    OracleBoundedRes (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
      (fun H => r1_wire.SemanticTranscript.circle_validated Asm.oracleDigest (liftSem s H) rec) 3 := by
  unfold r1_wire.SemanticTranscript.circle_validated
  apply obRes_bind_const; intro row
  split
  · apply obRes_bind_const; intro framed
    refine obRes_bind_sub (sem_sample_block_validated_ob s _ framed) (by decide) fun p => ?_
    rcases p with ⟨r, s1⟩
    dsimp only [liftSemPair]
    apply obRes_bind_const; intro cf
    cases cf with
    | Continue val =>
      apply obRes_bind_const; intro scp
      exact obRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (core.result.Result.Ok scp, s1)
    | Break residual =>
      apply obRes_bind_const; intro r1
      exact obRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error)) (r1, s1)
  · apply obRes_bind_const; intro framed
    refine obRes_bind_sub (sem_sample_block_validated_ob s _ framed) (by decide) fun p => ?_
    rcases p with ⟨r, s1⟩
    dsimp only [liftSemPair]
    apply obRes_bind_const; intro cf
    cases cf with
    | Continue val =>
      apply obRes_bind_const; intro scp
      exact obRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (core.result.Result.Ok scp, s1)
    | Break residual =>
      apply obRes_bind_const; intro r1
      exact obRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error)) (r1, s1)
  · exact obRes_mono
      (obRes_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
        (core.result.Result.Err r1_wire.Error.InvalidRow, s)) (Nat.zero_le _)

/-! ## 5. `r1_wire.begin` (`≤ 45`) and `r1_semantic.verify_unobserved` (`≤ 82`) -/

theorem r1_wire_begin_ob (pref : r1_wire.Prefix) (s : SemData) :
    OracleBoundedRes (liftSemPair (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error))
      (fun H => r1_wire.begin Asm.oracleDigest pref (liftSem s H)) 45 := by
  unfold r1_wire.begin
  repeat (
    first
    | (apply obRes_bind_const; intro _)
    | (refine obRes_bind_sub (sem_semantic_validated_ob _ _) (by decide) fun p => ?_;
       rcases p with ⟨_, _⟩; dsimp only [liftSemPair])
    | (split)
    | (exact obRes_mono (obRes_ok_lift (liftSemPair _) (_, _)) (Nat.zero_le _))
  )

abbrev RoundsData :=
  core.result.Result
    (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × SemData ×
      Array (Array aspis_core.field.QM31 3#usize) 10#usize)
    r1_wire.Error

def liftRoundsRes (p : RoundsData) (H : Hash) :
    core.result.Result
      (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
        r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
      r1_wire.Error :=
  match p with
  | .Ok (a, b, st, c) => .Ok (a, b, liftSem st H, c)
  | .Err e => .Err e

theorem r1_semantic_round_ob (pref : r1_wire.Prefix) (s : SemData)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : Usize)
    (round_checks : Array (Array aspis_core.field.QM31 3#usize) 10#usize) :
    OracleBoundedRes liftRoundsRes
      (fun H => r1_semantic.semantic_round Asm.oracleDigest pref (liftSem s H) alpha running round round_checks) 3 := by
  unfold r1_semantic.semantic_round
  repeat (
    first
    | (apply obRes_bind_const; intro _)
    | (refine obRes_bind_sub (sem_semantic_validated_ob _ _) (by decide) fun p => ?_;
       rcases p with ⟨_, _⟩; dsimp only [liftSemPair])
    | (apply obRes_ite <;> intro _)
    | (split)
    | (rename_i residual;
       obtain ⟨e, he⟩ := from_residual_never
         (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
           r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
         residual;
       refine obRes_congr (fun _ => he) ?_;
       exact obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e)) (Nat.zero_le _))
    | (exact obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err _)) (Nat.zero_le _))
    | (exact obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Ok (_, _, _, _))) (Nat.zero_le _))
  )

theorem r1_semantic_rounds_ob (pref : r1_wire.Prefix) (s : SemData) :
    OracleBoundedRes liftRoundsRes
      (fun H => r1_semantic.semantic_rounds Asm.oracleDigest pref (liftSem s H)) 30 := by
  unfold r1_semantic.semantic_rounds
  apply obRes_bind_const; intro r
  apply obRes_bind_const; intro cf
  cases cf with
  | Break residual =>
    obtain ⟨e, he⟩ := from_residual_never
      (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
        r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
      residual
    refine obRes_congr (fun _ => he) ?_
    exact obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e)) (Nat.zero_le _)
  | Continue vr =>
    apply obRes_bind_const; intro r1
    apply obRes_bind_const; intro cf1
    cases cf1 with
    | Break residual =>
      obtain ⟨e, he⟩ := from_residual_never
        (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
          r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
        residual
      refine obRes_congr (fun _ => he) ?_
      exact obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e)) (Nat.zero_le _)
    | Continue val =>
      apply obRes_bind_const; intro running
      dsimp +zeta +zetaHave only
      have handle : ∀ {B : Nat} (s0 : SemData) (al : Array aspis_core.field.QM31 10#usize)
          (run : aspis_core.field.QM31) (rnd : Usize)
          (rc : Array (Array aspis_core.field.QM31 3#usize) 10#usize)
          (k : Hash → core.result.Result (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
            r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) r1_wire.Error →
            Result (core.result.Result (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
              r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) r1_wire.Error)),
          3 ≤ B →
          (∀ r, OracleBoundedRes liftRoundsRes (fun H => k H (liftRoundsRes r H)) (B - 3)) →
          OracleBoundedRes liftRoundsRes
            (fun H => r1_semantic.semantic_round Asm.oracleDigest pref (liftSem s0 H) al run rnd rc >>= fun r => k H r) B :=
        fun s0 al run rnd rc k hB hk => obRes_bind_sub (r1_semantic_round_ob pref s0 al run rnd rc) hB hk
      -- 10 unrolled rounds, each ≤ 3 queries
      refine handle s _ running 0#usize _ _ (by decide) fun r => ?_
      rcases r with tup | e
      · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        refine handle _ _ _ 1#usize _ _ (by decide) fun r => ?_
        rcases r with tup | e
        · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          refine handle _ _ _ 2#usize _ _ (by decide) fun r => ?_
          rcases r with tup | e
          · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            refine handle _ _ _ 3#usize _ _ (by decide) fun r => ?_
            rcases r with tup | e
            · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              refine handle _ _ _ 4#usize _ _ (by decide) fun r => ?_
              rcases r with tup | e
              · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                refine handle _ _ _ 5#usize _ _ (by decide) fun r => ?_
                rcases r with tup | e
                · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                  refine handle _ _ _ 6#usize _ _ (by decide) fun r => ?_
                  rcases r with tup | e
                  · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                    refine handle _ _ _ 7#usize _ _ (by decide) fun r => ?_
                    rcases r with tup | e
                    · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      refine handle _ _ _ 8#usize _ _ (by decide) fun r => ?_
                      rcases r with tup | e
                      · rcases tup with ⟨_, _, _, _⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                        refine handle _ _ _ 9#usize _ _ (by decide) fun r => ?_
                        rcases r with tup | e
                        · rcases tup with ⟨r10, a10, s10, rc10⟩; simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                          exact obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Ok (r10, a10, s10, rc10))) (Nat.zero_le _)
                        · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obRes_congr (fun _ => he') (obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e')) (Nat.zero_le _))
                      · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obRes_congr (fun _ => he') (obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e')) (Nat.zero_le _))
                    · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obRes_congr (fun _ => he') (obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e')) (Nat.zero_le _))
                  · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obRes_congr (fun _ => he') (obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e')) (Nat.zero_le _))
                · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obRes_congr (fun _ => he') (obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e')) (Nat.zero_le _))
              · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obRes_congr (fun _ => he') (obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e')) (Nat.zero_le _))
            · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obRes_congr (fun _ => he') (obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e')) (Nat.zero_le _))
          · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obRes_congr (fun _ => he') (obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e')) (Nat.zero_le _))
        · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obRes_congr (fun _ => he') (obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e')) (Nat.zero_le _))
      · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; obtain ⟨e', he'⟩ := from_residual_never (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize × r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) (core.result.Result.Err e); exact obRes_congr (fun _ => he') (obRes_mono (obRes_ok_lift liftRoundsRes (core.result.Result.Err e')) (Nat.zero_le _))

theorem r1_semantic_verify_finish_ob
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (pref : r1_wire.Prefix) (s : SemData)
    (ch : aspis_core.state_only_prefix.r0.Challenges) :
    OracleBoundedRes liftVerRes
      (fun H => r1_semantic.verify_finish_unobserved Asm.oracleDigest pub pref (liftSem s H) ch) 36 := by
  unfold r1_semantic.verify_finish_unobserved
  refine obRes_bind_sub (r1_semantic_rounds_ob pref s) (by decide) fun r => ?_
  cases r with
  | Err e =>
    simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    obtain ⟨e', he'⟩ := from_residual_never (α := r1_semantic.Verified Hash) (core.result.Result.Err e)
    refine obRes_congr (fun _ => he') ?_
    exact obRes_mono (obRes_ok_lift liftVerRes (core.result.Result.Err e')) (Nat.zero_le _)
  | Ok tup =>
    rcases tup with ⟨running, alpha, st1, round_checks⟩
    simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    simp only [← bind_tc_eq]
    repeat (
      first
      | (apply obRes_bind_const; intro _)
      | (refine obRes_bind_id_sub (sem_state_ob _) (by decide) fun _ => ?_)
      | (refine obRes_bind_sub (sem_circle_validated_ob _ _) (by decide) fun p => ?_;
         rcases p with ⟨_, _⟩; dsimp only [liftSemPair])
      | (apply obRes_ite <;> intro _)
      | (split)
      | (rename_i residual;
         obtain ⟨e, he⟩ := from_residual_never (α := r1_semantic.Verified Hash) residual;
         refine obRes_congr (fun _ => he) ?_;
         exact obRes_mono (obRes_ok_lift liftVerRes (core.result.Result.Err e)) (Nat.zero_le _))
      | (exact obRes_mono (obRes_ok_lift liftVerRes (core.result.Result.Err _)) (Nat.zero_le _))
      | (exact obRes_mono (obRes_ok_lift liftVerRes (core.result.Result.Ok {
            roots := _, challenges := _, alpha := _, claims := _, extra := _,
            before_z1 := _, state_before_z0 := _, z := _,
            transcript := { state := _, hash := (), next_row := _ },
            round_checks := _, terminal := _, masked_terminal := _ })) (Nat.zero_le _))
    )

theorem r1_semantic_public_transcript_ob
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1Root : Array U8 32#usize) :
    OracleBoundedRes liftSemRes
      (fun H => r1_semantic.public_transcript Asm.oracleDigest pub H c1Root) 1 := by
  unfold r1_semantic.public_transcript
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro cf
  cases cf with
  | Continue val =>
    exact sem_new_ob (alloc.vec.Vec.deref val) c1Root
  | Break residual =>
    obtain ⟨e, he⟩ := from_residual_never (α := r1_wire.SemanticTranscript Hash) residual
    refine obRes_congr (fun _ => he) ?_
    exact obRes_mono (obRes_ok_lift liftSemRes (core.result.Result.Err e)) (Nat.zero_le _)

theorem r1_semantic_verify_unobserved_ob
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (semBytes : Slice U8) :
    OracleBoundedRes liftVerRes
      (fun H => r1_semantic.verify_unobserved Asm.oracleDigest pub semBytes H) 82 := by
  unfold r1_semantic.verify_unobserved
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro cf
  cases cf with
  | Break residual =>
    obtain ⟨e, he⟩ := from_residual_never (α := r1_semantic.Verified Hash) residual
    refine obRes_congr (fun _ => he) ?_
    exact obRes_mono (obRes_ok_lift liftVerRes (core.result.Result.Err e)) (Nat.zero_le _)
  | Continue pref =>
    refine obRes_bind_sub (r1_semantic_public_transcript_ob pub pref.c1_root) (by decide) fun r1 => ?_
    cases r1 with
    | Err e =>
      simp only [liftSemRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
      obtain ⟨e', he'⟩ := from_residual_never (α := r1_semantic.Verified Hash) (core.result.Result.Err e)
      refine obRes_congr (fun _ => he') ?_
      exact obRes_mono (obRes_ok_lift liftVerRes (core.result.Result.Err e')) (Nat.zero_le _)
    | Ok st0 =>
      simp only [liftSemRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
      simp only [← bind_tc_eq]
      refine obRes_bind_sub (r1_wire_begin_ob pref st0) (by decide) fun p => ?_
      rcases p with ⟨r2, st1⟩
      dsimp only [liftSemPair]
      apply obRes_bind_const; intro cf2
      cases cf2 with
      | Break residual =>
        obtain ⟨e, he⟩ := from_residual_never (α := r1_semantic.Verified Hash) residual
        refine obRes_congr (fun _ => he) ?_
        exact obRes_mono (obRes_ok_lift liftVerRes (core.result.Result.Err e)) (Nat.zero_le _)
      | Continue ch =>
        exact r1_semantic_verify_finish_ob pub pref st1 ch

/-! ## 6. `verifier.prepared_claim` (`0`), `second_alpha` (`≤ 3`), `Prepared.new` (`≤ 33`) -/

def mapDotCf (H : Hash) :
    ControlFlow (core.ops.range.Range Usize × VerData × fast_pairing.EbyKDot)
      (core.result.Result aspis_core.field.wide_exact.WideExact verifier.Error) →
    ControlFlow (core.ops.range.Range Usize × r1_semantic.Verified Hash × fast_pairing.EbyKDot)
      (core.result.Result aspis_core.field.wide_exact.WideExact verifier.Error)
  | .cont (it, v, d) => .cont (it, liftVer v H, d)
  | .done r => .done r

theorem prepared_claim_dot_body_indep
    (y1 : Slice U8) (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (point : Usize) (it : core.ops.range.Range Usize) (v : VerData) (dot : fast_pairing.EbyKDot) (H : Hash) :
    verifier.prepared_claim_dot_loop.body Asm.oracleDigest y1 g point it (liftVer v H) dot =
    resMap (mapDotCf H) (verifier.prepared_claim_dot_loop.body dummyUnitDigest y1 g point it v dot) := by
  unfold verifier.prepared_claim_dot_loop.body
  rw [resMap_std_bind_right]
  apply res_bind_congr_ok'; intro p _
  rcases p with ⟨o, iter1⟩
  cases o with
  | none =>
    change (do let we ← fast_pairing.EbyKDot.finish dot; ok (ControlFlow.done (core.result.Result.Ok we))) =
      resMap (mapDotCf H) (do let we ← fast_pairing.EbyKDot.finish dot; ok (ControlFlow.done (core.result.Result.Ok we)))
    rw [resMap_std_bind_right]
    apply res_bind_congr_ok'; intro we _
    rw [resMap_ok]; rfl
  | some l =>
    have hcont : ∀ (iter2 : core.ops.range.Range Usize) (scalar : aspis_core.field.QM31),
        (do
          let we ← Array.index_usize g l
          let (r, dot1) ← fast_pairing.EbyKDot.push dot we scalar
          let r1 ← core.result.Result.map_err
            (verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError Asm.oracleDigest) r ()
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf with
          | .Continue _ => ok (ControlFlow.cont (iter2, liftVer v H, dot1))
          | .Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.field.wide_exact.WideExact (core.convert.FromSame verifier.Error) residual
            ok (ControlFlow.done r2)) =
        resMap (mapDotCf H) (do
          let we ← Array.index_usize g l
          let (r, dot1) ← fast_pairing.EbyKDot.push dot we scalar
          let r1 ← core.result.Result.map_err
            (verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError dummyUnitDigest) r ()
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf with
          | .Continue _ => ok (ControlFlow.cont (iter2, v, dot1))
          | .Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.field.wide_exact.WideExact (core.convert.FromSame verifier.Error) residual
            ok (ControlFlow.done r2)) := by
      intro iter2 scalar
      rw [resMap_std_bind_right]; apply res_bind_congr_ok'; intro we _
      rw [resMap_std_bind_right]; apply res_bind_congr_ok'; intro pr _
      rcases pr with ⟨r, dot1⟩
      cases r with
      | Ok val =>
        change (do
            let r1 ← core.result.Result.map_err
              (verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError Asm.oracleDigest) (core.result.Result.Ok val) ()
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | .Continue _ => ok (ControlFlow.cont (iter2, liftVer v H, dot1))
            | .Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                aspis_core.field.wide_exact.WideExact (core.convert.FromSame verifier.Error) residual
              ok (ControlFlow.done r2)) =
          resMap (mapDotCf H) (do
            let r1 ← core.result.Result.map_err
              (verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError dummyUnitDigest) (core.result.Result.Ok val) ()
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | .Continue _ => ok (ControlFlow.cont (iter2, v, dot1))
            | .Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                aspis_core.field.wide_exact.WideExact (core.convert.FromSame verifier.Error) residual
              ok (ControlFlow.done r2))
        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, resMap_ok]
        rfl
      | Err e =>
        change (do
            let r1 ← core.result.Result.map_err
              (verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError Asm.oracleDigest) (core.result.Result.Err e : core.result.Result Unit Unit) ()
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ => ok (ControlFlow.cont (iter2, liftVer v H, dot1))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                aspis_core.field.wide_exact.WideExact (core.convert.FromSame verifier.Error) residual
              ok (ControlFlow.done r2)) =
          resMap (mapDotCf H) (do
            let r1 ← core.result.Result.map_err
              (verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError dummyUnitDigest) (core.result.Result.Err e : core.result.Result Unit Unit) ()
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ => ok (ControlFlow.cont (iter2, v, dot1))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                aspis_core.field.wide_exact.WideExact (core.convert.FromSame verifier.Error) residual
              ok (ControlFlow.done r2))
        simp only [core.result.Result.map_err,
          verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError,
          verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once,
          core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, resMap_std_bind_right]
        apply res_bind_congr_ok'; intro r2 _
        rw [resMap_ok]; rfl
    have hbranch :
        (if 0#usize ≤ point then
          if point ≤ 2#usize then do
            let a ← Array.index_usize (liftVer v H).claims point
            let scalar1 ← Array.index_usize a l
            ok (liftVer v H, iter1, scalar1)
          else do
            let (v', q) ← match point.val with
              | 3 => do let scalar1 ← Array.index_usize (liftVer v H).extra l; ok (liftVer v H, scalar1)
              | 4 => do let scalar1 ← Array.index_usize (liftVer v H).before_z1 l; ok (liftVer v H, scalar1)
              | _ => do let we ← weights.field y1 l; let scalar1 ← aspis_core.field.wide_exact.WideExact.impl.c0 we; ok (liftVer v H, scalar1)
            ok (v', iter1, q)
        else do
          let (v', q) ← match point.val with
            | 3 => do let scalar1 ← Array.index_usize (liftVer v H).extra l; ok (liftVer v H, scalar1)
            | 4 => do let scalar1 ← Array.index_usize (liftVer v H).before_z1 l; ok (liftVer v H, scalar1)
            | _ => do let we ← weights.field y1 l; let scalar1 ← aspis_core.field.wide_exact.WideExact.impl.c0 we; ok (liftVer v H, scalar1)
          ok (v', iter1, q)) =
        resMap (fun (v', it', sc) => (liftVer v' H, it', sc))
        (if 0#usize ≤ point then
          if point ≤ 2#usize then do
            let a ← Array.index_usize v.claims point
            let scalar1 ← Array.index_usize a l
            ok (v, iter1, scalar1)
          else do
            let (v', q) ← match point.val with
              | 3 => do let scalar1 ← Array.index_usize v.extra l; ok (v, scalar1)
              | 4 => do let scalar1 ← Array.index_usize v.before_z1 l; ok (v, scalar1)
              | _ => do let we ← weights.field y1 l; let scalar1 ← aspis_core.field.wide_exact.WideExact.impl.c0 we; ok (v, scalar1)
            ok (v', iter1, q)
        else do
          let (v', q) ← match point.val with
            | 3 => do let scalar1 ← Array.index_usize v.extra l; ok (v, scalar1)
            | 4 => do let scalar1 ← Array.index_usize v.before_z1 l; ok (v, scalar1)
            | _ => do let we ← weights.field y1 l; let scalar1 ← aspis_core.field.wide_exact.WideExact.impl.c0 we; ok (v, scalar1)
          ok (v', iter1, q)) := by
      have hclaims : (liftVer v H).claims = v.claims := rfl
      have hextra : (liftVer v H).extra = v.extra := rfl
      have hbz1 : (liftVer v H).before_z1 = v.before_z1 := rfl
      rw [hclaims, hextra, hbz1]
      split_ifs
      · rw [resMap_std_bind_right]; apply res_bind_congr_ok'; intro a _
        rw [resMap_std_bind_right]; apply res_bind_congr_ok'; intro sc _
        rw [resMap_ok]
      · rcases point.val with _ | _ | _ | _ | _ | _ <;>
          (simp only [std_bind_assoc, bind_ok, resMap_std_bind_right];
           repeat (apply res_bind_congr_ok'; intro _ _);
           change ok (liftVer v H, iter1, _) = resMap _ (ok (v, iter1, _)); rw [resMap_ok])
      · rcases point.val with _ | _ | _ | _ | _ | _ <;>
          (simp only [std_bind_assoc, bind_ok, resMap_std_bind_right];
           repeat (apply res_bind_congr_ok'; intro _ _);
           change ok (liftVer v H, iter1, _) = resMap _ (ok (v, iter1, _)); rw [resMap_ok])
    change (do
      let triple ←
        (if 0#usize ≤ point then
          if point ≤ 2#usize then do
            let a ← Array.index_usize (liftVer v H).claims point
            let scalar1 ← Array.index_usize a l
            ok (liftVer v H, iter1, scalar1)
          else do
            let (v', q) ← match point.val with
              | 3 => do let scalar1 ← Array.index_usize (liftVer v H).extra l; ok (liftVer v H, scalar1)
              | 4 => do let scalar1 ← Array.index_usize (liftVer v H).before_z1 l; ok (liftVer v H, scalar1)
              | _ => do let we ← weights.field y1 l; let scalar1 ← aspis_core.field.wide_exact.WideExact.impl.c0 we; ok (liftVer v H, scalar1)
            ok (v', iter1, q)
        else do
          let (v', q) ← match point.val with
            | 3 => do let scalar1 ← Array.index_usize (liftVer v H).extra l; ok (liftVer v H, scalar1)
            | 4 => do let scalar1 ← Array.index_usize (liftVer v H).before_z1 l; ok (liftVer v H, scalar1)
            | _ => do let we ← weights.field y1 l; let scalar1 ← aspis_core.field.wide_exact.WideExact.impl.c0 we; ok (liftVer v H, scalar1)
          ok (v', iter1, q))
      let we ← Array.index_usize g l
      let (r, dot1) ← fast_pairing.EbyKDot.push dot we triple.2.2
      let r1 ← core.result.Result.map_err
        (verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError Asm.oracleDigest) r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | .Continue _ => ok (ControlFlow.cont (triple.2.1, triple.1, dot1))
      | .Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          aspis_core.field.wide_exact.WideExact (core.convert.FromSame verifier.Error) residual
        ok (ControlFlow.done r2)) =
      resMap (mapDotCf H) (do
      let triple ←
        (if 0#usize ≤ point then
          if point ≤ 2#usize then do
            let a ← Array.index_usize v.claims point
            let scalar1 ← Array.index_usize a l
            ok (v, iter1, scalar1)
          else do
            let (v', q) ← match point.val with
              | 3 => do let scalar1 ← Array.index_usize v.extra l; ok (v, scalar1)
              | 4 => do let scalar1 ← Array.index_usize v.before_z1 l; ok (v, scalar1)
              | _ => do let we ← weights.field y1 l; let scalar1 ← aspis_core.field.wide_exact.WideExact.impl.c0 we; ok (v, scalar1)
            ok (v', iter1, q)
        else do
          let (v', q) ← match point.val with
            | 3 => do let scalar1 ← Array.index_usize v.extra l; ok (v, scalar1)
            | 4 => do let scalar1 ← Array.index_usize v.before_z1 l; ok (v, scalar1)
            | _ => do let we ← weights.field y1 l; let scalar1 ← aspis_core.field.wide_exact.WideExact.impl.c0 we; ok (v, scalar1)
          ok (v', iter1, q))
      let we ← Array.index_usize g l
      let (r, dot1) ← fast_pairing.EbyKDot.push dot we triple.2.2
      let r1 ← core.result.Result.map_err
        (verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError dummyUnitDigest) r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | .Continue _ => ok (ControlFlow.cont (triple.2.1, triple.1, dot1))
      | .Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          aspis_core.field.wide_exact.WideExact (core.convert.FromSame verifier.Error) residual
        ok (ControlFlow.done r2))
    simp only [bind_tc_eq] at hbranch ⊢
    rw [hbranch, resMap_std_bind, resMap_std_bind_right]
    apply res_bind_congr_ok'; intro triple htr
    rcases triple with ⟨v', iter2, scalar⟩
    have hv' : v' = v := by
      split_ifs at htr
      · obtain ⟨a, _, h1⟩ := res_bind_eq_ok htr
        obtain ⟨sc, _, h2⟩ := res_bind_eq_ok h1
        exact (Prod.mk.inj (res_ok_inj h2)).1.symm
      · obtain ⟨⟨v1', q⟩, h1, h2⟩ := res_bind_eq_ok htr
        have hv1 : v1' = v := by
          rcases hpt : point.val with _ | _ | _ | _ | _ | _
          all_goals
            simp only [hpt] at h1
            first
            | (obtain ⟨sc, _, hok⟩ := res_bind_eq_ok h1; exact (Prod.mk.inj (res_ok_inj hok)).1.symm)
            | (obtain ⟨we, _, h1'⟩ := res_bind_eq_ok h1; obtain ⟨sc, _, hok⟩ := res_bind_eq_ok h1'; exact (Prod.mk.inj (res_ok_inj hok)).1.symm)
        rw [← hv1]
        exact (Prod.mk.inj (res_ok_inj h2)).1.symm
      · obtain ⟨⟨v1', q⟩, h1, h2⟩ := res_bind_eq_ok htr
        have hv1 : v1' = v := by
          rcases hpt : point.val with _ | _ | _ | _ | _ | _
          all_goals
            simp only [hpt] at h1
            first
            | (obtain ⟨sc, _, hok⟩ := res_bind_eq_ok h1; exact (Prod.mk.inj (res_ok_inj hok)).1.symm)
            | (obtain ⟨we, _, h1'⟩ := res_bind_eq_ok h1; obtain ⟨sc, _, hok⟩ := res_bind_eq_ok h1'; exact (Prod.mk.inj (res_ok_inj hok)).1.symm)
        rw [← hv1]
        exact (Prod.mk.inj (res_ok_inj h2)).1.symm
    subst hv'
    exact hcont iter2 scalar

theorem prepared_claim_dot_body_none_end
    (y1 : Slice U8) (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (point s : Usize) (hs : 29 ≤ s.val)
    (v : VerData) (dot : fast_pairing.EbyKDot) :
    verifier.prepared_claim_dot_loop.body dummyUnitDigest y1 g point { start := s, «end» := 29#usize } v dot =
      (do let we ← fast_pairing.EbyKDot.finish dot; ok (ControlFlow.done (core.result.Result.Ok we))) := by
  unfold verifier.prepared_claim_dot_loop.body
  rw [pv_range_next_ge s 29#usize (by simp; omega), bind_ok]
  rfl

theorem prepared_claim_dot_body_some_next
    (y1 : Slice U8) (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (point s s' : Usize)
    (hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := 29#usize } =
      ok (some s, { start := s', «end» := 29#usize }))
    (v : VerData) (dot : fast_pairing.EbyKDot)
    (it' : core.ops.range.Range Usize) (v' : VerData) (dot' : fast_pairing.EbyKDot)
    (hstep : verifier.prepared_claim_dot_loop.body dummyUnitDigest y1 g point
      { start := s, «end» := 29#usize } v dot = ok (ControlFlow.cont (it', v', dot'))) :
    it' = { start := s', «end» := 29#usize } := by
  let itNext : core.ops.range.Range Usize := { start := s', «end» := 29#usize }
  unfold verifier.prepared_claim_dot_loop.body at hstep
  rw [hnext, bind_ok] at hstep
  have hbr_def :
      (do
        let triple ←
          (if 0#usize ≤ point then
            if point ≤ 2#usize then do
              let a ← Array.index_usize v.claims point
              let scalar1 ← Array.index_usize a s
              ok (v, itNext, scalar1)
            else do
              let (v1, q) ← match point.val with
                | 3 => do let scalar1 ← Array.index_usize v.extra s; ok (v, scalar1)
                | 4 => do let scalar1 ← Array.index_usize v.before_z1 s; ok (v, scalar1)
                | _ => do let we ← weights.field y1 s; let scalar1 ← aspis_core.field.wide_exact.WideExact.impl.c0 we; ok (v, scalar1)
              ok (v1, itNext, q)
          else do
            let (v1, q) ← match point.val with
              | 3 => do let scalar1 ← Array.index_usize v.extra s; ok (v, scalar1)
              | 4 => do let scalar1 ← Array.index_usize v.before_z1 s; ok (v, scalar1)
              | _ => do let we ← weights.field y1 s; let scalar1 ← aspis_core.field.wide_exact.WideExact.impl.c0 we; ok (v, scalar1)
            ok (v1, itNext, q))
        let we ← Array.index_usize g s
        let (r, dot1) ← fast_pairing.EbyKDot.push dot we triple.2.2
        let r1 ← core.result.Result.map_err
          (verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError dummyUnitDigest) r ()
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | .Continue _ => ok (ControlFlow.cont (triple.2.1, triple.1, dot1))
        | .Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            aspis_core.field.wide_exact.WideExact (core.convert.FromSame verifier.Error) residual
          ok (ControlFlow.done r2)) = ok (ControlFlow.cont (it', v', dot')) := hstep
  generalize hbr :
    (if 0#usize ≤ point then
      if point ≤ 2#usize then do
        let a ← Array.index_usize v.claims point
        let scalar1 ← Array.index_usize a s
        ok (v, itNext, scalar1)
      else do
        let (v1, q) ← match point.val with
          | 3 => do let scalar1 ← Array.index_usize v.extra s; ok (v, scalar1)
          | 4 => do let scalar1 ← Array.index_usize v.before_z1 s; ok (v, scalar1)
          | _ => do let we ← weights.field y1 s; let scalar1 ← aspis_core.field.wide_exact.WideExact.impl.c0 we; ok (v, scalar1)
        ok (v1, itNext, q)
    else do
      let (v1, q) ← match point.val with
        | 3 => do let scalar1 ← Array.index_usize v.extra s; ok (v, scalar1)
        | 4 => do let scalar1 ← Array.index_usize v.before_z1 s; ok (v, scalar1)
        | _ => do let we ← weights.field y1 s; let scalar1 ← aspis_core.field.wide_exact.WideExact.impl.c0 we; ok (v, scalar1)
      ok (v1, itNext, q)) = br at hbr_def
  cases br with
  | vis i k => obtain ⟨e, he⟩ := result_vis_eq_fail i k; rw [he] at hbr_def; simp [bind_fail] at hbr_def
  | div => simp [bind_div] at hbr_def
  | ret triple =>
    rcases triple with ⟨v1, iter2, scalar⟩
    have hit2 : iter2 = itNext := by
      split_ifs at hbr
      · obtain ⟨a, _, h1⟩ := res_bind_eq_ok hbr
        obtain ⟨sc, _, h2⟩ := res_bind_eq_ok h1
        exact (Prod.mk.inj (Prod.mk.inj (res_ok_inj h2)).2).1.symm
      · obtain ⟨⟨v1', q⟩, _, hok⟩ := res_bind_eq_ok hbr
        exact (Prod.mk.inj (Prod.mk.inj (res_ok_inj hok)).2).1.symm
      · obtain ⟨⟨v1', q⟩, _, hok⟩ := res_bind_eq_ok hbr
        exact (Prod.mk.inj (Prod.mk.inj (res_ok_inj hok)).2).1.symm
    simp only [bind_tc_eq, bind_ok] at hbr_def
    cases hg : Array.index_usize g s with
    | vis i k => obtain ⟨e, he⟩ := result_vis_eq_fail i k; rw [hg, he] at hbr_def; simp [bind_fail] at hbr_def
    | div => rw [hg] at hbr_def; simp [bind_div] at hbr_def
    | ret we =>
      rw [hg, bind_ok] at hbr_def
      cases hp : fast_pairing.EbyKDot.push dot we scalar with
      | vis i k => obtain ⟨e, he⟩ := result_vis_eq_fail i k; rw [hp, he] at hbr_def; simp [bind_fail] at hbr_def
      | div => rw [hp] at hbr_def; simp [bind_div] at hbr_def
      | ret pr =>
        rcases pr with ⟨r, dot1⟩
        rw [hp, bind_ok] at hbr_def
        cases r with
        | Ok val =>
          have hok :
              (do
                let r1 ← core.result.Result.map_err
                  (verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError dummyUnitDigest) (core.result.Result.Ok val) ()
                let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf with
                | .Continue _ => ok (ControlFlow.cont (iter2, v1, dot1))
                | .Break residual =>
                  let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    aspis_core.field.wide_exact.WideExact (core.convert.FromSame verifier.Error) residual
                  ok (ControlFlow.done r2)) = ok (ControlFlow.cont (it', v', dot')) := hbr_def
          simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at hok
          have := ControlFlow.cont.inj (res_ok_inj hok)
          exact (Prod.mk.inj this).1.symm.trans hit2
        | Err e =>
          have herr :
              (do
                let r1 ← core.result.Result.map_err
                  (verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError dummyUnitDigest) (core.result.Result.Err e : core.result.Result Unit Unit) ()
                let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf with
                | core.ops.control_flow.ControlFlow.Continue _ => ok (ControlFlow.cont (iter2, v1, dot1))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    aspis_core.field.wide_exact.WideExact (core.convert.FromSame verifier.Error) residual
                  ok (ControlFlow.done r2)) = ok (ControlFlow.cont (it', v', dot')) := hbr_def
          simp only [core.result.Result.map_err,
            verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, bind_tc_eq, bind_ok] at herr
          cases res_ok_inj herr

theorem prepared_claim_dot_loop_indep (platform : I1.PlatformWord64)
    (y1 : Slice U8) (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (point : Usize) (H : Hash) :
    ∀ (rem : Nat) (s : Usize) (v : VerData) (dot : fast_pairing.EbyKDot),
      s.val + rem = 29 →
      verifier.prepared_claim_dot_loop Asm.oracleDigest { start := s, «end» := 29#usize }
        (liftVer v H) y1 g point dot =
      verifier.prepared_claim_dot_loop dummyUnitDigest { start := s, «end» := 29#usize }
        v y1 g point dot := by
  intro rem
  induction rem with
  | zero =>
    intro s v dot hs
    unfold verifier.prepared_claim_dot_loop
    rw [loop_step_3, loop_step_3]
    rw [prepared_claim_dot_body_indep, resMap_std_bind]
    rw [prepared_claim_dot_body_none_end y1 g point s (by omega) v dot]
    simp only [std_bind_assoc, bind_ok, mapDotCf]
  | succ m ih =>
    intro s v dot hs
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platform s 29#usize (by simp; omega) (by simp)
    unfold verifier.prepared_claim_dot_loop
    rw [loop_step_3, loop_step_3]
    rw [prepared_claim_dot_body_indep, resMap_std_bind]
    apply res_bind_congr_ok'; intro cf hcf
    cases cf with
    | done r => rfl
    | cont tup =>
      rcases tup with ⟨it', v', dot'⟩
      have hit' := prepared_claim_dot_body_some_next y1 g point s s' hnext v dot it' v' dot' hcf
      subst hit'
      dsimp only [mapDotCf]
      exact ih s' v' dot' (by omega)

theorem prepared_claim_dot_indep (platform : I1.PlatformWord64)
    (v : VerData) (y1 : Slice U8) (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (point : Usize) (H : Hash) :
    verifier.prepared_claim_dot Asm.oracleDigest (liftVer v H) y1 g point =
    verifier.prepared_claim_dot dummyUnitDigest v y1 g point := by
  unfold verifier.prepared_claim_dot
  apply res_bind_congr_ok; intro dot _
  exact prepared_claim_dot_loop_indep platform y1 g point H 29 0#usize v dot (by simp)

theorem prepared_claim_loop_body_none {H : Type _} (dg : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (y1 : Slice U8)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (k : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (s : Usize) (hs : 6 ≤ s.val)
    (parts : Array aspis_core.field.wide_exact.WideExact 7#usize) :
    verifier.prepared_claim_loop.body dg sem y1 g k { start := s, «end» := 6#usize } parts =
      (do let we ← verifier.prepared_claim_sum k parts; ok (ControlFlow.done (core.result.Result.Ok we))) := by
  unfold verifier.prepared_claim_loop.body
  rw [pv_range_next_ge s 6#usize (by simp; omega)]
  simp only [bind_tc_eq, bind_ok]; rfl

theorem prepared_claim_loop_body_some {H : Type _} (dg : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (y1 : Slice U8)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (k : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (s s' : Usize)
    (hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := 6#usize } =
      ok (some s, { start := s', «end» := 6#usize }))
    (parts : Array aspis_core.field.wide_exact.WideExact 7#usize) :
    verifier.prepared_claim_loop.body dg sem y1 g k { start := s, «end» := 6#usize } parts =
      (do
        let r ← verifier.prepared_claim_dot dg sem y1 g s
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
          let i ← lift (Std.Usize.wrapping_add s 1#usize)
          let a ← Array.update parts i val
          ok (ControlFlow.cont ({ start := s', «end» := 6#usize }, a))
        | .Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            aspis_core.field.wide_exact.WideExact (core.convert.FromSame verifier.Error) residual
          ok (ControlFlow.done r1)) := by
  unfold verifier.prepared_claim_loop.body
  rw [hnext]
  simp only [bind_tc_eq, bind_ok]; rfl

theorem prepared_claim_loop_indep (platform : I1.PlatformWord64)
    (v : VerData) (y1 : Slice U8)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (k : Array aspis_core.field.wide_exact.WideExact 7#usize) (H : Hash) :
    ∀ (rem : Nat) (s : Usize) (parts : Array aspis_core.field.wide_exact.WideExact 7#usize),
      s.val + rem = 6 →
      verifier.prepared_claim_loop Asm.oracleDigest { start := s, «end» := 6#usize }
        (liftVer v H) y1 g k parts =
      verifier.prepared_claim_loop dummyUnitDigest { start := s, «end» := 6#usize }
        v y1 g k parts := by
  intro rem
  induction rem with
  | zero =>
    intro s parts hs
    unfold verifier.prepared_claim_loop
    rw [loop_step_2, loop_step_2]
    rw [prepared_claim_loop_body_none Asm.oracleDigest _ y1 g k s (by omega),
        prepared_claim_loop_body_none dummyUnitDigest _ y1 g k s (by omega)]
    simp only [std_bind_assoc, bind_ok]
  | succ m ih =>
    intro s parts hs
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platform s 6#usize (by simp; omega) (by simp)
    unfold verifier.prepared_claim_loop
    rw [loop_step_2, loop_step_2]
    rw [prepared_claim_loop_body_some Asm.oracleDigest _ y1 g k s s' hnext,
        prepared_claim_loop_body_some dummyUnitDigest _ y1 g k s s' hnext]
    rw [prepared_claim_dot_indep platform v y1 g s H]
    simp only [std_bind_assoc]
    apply res_bind_congr_ok'; intro r _
    cases r with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, std_bind_assoc]
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.lift, bind_ok, std_bind_assoc]
      apply res_bind_congr_ok'; intro a _
      exact ih s' a (by omega)

theorem prepared_claim_indep (platform : I1.PlatformWord64)
    (v : VerData) (y1 : Slice U8)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (kappa : aspis_core.field.wide_exact.WideExact) (H : Hash) :
    verifier.prepared_claim Asm.oracleDigest (liftVer v H) y1 inactive g kappa =
    verifier.prepared_claim dummyUnitDigest v y1 inactive g kappa := by
  unfold verifier.prepared_claim
  apply res_bind_congr_ok; intro k _
  apply res_bind_congr_ok; intro a _
  exact prepared_claim_loop_indep platform v y1 g k H 6 0#usize a (by simp)

theorem second_alpha_ob (st : TrData) (v : verifier.View) :
    OracleBoundedRes (liftTrPair aspis_core.field.wide_exact.WideExact)
      (fun H => verifier.second_alpha Asm.oracleDigest (liftTr st H) v) 3 := by
  unfold verifier.second_alpha
  apply obRes_bind_const; intro i
  apply obRes_ite
  · intro _
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro _
    apply obRes_bind_const; intro _
    exact transcript_scalar_ob st 30#u8 _ false
  · intro _
    exact obRes_mono (obRes_ok_lift (liftTrPair _) (aspis_core.field.wide_exact.WideExact.ZERO, st)) (by omega)

theorem sem_state_liftVer (v : VerData) (H : Hash) :
    r1_wire.SemanticTranscript.impl.state Asm.oracleDigest (liftVer v H).transcript = ok v.transcript.state := rfl

theorem prepared_new_ob (platform : I1.PlatformWord64)
    (v : VerData) (vw : verifier.View)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    OracleBoundedRes (idLift ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize))
      (fun H => verifier.Prepared.new Asm.oracleDigest (liftVer v H) vw H g) 33 := by
  unfold verifier.Prepared.new
  simp only [sem_state_liftVer, bind_ok]
  refine obRes_bind_sub (transcript_new_ob v.transcript.state vw.variant) (by decide) fun t => ?_
  refine obRes_bind_sub (transcript_scalar_ob t 27#u8 vw.y1 true) (by decide) fun p1 => ?_
  rcases p1 with ⟨gamma, t1⟩; dsimp only [liftTrPair]
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro s
  refine obRes_bind_sub (transcript_scalar_ob t1 28#u8 s false) (by decide) fun p2 => ?_
  rcases p2 with ⟨kappa, t2⟩; dsimp only [liftTrPair]
  refine obRes_bind_sub (transcript_scalar_ob t2 29#u8 vw.round0 false) (by decide) fun p3 => ?_
  rcases p3 with ⟨alpha0, t3⟩; dsimp only [liftTrPair]
  refine obRes_bind_sub (second_alpha_ob t3 vw) (by decide) fun p4 => ?_
  rcases p4 with ⟨we, t4⟩; dsimp only [liftTrPair]
  apply obRes_bind_const; intro i
  apply obRes_ite <;> intro _
  · refine obRes_bind_sub (transcript_queries_ob t4 31#u8 vw.final_message) (by decide) fun p5 => ?_
    rcases p5 with ⟨r, t5⟩; dsimp only [liftTrPair]
    apply obRes_bind_const; intro cf
    cases cf with
    | Break residual => exact obRes_mono (obRes_const _) (Nat.zero_le _)
    | Continue val =>
      apply obRes_bind_const; intro i1
      apply obRes_bind_const; intro s1
      refine obRes_bind_sub (transcript_scalar_k_ob t5 i1 s1) (by decide) fun p6 => ?_
      rcases p6 with ⟨rho, t6⟩; dsimp only [liftTrPair]
      apply obRes_bind_const; intro g1
      have hr : ∀ H, (liftVer v H).roots = v.roots := fun _ => rfl
      have ha : ∀ H, (liftVer v H).alpha = v.alpha := fun _ => rfl
      have hz : ∀ H, (liftVer v H).z = v.z := fun _ => rfl
      have hs6 : ∀ H, (liftTr t6 H).state = t6 := fun _ => rfl
      refine obRes_congr (fun H => by
        rw [prepared_claim_indep platform v vw.y1 vw.inactive g1 kappa H, hr H, ha H, hz H, hs6 H]) ?_
      exact obRes_const _
  · refine obRes_bind_sub (transcript_queries_ob t4 30#u8 vw.final_message) (by decide) fun p5 => ?_
    rcases p5 with ⟨r, t5⟩; dsimp only [liftTrPair]
    apply obRes_bind_const; intro cf
    cases cf with
    | Break residual => exact obRes_mono (obRes_const _) (Nat.zero_le _)
    | Continue val =>
      apply obRes_bind_const; intro i1
      apply obRes_bind_const; intro s1
      refine obRes_bind_sub (transcript_scalar_k_ob t5 i1 s1) (by decide) fun p6 => ?_
      rcases p6 with ⟨rho, t6⟩; dsimp only [liftTrPair]
      apply obRes_bind_const; intro g1
      have hr : ∀ H, (liftVer v H).roots = v.roots := fun _ => rfl
      have ha : ∀ H, (liftVer v H).alpha = v.alpha := fun _ => rfl
      have hz : ∀ H, (liftVer v H).z = v.z := fun _ => rfl
      have hs6 : ∀ H, (liftTr t6 H).state = t6 := fun _ => rfl
      refine obRes_congr (fun H => by
        rw [prepared_claim_indep platform v vw.y1 vw.inactive g1 kappa H, hr H, ha H, hz H, hs6 H]) ?_
      exact obRes_const _

/-! ## 7. `prepare_packed` (`≤ 115`), `final_sumcheck_vectors` (`≤ 115`), `final_sumcheck_rounds` (`≤ 21`), `one_tx.pack` (`≤ 136`) -/

theorem prepare_packed_ob (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    OracleBoundedRes (idLift ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize))
      (fun H => verifier.candidate.one_tx.prepare_packed Asm.oracleDigest pub proof H hook g) 115 := by
  unfold verifier.candidate.one_tx.prepare_packed
  repeat (
    first
    | (apply obRes_bind_const; intro _)
    | (split)
    | (exact obRes_mono (obRes_const _) (Nat.zero_le _))
    | (refine obRes_bind_sub (r1_semantic_verify_unobserved_ob pub _) (by decide) fun r5 => ?_;
       cases r5 with
       | Err e =>
         simp only [liftVerRes, core.result.Result.map_err,
           verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError,
           verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
           core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
           core.convert.FromSame, bind_tc_eq, bind_ok]
         exact obRes_mono (obRes_const _) (Nat.zero_le _)
       | Ok val2 =>
         simp only [liftVerRes, core.result.Result.map_err,
           core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
         simp only [← bind_tc_eq]
         apply obRes_bind_const; intro _
         exact prepared_new_ob platform val2 _ g)
  )

theorem final_sumcheck_vectors_ob (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBoundedRes (idLift (core.result.Result
        (verifier.Prepared × aspis_core.field.wide_exact.WideExact ×
          aspis_core.field.wide_exact.WideExact ×
          alloc.vec.Vec aspis_core.field.wide_exact.WideExact ×
          alloc.vec.Vec aspis_core.field.wide_exact.WideExact ×
          alloc.vec.Vec aspis_core.field.QM31) verifier.Error))
      (fun H => verifier.candidate.one_tx.final_sumcheck_vectors Asm.oracleDigest pub proof H) 115 := by
  unfold verifier.candidate.one_tx.final_sumcheck_vectors
  apply obRes_bind_const; intro r
  apply obRes_bind_const; intro cf
  cases cf with
  | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
  | Continue _ =>
    apply obRes_bind_const; intro r1
    apply obRes_bind_const; intro cf1
    cases cf1 with
    | Break _ => exact obRes_mono (obRes_const _) (Nat.zero_le _)
    | Continue _ =>
      dsimp +zeta +zetaHave only
      refine obRes_bind_id_sub (prepare_packed_ob platform pub proof _ _) (by decide) fun pr => ?_
      exact obRes_const _

theorem final_sumcheck_rounds_loop1_body_none {H : Type _} (dg : aspis_core.digest.Digest32 H)
    (i : U32) (s : Usize) (hs : 6 ≤ s.val)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (t : transcript.Transcript H)
    (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (out : alloc.vec.Vec U8) :
    verifier.candidate.one_tx.final_sumcheck_rounds_loop1.body dg i { start := s, «end» := 6#usize } f t u out =
      ok (ControlFlow.done out) := by
  unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1.body
  rw [pv_range_next_ge s 6#usize (by simp; omega)]
  simp only [bind_tc_eq, bind_ok]; rfl

theorem final_sumcheck_rounds_loop1_body_some {H : Type} (dg : aspis_core.digest.Digest32 H)
    (i : U32) (s s' : Usize)
    (hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := 6#usize } =
      ok (some s, { start := s', «end» := 6#usize }))
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (t : transcript.Transcript H)
    (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (out : alloc.vec.Vec U8) :
    verifier.candidate.one_tx.final_sumcheck_rounds_loop1.body dg i { start := s, «end» := 6#usize } f t u out =
      (do
        let n ← alloc.vec.Vec.len f / 2#usize
        let st ←
          verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0
            { start := 0#usize, «end» := n } f u
            aspis_core.field.wide_exact.WideExact.ZERO
            aspis_core.field.wide_exact.WideExact.ZERO
            aspis_core.field.wide_exact.WideExact.ZERO
        let we ← aspis_core.field.wide_exact.WideExact.sub st.2.2 st.2.1
        let we1 ← aspis_core.field.wide_exact.WideExact.sub we st.2.1
        let we2 ← aspis_core.field.wide_exact.WideExact.add we1 st.1
        let c2 ← aspis_core.field.wide_exact.WideExact.mul_m31 we2 i
        let a ← aspis_core.field.wide_exact.WideExact.to_le_bytes st.1
        let s3 ← Aeneas.Std.lift (Array.to_slice a)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
        let a1 ← aspis_core.field.wide_exact.WideExact.to_le_bytes c2
        let s4 ← Aeneas.Std.lift (Array.to_slice a1)
        let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s4
        let i2 ← Aeneas.Std.lift (UScalar.cast .U8 s)
        let i3 ← Aeneas.Std.lift (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND i2)
        let i4 ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i5 ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i6 ← Aeneas.Std.lift (Std.Usize.wrapping_add i5 64#usize)
        let s5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) out2
          { start := i4, «end» := i6 }
        let rt ← transcript.Transcript.scalar_k dg t i3 s5
        let next_f1 ← verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 f n rt.1
          (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n) 0#usize
        let next_u1 ← verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop2 u n rt.1
          (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n) 0#usize
        ok (ControlFlow.cont ({ start := s', «end» := 6#usize }, next_f1, rt.2, next_u1, out2))) := by
  unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1.body
  rw [hnext, bind_ok]
  refine res_bind_congr_ok' (alloc.vec.Vec.len f / 2#usize) fun n _ => ?_
  refine res_bind_congr_ok' _ fun tup _ => ?_
  rcases tup with ⟨s0, s1, s2⟩
  refine res_bind_congr_ok' _ fun we _ => ?_
  refine res_bind_congr_ok' _ fun we1 _ => ?_
  refine res_bind_congr_ok' _ fun we2 _ => ?_
  refine res_bind_congr_ok' _ fun c2 _ => ?_
  refine res_bind_congr_ok' _ fun a _ => ?_
  refine res_bind_congr_ok' _ fun s3 _ => ?_
  refine res_bind_congr_ok' _ fun out1 _ => ?_
  refine res_bind_congr_ok' _ fun a1 _ => ?_
  refine res_bind_congr_ok' _ fun s4 _ => ?_
  refine res_bind_congr_ok' _ fun out2 _ => ?_
  refine res_bind_congr_ok' _ fun i2 _ => ?_
  refine res_bind_congr_ok' _ fun i3 _ => ?_
  refine res_bind_congr_ok' _ fun i4 _ => ?_
  refine res_bind_congr_ok' _ fun i5 _ => ?_
  refine res_bind_congr_ok' _ fun i6 _ => ?_
  refine res_bind_congr_ok' _ fun s5 _ => ?_
  refine res_bind_congr_ok' _ fun rt _ => ?_
  rcases rt with ⟨r_chal, t1⟩
  rfl

theorem final_sumcheck_rounds_loop1_ob (platform : I1.PlatformWord64)
    (i : U32) :
    ∀ (rem : Nat) (s : Usize)
      (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
      (t : TrData)
      (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
      (out : alloc.vec.Vec U8),
      s.val + rem = 6 →
      OracleBoundedRes (idLift (alloc.vec.Vec U8))
        (fun H => verifier.candidate.one_tx.final_sumcheck_rounds_loop1 Asm.oracleDigest
          { start := s, «end» := 6#usize } f (liftTr t H) u i out) (3 * rem) := by
  intro rem
  induction rem with
  | zero =>
    intro s f t u out hs
    refine obRes_congr (fun H => ?_) (obRes_mono (obRes_const (ok out)) (Nat.zero_le _))
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1
    rw [loop_step_5, final_sumcheck_rounds_loop1_body_none Asm.oracleDigest i s (by omega), bind_ok]
  | succ m ih =>
    intro s f t u out hs
    obtain ⟨s', hs'v, hnext⟩ := pv_range_next_lt platform s 6#usize (by simp; omega) (by simp)
    refine obRes_congr (fun H => ?_) (?_ : OracleBoundedRes (idLift (alloc.vec.Vec U8))
      (fun H => do
        let n ← alloc.vec.Vec.len f / 2#usize
        let st ←
          verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0
            { start := 0#usize, «end» := n } f u
            aspis_core.field.wide_exact.WideExact.ZERO
            aspis_core.field.wide_exact.WideExact.ZERO
            aspis_core.field.wide_exact.WideExact.ZERO
        let we ← aspis_core.field.wide_exact.WideExact.sub st.2.2 st.2.1
        let we1 ← aspis_core.field.wide_exact.WideExact.sub we st.2.1
        let we2 ← aspis_core.field.wide_exact.WideExact.add we1 st.1
        let c2 ← aspis_core.field.wide_exact.WideExact.mul_m31 we2 i
        let a ← aspis_core.field.wide_exact.WideExact.to_le_bytes st.1
        let s3 ← Aeneas.Std.lift (Array.to_slice a)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
        let a1 ← aspis_core.field.wide_exact.WideExact.to_le_bytes c2
        let s4 ← Aeneas.Std.lift (Array.to_slice a1)
        let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s4
        let i2 ← Aeneas.Std.lift (UScalar.cast .U8 s)
        let i3 ← Aeneas.Std.lift (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND i2)
        let i4 ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i5 ← Aeneas.Std.lift (Std.Usize.wrapping_mul 64#usize s)
        let i6 ← Aeneas.Std.lift (Std.Usize.wrapping_add i5 64#usize)
        let s5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) out2
          { start := i4, «end» := i6 }
        let rt ← transcript.Transcript.scalar_k Asm.oracleDigest (liftTr t H) i3 s5
        let next_f1 ← verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 f n rt.1
          (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n) 0#usize
        let next_u1 ← verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop2 u n rt.1
          (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n) 0#usize
        verifier.candidate.one_tx.final_sumcheck_rounds_loop1 Asm.oracleDigest
          { start := s', «end» := 6#usize } next_f1 rt.2 next_u1 i out2) (3 * (m + 1)))
    · unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1
      rw [loop_step_5, final_sumcheck_rounds_loop1_body_some Asm.oracleDigest i s s' hnext]
      simp only [bind_tc_eq, std_bind_assoc, bind_ok]
    · repeat (apply obRes_bind_const; intro _)
      refine obRes_bind_sub (transcript_scalar_k_ob t _ _) (by omega) fun p => ?_
      rcases p with ⟨r_chal, t1⟩; dsimp only [liftTrPair]
      apply obRes_bind_const; intro f1
      apply obRes_bind_const; intro u1
      exact obRes_mono (ih s' f1 t1 u1 _ (by omega)) (by omega)

theorem final_sumcheck_rounds_ob (platform : I1.PlatformWord64)
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31) :
    OracleBoundedRes (idLift (alloc.vec.Vec U8))
      (fun H => verifier.candidate.one_tx.final_sumcheck_rounds Asm.oracleDigest
        p claim rhs2 f relation query H) 21 := by
  unfold verifier.candidate.one_tx.final_sumcheck_rounds
  refine obRes_bind_sub (transcript_resume_ob p.state) (by decide) fun t => ?_
  apply obRes_bind_const; intro _
  apply obRes_bind_const; intro s
  refine obRes_bind_sub (transcript_scalar_k_ob t verifier.candidate.one_tx.ROW_CLAIMS s) (by decide) fun pr => ?_
  rcases pr with ⟨lambda, t1⟩; dsimp only [liftTrPair]
  try dsimp +zeta +zetaHave only
  apply obRes_bind_const; intro u1
  apply obRes_bind_const; intro i
  exact obRes_mono (final_sumcheck_rounds_loop1_ob platform i 6 0#usize f t1 u1 (alloc.vec.Vec.new U8) (by simp)) (by decide)

theorem one_tx_pack_oracleBounded (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBounded (fun H => verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H) 136 := by
  rw [← obRes_iff_ob]
  unfold verifier.candidate.one_tx.pack
  refine obRes_bind_id_sub (final_sumcheck_vectors_ob platform pub proof) (by decide) fun r => ?_
  apply obRes_bind_const; intro cf
  cases cf with
  | Break residual => exact obRes_mono (obRes_const _) (Nat.zero_le _)
  | Continue val =>
    rcases val with ⟨p, claim, rhs2, f, relation, query⟩
    refine obRes_bind_id_sub (final_sumcheck_rounds_ob platform p claim rhs2 f
      (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query)) (by decide) fun cert => ?_
    exact obRes_const _


/-! ## Exact Chronological Read List & Memoized-Program Adapter -/

/-- Exact chronological `(query, answer)` read list of an `HonestCall.Program` on oracle `H`. -/
def progReadPairs {Q A α : Type} (H : Q → A) : HonestCall.Program Q A α → List (Q × A)
  | .done _ => []
  | .ask q next => (q, H q) :: progReadPairs H (next (H q))

theorem progReadPairs_length_eq_queries {Q A α : Type} [DecidableEq Q] (H : Q → A)
    (p : HonestCall.Program Q A α) :
    (progReadPairs H p).length = queries H p := by
  induction p with
  | done _ => rfl
  | ask q next ih =>
    simp only [progReadPairs, queries, List.length_cons, ih (H q)]
    omega

theorem progReadPairs_progBind {Q A α β : Type} (H : Q → A)
    (p : HonestCall.Program Q A α) (k : α → HonestCall.Program Q A β) :
    progReadPairs H (progBind p k) =
      progReadPairs H p ++ progReadPairs H (k (evalProgram H p)) := by
  induction p with
  | done a => rfl
  | ask q next ih =>
    simp only [progBind, progReadPairs, evalProgram, List.cons_append, ih (H q)]

theorem evalProgram_congr_reads {Q A α : Type} (H₁ H₂ : Q → A)
    (p : HonestCall.Program Q A α)
    (hagree : ∀ q ∈ (progReadPairs H₁ p).map Prod.fst, H₁ q = H₂ q) :
    evalProgram H₁ p = evalProgram H₂ p ∧ progReadPairs H₁ p = progReadPairs H₂ p := by
  induction p with
  | done _ => exact ⟨rfl, rfl⟩
  | ask q next ih =>
    have hq : H₁ q = H₂ q := hagree q (by simp [progReadPairs])
    have htail : ∀ q' ∈ (progReadPairs H₁ (next (H₁ q))).map Prod.fst, H₁ q' = H₂ q' :=
      fun q' hmem => hagree q' (by simp [progReadPairs, hmem])
    rcases ih (H₁ q) htail with ⟨heval, hreads⟩
    refine ⟨?_, ?_⟩
    · simp only [evalProgram, ← hq]; exact heval
    · simp only [progReadPairs, ← hq, hreads]

/-- Convert an `AspisV8R19.MemoizedProgramLaw.Program` into an `HonestCall.Program` with
identical output and identical chronological read list. -/
def memoProgToHCProg {Q A α : Type} :
    AspisV8R19.MemoizedProgramLaw.Program Q A α → HonestCall.Program Q A α
  | .done a => .done a
  | .ask q next => .ask q (fun a => memoProgToHCProg (next a))

theorem evalProgram_memoProgToHCProg {Q A α : Type} (H : Q → A)
    (p : AspisV8R19.MemoizedProgramLaw.Program Q A α) :
    evalProgram H (memoProgToHCProg p) = (AspisV8R19.MemoizedProgramLaw.eval H p).2 := by
  induction p with
  | done _ => rfl
  | ask q next ih => exact ih (H q)

theorem progReadPairs_memoProgToHCProg {Q A α : Type} (H : Q → A)
    (p : AspisV8R19.MemoizedProgramLaw.Program Q A α) :
    progReadPairs H (memoProgToHCProg p) = (AspisV8R19.MemoizedProgramLaw.eval H p).1 := by
  induction p with
  | done _ => rfl
  | ask q next ih =>
    simp only [memoProgToHCProg, progReadPairs, AspisV8R19.MemoizedProgramLaw.eval, ih (H q)]

theorem queries_memoProgToHCProg {Q A α : Type} [DecidableEq Q] (H : Q → A)
    (p : AspisV8R19.MemoizedProgramLaw.Program Q A α) :
    queries H (memoProgToHCProg p) = (AspisV8R19.MemoizedProgramLaw.eval H p).1.length := by
  rw [← progReadPairs_length_eq_queries, progReadPairs_memoProgToHCProg]

theorem one_tx_pack_oracleBounded_uncond
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBounded (fun H => verifier.candidate.one_tx.pack Asm.oracleDigest pub proof H) 136 :=
  one_tx_pack_oracleBounded platformWord_holds pub proof

end PTOP.R2L.Fix32Core
end
