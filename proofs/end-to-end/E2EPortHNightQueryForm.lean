import AspisDigBridge
import HonestCallInterface

/-!
# E2EPortHNightQueryForm — query-program form of oracle-parametric emitted code (M-F3-1, second pass)

The emitted verifier `AspisX1` is parametric in its digest instance.  With the oracle
interpretation `dig O` (`AspisDig.lean`), a source function becomes a function
`F : Oracle → Result α`.  This module defines

* `cnt O p` — the number of oracle calls the finite digest program `p : DigCode α` makes when run
  against `O` (exactly the number of `.ask` nodes it visits, see `cnt_program`);
* `QF B F` — **`F` has a query-program form with at most `B` oracle calls**: there is ONE finite
  program `p : DigCode α` such that, for EVERY oracle `O`, running `p` against `O` returns exactly
  `F O` (all failures and divergence included) and makes at most `B` calls.

`QF` is a statement about the function on all oracles, not about one run.  The program is a
mathematical object (it may be chosen classically); its existence is what lets an adversary with
oracle access compute `F O` itself, with at most `B` queries.

Compositional rules proved here: constants (`qf_pure`, `qf_of_const`), one digest call
(`qf_digest`, `qf_digest_into`), sequential composition (`qf_bind`, restricted to reachable
intermediate values; `qf_bind_sub`, budget form), branching on oracle-free conditions (`qf_ite`,
`qf_dite`), and loops with a measure that strictly decreases on every `cont` step reachable under
some oracle (`qf_loop`).

No `sorry`, no `native_decide`, no new axioms.
-/

set_option autoImplicit false

noncomputable section
namespace AspisE2E.PortH.Night.QueryForm

open Aeneas Aeneas.Std
open AspisRefine AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-! ## Results: case split and bind congruence -/

theorem vis_fail_eq {α : Type} (e : Error) (k : RustEffect.Output (.fail e) → Result α) :
    Result.vis (.fail e) k = Result.fail e := by
  rw [Result.fail_eq_vis]
  congr 1
  funext x
  exact x.elim

theorem bind_congr_ok {α β : Type} (x : Result α) (f g : α → Result β)
    (h : ∀ a, x = .ok a → f a = g a) : (x >>= f) = (x >>= g) := by
  cases x with
  | ret r => simp only [bind_tc_ok]; exact h r rfl
  | vis i k =>
    cases i with
    | fail e => rw [vis_fail_eq]; simp only [bind_tc_fail]
  | div => simp only [bind_tc_div]

/-- A total finite program returning a fixed `Result` (oracle-free). -/
def ofResult {α : Type} (v : Result α) : DigCode α :=
  match v.match with
  | .ok a => .done a
  | .div => .div
  | .vis (.fail e) _ => .fail e

theorem run_ofResult {α : Type} (D : aspis_core.digest.Digest32 Unit) (v : Result α) :
    DigCode.run D (ofResult v) = v := by
  cases v with
  | ret r => simp [ofResult, DigCode.run]
  | vis i k =>
    cases i with
    | fail e =>
      rw [vis_fail_eq]
      simp [ofResult, DigCode.run]
  | div => simp [ofResult, DigCode.run]

/-! ## Oracle-call count -/

/-- Number of oracle calls of `p` when run against `O`. -/
def cnt {α : Type} (O : Oracle) : DigCode α → Nat
  | .done _ => 0
  | .fail _ => 0
  | .div => 0
  | .call ps next => 1 + cnt O (next (bytesOf (O (flatten ps))))

theorem run_call {α : Type} (O : Oracle) (ps : Parts) (next : DigestBytes → DigCode α) :
    DigCode.run (dig O) (.call ps next) = DigCode.run (dig O) (next (bytesOf (O (flatten ps)))) := by
  simp only [DigCode.run, dig_total]
  exact Aeneas.Std.bind_ok _ _

theorem cnt_ofResult {α : Type} (O : Oracle) (v : Result α) : cnt O (ofResult v) = 0 := by
  cases v with
  | ret r => simp [ofResult, cnt]
  | vis i k => cases i with
    | fail e => rw [vis_fail_eq]; simp [ofResult, cnt]
  | div => simp [ofResult, cnt]

theorem cnt_bind_le {α β : Type} (O : Oracle) (p : DigCode α) (K : α → DigCode β) (B2 : Nat)
    (hK : ∀ a, DigCode.run (dig O) p = .ok a → cnt O (K a) ≤ B2) :
    cnt O (DigCode.bind p K) ≤ cnt O p + B2 := by
  induction p with
  | done a =>
    simp only [DigCode.bind, cnt, Nat.zero_add]
    exact hK a (by simp [DigCode.run])
  | fail e => simp [DigCode.bind, cnt]
  | div => simp [DigCode.bind, cnt]
  | call ps next ih =>
    simp only [DigCode.bind, cnt]
    have := ih (bytesOf (O (flatten ps))) (fun a ha => hK a (by rw [run_call]; exact ha))
    omega

/-! ## Query-program form -/

/-- `F` is computed, on EVERY oracle, by one finite digest program making at most `B` calls. -/
def QF {α : Type} (B : Nat) (F : Oracle → Result α) : Prop :=
  ∃ p : DigCode α, (∀ O, DigCode.run (dig O) p = F O) ∧ ∀ O, cnt O p ≤ B

theorem qf_mono {α : Type} {B B' : Nat} {F : Oracle → Result α} (h : QF B F) (hB : B ≤ B') :
    QF B' F := by
  obtain ⟨p, hp, hc⟩ := h
  exact ⟨p, hp, fun O => le_trans (hc O) hB⟩

theorem qf_congr {α : Type} {B : Nat} {F G : Oracle → Result α} (h : QF B F)
    (e : ∀ O, F O = G O) : QF B G := by
  obtain ⟨p, hp, hc⟩ := h
  exact ⟨p, fun O => (hp O).trans (e O), hc⟩

theorem qf_pure {α : Type} (B : Nat) (v : Result α) : QF B (fun _ => v) :=
  ⟨ofResult v, fun _ => run_ofResult _ v, fun O => by rw [cnt_ofResult]; exact Nat.zero_le _⟩

/-- A function of the oracle that is in fact constant needs no call. -/
theorem qf_of_const {α : Type} (B : Nat) (F : Oracle → Result α) (v : Result α)
    (h : ∀ O, F O = v) : QF B F :=
  qf_congr (qf_pure B v) (fun O => (h O).symm)

/-- A function of the oracle whose value does not depend on the oracle needs no call.  The
hypothesis is discharged by `rfl` for emitted functions that only thread the digest instance
through (closure instances, `map_err` callbacks) without calling it. -/
theorem qf_of_indep {α : Type} (B : Nat) (F : Oracle → Result α)
    (h : ∀ O O', F O = F O') : QF B F := by
  classical
  by_cases hn : Nonempty Oracle
  · obtain ⟨O0⟩ := hn
    exact qf_of_const B F (F O0) (fun O => h O O0)
  · exact ⟨.div, fun O => (hn ⟨O⟩).elim, fun O => (hn ⟨O⟩).elim⟩

theorem qf_digest (B : Nat) (hB : 1 ≤ B) (u : Unit) (parts : Parts) :
    QF B (fun O => (dig O).digest u parts) := by
  refine ⟨.call parts .done, fun O => ?_, fun O => ?_⟩
  · rw [run_call]; rfl
  · simp only [cnt]; omega

theorem qf_digest_into (B : Nat) (hB : 1 ≤ B) (u : Unit) (parts : Parts) (old : DigestBytes) :
    QF B (fun O => (dig O).digest_into u parts old) := by
  refine ⟨.call parts .done, fun O => ?_, fun O => ?_⟩
  · rw [run_call]; rfl
  · simp only [cnt]; omega

/-- Sequential composition. The continuation is needed only at values the first computation
actually returns under some oracle. -/
theorem qf_bind {α β : Type} {B1 B2 : Nat} {m : Oracle → Result α} {k : Oracle → α → Result β}
    (hm : QF B1 m) (hk : ∀ a, (∃ O, m O = .ok a) → QF B2 (fun O => k O a)) :
    QF (B1 + B2) (fun O => m O >>= k O) := by
  classical
  obtain ⟨p, hp, hc⟩ := hm
  let K : α → DigCode β := fun a =>
    if h : ∃ O, m O = .ok a then Classical.choose (hk a h) else .div
  refine ⟨DigCode.bind p K, fun O => ?_, fun O => ?_⟩
  · rw [DigCode.run_bind, hp O]
    apply bind_congr_ok
    intro a ha
    have h : ∃ O, m O = .ok a := ⟨O, ha⟩
    simp only [K, dif_pos h]
    exact (Classical.choose_spec (hk a h)).1 O
  · have := cnt_bind_le O p K B2 (fun a ha => by
      have h : ∃ O, m O = .ok a := ⟨O, (hp O).symm.trans ha⟩
      simp only [K, dif_pos h]
      exact (Classical.choose_spec (hk a h)).2 O)
    have := hc O
    omega

/-- Budget form used by the generated walks: the first computation's cost `B1` is fixed by the
lemma that proves it, and the continuation runs on the remaining budget. -/
theorem qf_bind_sub {α β : Type} {B B1 : Nat} {m : Oracle → Result α} {k : Oracle → α → Result β}
    (hm : QF B1 m) (hle : B1 ≤ B) (hk : ∀ a, QF (B - B1) (fun O => k O a)) :
    QF B (fun O => m O >>= k O) :=
  qf_mono (qf_bind hm (fun a _ => hk a)) (by omega)

/-- An oracle-free first computation costs nothing. -/
theorem qf_bind_free {α β : Type} {B : Nat} (m : Result α) {k : Oracle → α → Result β}
    (hk : ∀ a, QF B (fun O => k O a)) : QF B (fun O => m >>= k O) :=
  qf_mono (qf_bind (qf_pure 0 m) (fun a _ => hk a)) (by omega)

theorem qf_ite {α : Type} {B : Nat} (c : Prop) [Decidable c] {F1 F2 : Oracle → Result α}
    (h1 : QF B F1) (h2 : QF B F2) : QF B (fun O => if c then F1 O else F2 O) := by
  by_cases hc : c
  · exact qf_congr h1 (fun O => by simp only [hc, if_true])
  · exact qf_congr h2 (fun O => by simp only [hc, if_false])

theorem qf_dite {α : Type} {B : Nat} (c : Prop) [Decidable c] {F1 : c → Oracle → Result α}
    {F2 : ¬ c → Oracle → Result α}
    (h1 : ∀ h, QF B (F1 h)) (h2 : ∀ h, QF B (F2 h)) :
    QF B (fun O => if h : c then F1 h O else F2 h O) := by
  by_cases hc : c
  · exact qf_congr (h1 hc) (fun O => by simp only [hc, dif_pos])
  · exact qf_congr (h2 hc) (fun O => by simp only [hc, dif_neg, not_false_eq_true])

/-! ## Loops -/

theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (body x >>= fun r => match r with
      | ControlFlow.cont x' => loop body x'
      | ControlFlow.done y => Result.ok y) := by
  rw [loop]; rfl

/-- A loop whose `cont` steps strictly decrease a measure `μ` (on every step reachable under some
oracle), with at most `c` calls per iteration, makes at most `(μ x + 1) * c` calls. -/
theorem qf_loop {α β : Type} (body : Oracle → α → Result (ControlFlow α β)) (μ : α → Nat) (c : Nat)
    (hb : ∀ a, QF c (fun O => body O a))
    (hprog : ∀ O a a', body O a = .ok (.cont a') → μ a' < μ a) :
    ∀ x, QF ((μ x + 1) * c) (fun O => loop (body O) x) := by
  intro x
  induction hx : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hx
    refine qf_congr (G := fun O => loop (body O) x) ?_ (fun O => (loop_unfold (body O) x).symm)
    have hcost : (μ x + 1) * c = c + μ x * c := by ring
    rw [hcost]
    refine qf_bind (hb x) (fun r hr => ?_)
    obtain ⟨O0, hO0⟩ := hr
    cases r with
    | cont x' =>
      have hlt := hprog O0 x x' hO0
      exact qf_mono (ih (μ x') hlt x' rfl) (by
        have : μ x' + 1 ≤ μ x := hlt
        exact Nat.mul_le_mul_right c this)
    | done y => exact qf_pure _ _

/-! ## From `DigCode` to the campaign's `HonestCall.Program` -/

/-- The digest program as a campaign program over `Bytes → State` (same calls, same order). -/
def toHC {α : Type} : DigCode α → HonestCall.Program Bytes State (Result α)
  | .done a => .done (.ok a)
  | .fail e => .done (.fail e)
  | .div => .done .div
  | .call ps next => .ask (flatten ps) (fun s => toHC (next (bytesOf s)))

/-- Value of a campaign program on an oracle (no fuel; `Program` is finite). -/
def hcEval {Q A R : Type} (H : Q → A) : HonestCall.Program Q A R → R
  | .done r => r
  | .ask q next => hcEval H (next (H q))

/-- Number of queries of a campaign program on an oracle. -/
def hcQueries {Q A R : Type} (H : Q → A) : HonestCall.Program Q A R → Nat
  | .done _ => 0
  | .ask q next => 1 + hcQueries H (next (H q))

theorem hcEval_toHC {α : Type} (O : Oracle) (p : DigCode α) :
    hcEval O (toHC p) = DigCode.run (dig O) p := by
  induction p with
  | done a => simp [toHC, hcEval, DigCode.run]
  | fail e => simp [toHC, hcEval, DigCode.run]
  | div => simp [toHC, hcEval, DigCode.run]
  | call ps next ih => simp only [toHC, hcEval, ih, run_call]

theorem hcQueries_toHC {α : Type} (O : Oracle) (p : DigCode α) :
    hcQueries O (toHC p) = cnt O p := by
  induction p with
  | done a => simp [toHC, hcQueries, cnt]
  | fail e => simp [toHC, hcQueries, cnt]
  | div => simp [toHC, hcQueries, cnt]
  | call ps next ih => simp only [toHC, hcQueries, cnt, ih]

/-- Map the result of a campaign program. -/
def hcMap {Q A R S : Type} (f : R → S) : HonestCall.Program Q A R → HonestCall.Program Q A S
  | .done r => .done (f r)
  | .ask q next => .ask q (fun a => hcMap f (next a))

theorem hcEval_map {Q A R S : Type} (H : Q → A) (f : R → S) (p : HonestCall.Program Q A R) :
    hcEval H (hcMap f p) = f (hcEval H p) := by
  induction p with
  | done r => rfl
  | ask q next ih => exact ih (H q)

theorem hcQueries_map {Q A R S : Type} (H : Q → A) (f : R → S) (p : HonestCall.Program Q A R) :
    hcQueries H (hcMap f p) = hcQueries H p := by
  induction p with
  | done r => rfl
  | ask q next ih => simp only [hcMap, hcQueries, ih]

/-- Any query-program form yields a campaign program computing `f (F O)` on every oracle with at
most `B` queries on every oracle. -/
theorem qf_program {α S : Type} {B : Nat} {F : Oracle → Result α} (h : QF B F) (f : Result α → S) :
    ∃ P : HonestCall.Program Bytes State S,
      (∀ O, hcEval O P = f (F O)) ∧ ∀ O, hcQueries O P ≤ B := by
  obtain ⟨p, hp, hc⟩ := h
  refine ⟨hcMap f (toHC p), fun O => ?_, fun O => ?_⟩
  · rw [hcEval_map, hcEval_toHC, hp]
  · rw [hcQueries_map, hcQueries_toHC]; exact hc O

#print axioms qf_bind
#print axioms qf_loop
#print axioms qf_program

end AspisE2E.PortH.Night.QueryForm
