import AspisX2.Funs

/-!
# E2EPoolCostFCore — failure-aware counting monad for the Aeneas Pool code (job cost-k, T09)

Phase E of M-F1-7 (`E2EPoolCostCore`) counted permutation calls with `StateT Nat Result`: a failing
run of that monad loses its counter, so only accepted runs were covered.  This file replaces it by a
monad whose failures keep the counter:

`CR α = Nat → Result (Except Error α × Nat)`.

* `pure a` returns `ok (.ok a, s)`; `bind` stops at the first `.error e` and keeps the count reached;
* an original computation `r : Result α` is lifted by `outc r` (`monadLift`), which maps
  `ok a ↦ ok (.ok a, s)`, `fail e ↦ ok (.error e, s)` (the error and the count so far are kept) and
  `div ↦ div`; lifted calls cost `0`;
* `tick` adds one; it is executed only by the mirror of the Poseidon2 permutation.

`SimCost m r N` says: for every start count `s` there is a final count `s' ≤ s + N` with
`m s = outc r s'`.  So the counted mirror has EXACTLY the outcome of the original (`ok a`, Aeneas
failure `fail e`, or divergence), and on every terminating outcome (accepted, rejected with a
`ProgramError` value, or Aeneas failure) the number of ticks executed before it returned is at most
`N`.  No hypothesis on the outcome of the original is made.
-/
set_option autoImplicit false

namespace AspisE2E.PoolCostF

open Aeneas Aeneas.Std Result ControlFlow Error

/-- Failure-aware counted computation. -/
def CR (α : Type) : Type := Nat → Result (Except Error α × Nat)

/-- Outcome of an original computation, with final count `s`. -/
def outc {α : Type} (r : Result α) (s : Nat) : Result (Except Error α × Nat) :=
  match r.match with
  | .ok a => Result.ok (.ok a, s)
  | .vis (.fail e) _ => Result.ok (.error e, s)
  | .div => Result.div

@[simp] theorem outc_ok {α : Type} (a : α) (s : Nat) :
    outc (Result.ok a) s = Result.ok (.ok a, s) := by simp [outc]

@[simp] theorem outc_fail {α : Type} (e : Error) (s : Nat) :
    outc (Result.fail e : Result α) s = Result.ok (.error e, s) := by simp [outc]

@[simp] theorem outc_div {α : Type} (s : Nat) : outc (Result.div : Result α) s = Result.div := by
  simp [outc]

/-- Every `vis` node of `Result` is a failure. -/
theorem vis_eq_fail {α : Type} (i : RustEffect.Input) (k : RustEffect.Output i → Result α) :
    ∃ e, Result.vis i k = Result.fail e := by
  cases i with
  | fail e =>
    refine ⟨e, ?_⟩
    rw [Result.fail_eq_vis]
    congr
    funext x
    exact PEmpty.elim x

/-- Every `Result` is a value, a failure or divergence. -/
theorem result_trichotomy {α : Type} (r : Result α) :
    (∃ a, r = Result.ok a) ∨ (∃ e, r = Result.fail e) ∨ r = Result.div := by
  cases r using Result.cases with
  | ret a => exact Or.inl ⟨a, rfl⟩
  | vis i k => exact Or.inr (Or.inl (vis_eq_fail i k))
  | div => exact Or.inr (Or.inr rfl)

def CR.pure' {α : Type} (a : α) : CR α := fun s => Result.ok (.ok a, s)

/-- Continuation of `bind`: continue on a value, keep error and count otherwise. -/
def CR.k {α β : Type} (f : α → CR β) (p : Except Error α × Nat) : Result (Except Error β × Nat) :=
  match p with
  | (.ok a, s1) => f a s1
  | (.error e, s1) => Result.ok (.error e, s1)

def CR.bind' {α β : Type} (m : CR α) (f : α → CR β) : CR β := fun s =>
  Aeneas.Std.bind (m s) (CR.k f)

instance : Monad CR where
  pure := CR.pure'
  bind := CR.bind'

instance : MonadLift Result CR where
  monadLift r := fun s => outc r s

/-- One Poseidon2 permutation call. -/
def tick : CR Unit := fun s => Result.ok (.ok (), s + 1)

theorem bind_apply {α β : Type} (m : CR α) (f : α → CR β) (s : Nat) :
    (m >>= f) s = Aeneas.Std.bind (m s) (CR.k f) := rfl

theorem lift_apply {α : Type} (r : Result α) (s : Nat) : (monadLift r : CR α) s = outc r s := rfl

theorem pure_apply {α : Type} (a : α) (s : Nat) : (pure a : CR α) s = Result.ok (.ok a, s) := rfl

theorem tick_apply (s : Nat) : tick s = Result.ok (.ok (), s + 1) := rfl

@[simp] theorem k_ok {α β : Type} (f : α → CR β) (a : α) (s : Nat) : CR.k f (.ok a, s) = f a s := rfl

@[simp] theorem k_error {α β : Type} (f : α → CR β) (e : Error) (s : Nat) :
    CR.k f (.error e, s) = Result.ok (.error e, s) := rfl

theorem lift_ok_bind {α β : Type} (a : α) (f : α → CR β) :
    ((monadLift (Result.ok a) : CR α) >>= f) = f a := by
  funext s
  rw [bind_apply, lift_apply, outc_ok, bind_ok, k_ok]

theorem lift_fail_bind {α β : Type} (e : Error) (f : α → CR β) (s : Nat) :
    ((monadLift (Result.fail e : Result α) : CR α) >>= f) s = Result.ok (.error e, s) := by
  rw [bind_apply, lift_apply, outc_fail, bind_ok, k_error]

theorem lift_div_bind {α β : Type} (f : α → CR β) (s : Nat) :
    ((monadLift (Result.div : Result α) : CR α) >>= f) s = Result.div := by
  rw [bind_apply, lift_apply, outc_div, bind_div]

/-- The final count of an outcome equation is determined by the counted run. -/
theorem outc_count_eq {α : Type} {r : Result α} {s' s0 : Nat} {t : Except Error α}
    (h : outc r s' = Result.ok (t, s0)) : s' = s0 := by
  cases r using Result.cases with
  | ret a =>
    rw [outc_ok] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    exact this.2
  | vis i k =>
    obtain ⟨e, he⟩ := vis_eq_fail i k
    rw [he, outc_fail] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    exact this.2
  | div =>
    rw [outc_div] at h
    exact absurd h div_not_ok

theorem bind_ok_inv' {α β : Type} (m : Result α) (f : α → Result β) (y : β)
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [bind_ok] using h⟩
  | div => simp at h
  | vis e k => have he := congrArg Result.match h; simp [bind_vis] at he

/-! ### The simulation-with-cost relation -/

/-- `m` (the counted mirror) has exactly the outcome of the original `r`, from every start count
`s`, with a final count `s' ≤ s + N`.  Covers accepted, rejected and failing runs. -/
def SimCost {α : Type} (m : CR α) (r : Result α) (N : Nat) : Prop :=
  ∀ s : Nat, ∃ s', s' ≤ s + N ∧ m s = outc r s'

theorem SimCost.mono {α : Type} {m : CR α} {r : Result α} {N N' : Nat} (h : SimCost m r N)
    (hN : N ≤ N') : SimCost m r N' := by
  intro s
  obtain ⟨s', c, h1⟩ := h s
  exact ⟨s', by omega, h1⟩

theorem SimCost.lift {α : Type} (r : Result α) : SimCost (monadLift r : CR α) r 0 := by
  intro s
  exact ⟨s, by omega, rfl⟩

theorem SimCost.pure' {α : Type} (a : α) : SimCost (pure a : CR α) (Result.ok a) 0 := by
  intro s
  exact ⟨s, by omega, by rw [pure_apply, outc_ok]⟩

theorem SimCost.tick : SimCost tick (Result.ok ()) 1 := by
  intro s
  exact ⟨s + 1, le_refl _, by rw [tick_apply, outc_ok]⟩

/-- Dependent bind: on a value `x` of the head (satisfying `V x`, which the head's lemma
establishes), the head cost `P x` and the continuation's budget `Q x` add up to at most `N`; on a
failure of the head its cost is at most `N`. -/
theorem SimCost.bindD {α β : Type} {m : CR α} {A : Result α} {f : α → CR β} {g : α → Result β}
    {P Q : α → Nat} {V : α → Prop} {N : Nat}
    (hm : ∀ s : Nat, ∃ s1, s1 ≤ s + N ∧ m s = outc A s1 ∧
      ∀ x, A = Result.ok x → s1 ≤ s + P x ∧ V x)
    (hf : ∀ x, V x → SimCost (f x) (g x) (Q x)) (hN : ∀ x, V x → P x + Q x ≤ N) :
    SimCost (m >>= f) (A >>= g) N := by
  intro s
  obtain ⟨s1, c1, h1, hx⟩ := hm s
  cases A using Result.cases with
  | ret a =>
    obtain ⟨cP, hV⟩ := hx a rfl
    obtain ⟨s2, c2, h2⟩ := hf a hV s1
    have := hN a hV
    refine ⟨s2, by omega, ?_⟩
    rw [bind_apply, h1, outc_ok, bind_ok, k_ok, h2, bind_tc_ok]
  | vis i k =>
    obtain ⟨e, he⟩ := vis_eq_fail i k
    rw [he] at h1 ⊢
    refine ⟨s1, c1, ?_⟩
    rw [bind_apply, h1, outc_fail, bind_ok, k_error, bind_tc_fail, outc_fail]
  | div =>
    refine ⟨s1, c1, ?_⟩
    rw [bind_apply, h1, outc_div, bind_div, bind_tc_div, outc_div]

theorem SimCost.bindS {α β : Type} {m : CR α} {A : Result α} {f : α → CR β} {g : α → Result β}
    {N1 N : Nat}
    (hm : SimCost m A N1) (hf : ∀ a, SimCost (f a) (g a) (N - N1)) (hN : N1 ≤ N) :
    SimCost (m >>= f) (A >>= g) N := by
  refine SimCost.bindD (P := fun _ => N1) (Q := fun _ => N - N1) (V := fun _ => True) ?_
    (fun x _ => hf x) (fun _ _ => by omega)
  intro s
  obtain ⟨s1, c1, h1⟩ := hm s
  exact ⟨s1, by omega, h1, fun _ _ => ⟨c1, trivial⟩⟩

/-- Constant-cost bind with a validity predicate established from the original's value. -/
theorem SimCost.bindV {α β : Type} {m : CR α} {A : Result α} {f : α → CR β} {g : α → Result β}
    {V : α → Prop} {N1 N2 N : Nat}
    (hm : SimCost m A N1) (hV : ∀ x, A = Result.ok x → V x)
    (hf : ∀ x, V x → SimCost (f x) (g x) N2) (hN : N1 + N2 ≤ N) :
    SimCost (m >>= f) (A >>= g) N := by
  refine SimCost.bindD (P := fun _ => N1) (Q := fun _ => N2) (V := V) ?_ hf (fun _ _ => hN)
  intro s
  obtain ⟨s1, c1, h1⟩ := hm s
  exact ⟨s1, by omega, h1, fun x hx => ⟨c1, hV x hx⟩⟩

theorem SimCost.ite' {α : Type} {c : Prop} [Decidable c] {m1 m2 : CR α} {r1 r2 : Result α} {N : Nat}
    (h1 : SimCost m1 r1 N) (h2 : SimCost m2 r2 N) :
    SimCost (if c then m1 else m2) (if c then r1 else r2) N := by
  by_cases hc : c
  · simp only [hc, if_true]; exact h1
  · simp only [hc, if_false]; exact h2

theorem SimCost.ite'' {α : Type} {c : Prop} [Decidable c] {m1 m2 : CR α} {r1 r2 : Result α} {N : Nat}
    (h1 : c → SimCost m1 r1 N) (h2 : ¬ c → SimCost m2 r2 N) :
    SimCost (if c then m1 else m2) (if c then r1 else r2) N := by
  by_cases hc : c
  · simp only [hc, if_true]; exact h1 hc
  · simp only [hc, if_false]; exact h2 hc

theorem SimCost.dite' {α : Type} {c : Prop} [Decidable c] {m1 : c → CR α} {m2 : ¬ c → CR α}
    {r1 : c → Result α} {r2 : ¬ c → Result α} {N : Nat}
    (h1 : ∀ h, SimCost (m1 h) (r1 h) N) (h2 : ∀ h, SimCost (m2 h) (r2 h) N) :
    SimCost (if h : c then m1 h else m2 h) (if h : c then r1 h else r2 h) N := by
  by_cases hc : c
  · simp only [hc, _root_.dite_true]; exact h1 hc
  · simp only [hc, _root_.dite_false]; exact h2 hc

/-! ### Loops -/

section Loops
variable {α β : Type}

/-- The step function of `loopC`: an error of the body ends the loop with the count reached. -/
def loopStep (body : α → CR (ControlFlow α β)) (p : α × Nat) :
    Result (ControlFlow (α × Nat) (Except Error β × Nat)) :=
  Aeneas.Std.bind (body p.1 p.2) fun q =>
    match q with
    | (.ok (ControlFlow.cont a), s1) => Result.ok (ControlFlow.cont (a, s1))
    | (.ok (ControlFlow.done b), s1) => Result.ok (ControlFlow.done (.ok b, s1))
    | (.error e, s1) => Result.ok (ControlFlow.done (.error e, s1))

/-- Counted loop. -/
def loopC (body : α → CR (ControlFlow α β)) (x : α) : CR β :=
  fun s => Aeneas.Std.loop (loopStep body) (x, s)

/-- One step of a counted loop against one step of the original loop, every outcome. -/
theorem loopC_step (body' : α → CR (ControlFlow α β)) (body : α → Result (ControlFlow α β))
    (x : α) (s s1 : Nat) (h : body' x s = outc (body x) s1) :
    (∀ x', body x = Result.ok (ControlFlow.cont x') →
      loopC body' x s = loopC body' x' s1 ∧ Aeneas.Std.loop body x = Aeneas.Std.loop body x') ∧
    (∀ b, body x = Result.ok (ControlFlow.done b) →
      loopC body' x s = outc (Result.ok b) s1 ∧ Aeneas.Std.loop body x = Result.ok b) ∧
    (∀ e, body x = Result.fail e →
      loopC body' x s = outc (Result.fail e : Result β) s1 ∧ Aeneas.Std.loop body x = Result.fail e) ∧
    (body x = Result.div → loopC body' x s = Result.div ∧ Aeneas.Std.loop body x = Result.div) := by
  have hm : loopC body' x s = Aeneas.Std.loop (loopStep body') (x, s) := rfl
  refine ⟨fun x' hb => ?_, fun b hb => ?_, fun e hb => ?_, fun hb => ?_⟩
  · rw [hb, outc_ok] at h
    refine ⟨?_, ?_⟩
    · rw [hm, loop.eq_1]
      have : loopStep body' (x, s) = Result.ok (ControlFlow.cont (x', s1)) := by
        unfold loopStep; rw [h, bind_ok]
      rw [this, bind_ok]; rfl
    · rw [loop.eq_1, hb, bind_ok]
  · rw [hb, outc_ok] at h
    refine ⟨?_, ?_⟩
    · rw [hm, loop.eq_1]
      have : loopStep body' (x, s) = Result.ok (ControlFlow.done (.ok b, s1)) := by
        unfold loopStep; rw [h, bind_ok]
      rw [this, bind_ok, outc_ok]
    · rw [loop.eq_1, hb, bind_ok]
  · rw [hb, outc_fail] at h
    refine ⟨?_, ?_⟩
    · rw [hm, loop.eq_1]
      have : loopStep body' (x, s) = Result.ok (ControlFlow.done (.error e, s1)) := by
        unfold loopStep; rw [h, bind_ok]
      rw [this, bind_ok, outc_fail]
    · rw [loop.eq_1, hb, bind_fail]
  · rw [hb, outc_div] at h
    refine ⟨?_, ?_⟩
    · rw [hm, loop.eq_1]
      have : loopStep body' (x, s) = Result.div := by
        unfold loopStep; rw [h, bind_div]
      rw [this, bind_div]
    · rw [loop.eq_1, hb, bind_div]

/-- Combined simulation and cost of a loop, every outcome, by induction on a measure.
Each step costs at most `c`, a `cont` step decreases the measure, and a step taken at measure `0`
that returns (a value or an error) costs at most `d`. -/
theorem loopC_simcost (body' : α → CR (ControlFlow α β)) (body : α → Result (ControlFlow α β))
    (μ : α → Nat) (P : α → Prop) (c d : Nat)
    (hstep : ∀ x, P x → ∀ s : Nat, ∃ s', s' ≤ s + c ∧ body' x s = outc (body x) s' ∧
      (∀ x', body x = Result.ok (ControlFlow.cont x') → P x' ∧ μ x' < μ x) ∧
      (μ x = 0 → ∀ (t : Except Error (ControlFlow α β)) (s0 : Nat),
        body' x s = Result.ok (t, s0) → s0 ≤ s + d)) :
    ∀ (n : Nat) (x : α), μ x = n → P x → ∀ s : Nat, ∃ s', s' ≤ s + c * μ x + d ∧
      loopC body' x s = outc (Aeneas.Std.loop body x) s' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hP s
    obtain ⟨s1, c1, h1, hcont, hzero⟩ := hstep x hP s
    obtain ⟨Hc, Hd, Hf, Hv⟩ := loopC_step body' body x s s1 h1
    -- cost of a returning (non-`cont`) step
    have hret : ∀ t, body' x s = Result.ok (t, s1) → s1 ≤ s + c * μ x + d := by
      intro t ht
      rcases Nat.eq_zero_or_pos (μ x) with h0 | hpos
      · have := hzero h0 t s1 ht
        rw [h0, Nat.mul_zero]; omega
      · have : c ≤ c * μ x := Nat.le_mul_of_pos_right c hpos
        omega
    rcases result_trichotomy (body x) with ⟨r, hB⟩ | ⟨e, hB⟩ | hB
    · cases r with
      | cont x' =>
        obtain ⟨hP', hlt⟩ := hcont x' hB
        obtain ⟨e1, e2⟩ := Hc x' hB
        obtain ⟨s2, c2, h2⟩ := ih (μ x') (by omega) x' rfl hP' s1
        refine ⟨s2, ?_, by rw [e1, e2]; exact h2⟩
        have h3 : c * μ x' + c ≤ c * μ x := by
          calc c * μ x' + c = c * (μ x' + 1) := by ring
            _ ≤ c * μ x := Nat.mul_le_mul_left c (by omega)
        omega
      | done b =>
        obtain ⟨e1, e2⟩ := Hd b hB
        exact ⟨s1, hret _ (by rw [h1, hB, outc_ok]), by rw [e1, e2]⟩
    · obtain ⟨e1, e2⟩ := Hf e hB
      exact ⟨s1, hret _ (by rw [h1, hB, outc_fail]), by rw [e1, e2]⟩
    · obtain ⟨e1, e2⟩ := Hv hB
      exact ⟨s, by omega, by rw [e1, e2, outc_div]⟩

end Loops

/-- Straight-line combined simulation and cost: closes `SimCost mirror original N`, `ts` are the
lemmas of the mirrored callees.  Numeric side goals are closed by `omega`. -/
syntax "simcost_steps" " [" term,* "] " : tactic
macro_rules
  | `(tactic| simcost_steps [$ts,*]) =>
    `(tactic| (repeat' (first
      | (with_reducible first
          | apply SimCost.lift | apply SimCost.pure' | apply SimCost.tick
          | refine SimCost.mono (SimCost.lift _) ?_ | refine SimCost.mono (SimCost.pure' _) ?_
          | refine SimCost.mono SimCost.tick ?_)
      | (with_reducible first $[| apply $ts]*)
      | (with_reducible refine SimCost.mono (by first $[| apply $ts]*) ?_)
      | (refine SimCost.ite'' (fun _ => ?_) (fun _ => ?_))
      | (apply SimCost.dite')
      | (apply SimCost.bindS)
      | (with_reducible intro x; try (obtain ⟨_, _⟩ := (x : _ × _); simp only [Aeneas.Std.uncurry_apply_pair]))
      | (split <;> try simp only []))))

syntax "simcost_auto" " [" term,* "] " : tactic
macro_rules
  | `(tactic| simcost_auto [$ts,*]) =>
    `(tactic| (simcost_steps [$ts,*] <;> (try dsimp only) <;> omega))

/-! ### Mirror-only cost bounds on returning runs (exit analysis of loop bodies) -/

/-- Every run of `m` that returns (a value or an error) from `s` ends at a count `≤ s + N`. -/
def CostLE {α : Type} (m : CR α) (N : Nat) : Prop :=
  ∀ (s : Nat) (t : Except Error α) (s' : Nat), m s = Result.ok (t, s') → s' ≤ s + N

theorem CostLE.lift {α : Type} (r : Result α) : CostLE (monadLift r : CR α) 0 := by
  intro s t s' h
  rw [lift_apply] at h
  have := outc_count_eq h
  omega

theorem CostLE.tick : CostLE tick 1 := by
  intro s t s' h
  rw [tick_apply] at h
  have := Result.ok_injective h
  simp only [Prod.mk.injEq] at this
  omega

theorem CostLE.of_simCost {α : Type} {m : CR α} {r : Result α} {N : Nat} (h : SimCost m r N) :
    CostLE m N := by
  intro s t s' hr
  obtain ⟨s1, c1, h1⟩ := h s
  rw [h1] at hr
  have := outc_count_eq hr
  omega

/-- Inversion of a run of a bind that returns a VALUE, the head having a known bound. -/
theorem inv_bind {α β : Type} {m : CR α} {f : α → CR β} {N s : Nat} {b : β} {s' : Nat}
    (hm : CostLE m N) (h : (m >>= f) s = Result.ok (.ok b, s')) :
    ∃ (a : α) (s1 : Nat), s1 ≤ s + N ∧ f a s1 = Result.ok (.ok b, s') := by
  rw [bind_apply] at h
  obtain ⟨⟨t, s1⟩, h1, h2⟩ := bind_ok_inv' _ _ _ h
  cases t with
  | ok a => exact ⟨a, s1, hm s _ s1 h1, h2⟩
  | error e =>
    rw [k_error] at h2
    have := Result.ok_injective h2
    simp only [Prod.mk.injEq] at this
    cases this.1

/-- Inversion of a lifted computation returning a value. -/
theorem run_lift_ok_inv {α : Type} {r : Result α} {s : Nat} {a : α} {s' : Nat}
    (h : (monadLift r : CR α) s = Result.ok (.ok a, s')) : r = Result.ok a ∧ s' = s := by
  rw [lift_apply] at h
  cases r using Result.cases with
  | ret x =>
    rw [outc_ok] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq, Except.ok.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, rfl⟩
  | vis i k =>
    obtain ⟨e, he⟩ := vis_eq_fail i k
    rw [he, outc_fail] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    cases this.1
  | div =>
    rw [outc_div] at h
    exact absurd h div_not_ok

end AspisE2E.PoolCostF
