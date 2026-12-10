import AspisX2.Funs

/-!
# E2EPoolCostCore — counting monad for the Aeneas Pool code (M-F1-7 Phase E)

`CR α = StateT Nat Result α` is the extracted `Result` monad with a counter.  A mirror of an
Aeneas definition has the same text as the original, with callees on the Poseidon2 path replaced
by their mirrors, `loop` replaced by `loopC` and the result type `Result T` by `CR T`; callees off
the path are lifted (count 0) by the monad lift.  The only counter increment is `tick`, executed by
the mirror of `permute_optimized_untraced`.

`SimCost m r N` relates a mirror `m` to the original result `r`: whenever the ORIGINAL returns
`ok a`, the mirror, started at any counter `s`, returns `ok (a, s')` with the SAME value `a` and
`s' ≤ s + N`.  Failing or diverging runs of the original are not covered.
-/
set_option autoImplicit false

namespace AspisE2E.PoolCost

open Aeneas Aeneas.Std Result ControlFlow Error

abbrev CR (α : Type) : Type := StateT Nat Result α

/-- One Poseidon2 permutation call. -/
def tick : CR Unit := fun s => pure ((), s + 1)

def SimCost {α : Type} (m : CR α) (r : Result α) (N : Nat) : Prop :=
  ∀ (s : Nat) (a : α), r = Result.ok a → ∃ s', m.run s = Result.ok (a, s') ∧ s' ≤ s + N

/-- Every successful run of the (mirror) computation `m` started at `s` ends at `s' ≤ s + N`. -/
def CostLE {α : Type} (m : CR α) (N : Nat) : Prop :=
  ∀ (s : Nat) (a : α) (s' : Nat), m.run s = Result.ok (a, s') → s' ≤ s + N

/-- Counted loop: `loop` over the pair (state, counter). -/
def loopC {α β : Type} (body : α → CR (ControlFlow α β)) (x : α) : CR β :=
  fun s =>
    Aeneas.Std.loop (fun p : α × Nat =>
      (body p.1).run p.2 >>= fun q : ControlFlow α β × Nat =>
        match q.1 with
        | ControlFlow.cont a => pure (ControlFlow.cont (a, q.2))
        | ControlFlow.done b => pure (ControlFlow.done (b, q.2))) (x, s)

theorem bind_ok_inv' {α β : Type} (m : Result α) (f : α → Result β) (y : β)
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [bind_ok] using h⟩
  | div => simp at h
  | vis e k => have he := congrArg Result.match h; simp [bind_vis] at he

theorem run_bind_ok_inv {α β : Type} {m : CR α} {f : α → CR β} {s : Nat} {b : β} {s' : Nat}
    (h : (m >>= f).run s = Result.ok (b, s')) :
    ∃ (a : α) (s1 : Nat), m.run s = Result.ok (a, s1) ∧ (f a).run s1 = Result.ok (b, s') := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := bind_ok_inv' _ _ _ h
  exact ⟨a, s1, h1, h2⟩

theorem run_lift_ok_inv {α : Type} {r : Result α} {s : Nat} {a : α} {s' : Nat}
    (h : (monadLift r : CR α).run s = Result.ok (a, s')) : r = Result.ok a ∧ s' = s := by
  have h' : (r >>= fun a => (pure (a, s) : Result (α × Nat))) = Result.ok (a, s') := h
  obtain ⟨x, hx, hy⟩ := bind_ok_inv' _ _ _ h'
  have hy' : (Result.ok (x, s) : Result (α × Nat)) = Result.ok (a, s') := hy
  have := Result.ok_injective hy'
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨hx, rfl⟩

/-! ### Combined simulation/cost lemmas -/

theorem SimCost.mono {α : Type} {m : CR α} {r : Result α} {N N' : Nat} (h : SimCost m r N)
    (hN : N ≤ N') : SimCost m r N' := by
  intro s a hr
  obtain ⟨s', h1, h2⟩ := h s a hr
  exact ⟨s', h1, by omega⟩

theorem SimCost.lift {α : Type} (r : Result α) : SimCost (monadLift r : CR α) r 0 := by
  intro s a h
  refine ⟨s, ?_, by omega⟩
  show (r >>= fun a => (pure (a, s) : Result (α × Nat))) = Result.ok (a, s)
  rw [h]; simp only [bind_tc_ok]; rfl

theorem SimCost.pure' {α : Type} (a : α) : SimCost (pure a : CR α) (Result.ok a) 0 := by
  intro s b h
  have := Result.ok_injective h
  subst this
  exact ⟨s, rfl, by omega⟩

theorem SimCost.bindS {α β : Type} {m : CR α} {A : Result α} {f : α → CR β} {g : α → Result β}
    {N1 N : Nat}
    (hm : SimCost m A N1) (hf : ∀ a, SimCost (f a) (g a) (N - N1)) (hN : N1 ≤ N) :
    SimCost (m >>= f) (A >>= g) N := by
  intro s b h
  obtain ⟨x, hx, hg⟩ := bind_ok_inv' _ _ _ h
  obtain ⟨s1, h1, c1⟩ := hm s x hx
  obtain ⟨s2, h2, c2⟩ := hf x s1 b hg
  refine ⟨s2, ?_, by omega⟩
  rw [StateT.run_bind, h1]
  simp only [bind_tc_ok]
  exact h2

/-- Dependent bind: the head's cost and the continuation's budget depend on the head's value `x`
(for values satisfying the validity predicate `V`, which the head's lemma must also establish). -/
theorem SimCost.bindD {α β : Type} {m : CR α} {A : Result α} {f : α → CR β} {g : α → Result β}
    {P Q : α → Nat} {V : α → Prop} {N : Nat}
    (hm : ∀ (s : Nat) (x : α), A = Result.ok x →
      ∃ s1, m.run s = Result.ok (x, s1) ∧ s1 ≤ s + P x ∧ V x)
    (hf : ∀ x, V x → SimCost (f x) (g x) (Q x)) (hN : ∀ x, V x → P x + Q x ≤ N) :
    SimCost (m >>= f) (A >>= g) N := by
  intro s b h
  obtain ⟨x, hx, hg⟩ := bind_ok_inv' _ _ _ h
  obtain ⟨s1, h1, c1, hV⟩ := hm s x hx
  obtain ⟨s2, h2, c2⟩ := hf x hV s1 b hg
  have := hN x hV
  refine ⟨s2, ?_, by omega⟩
  rw [StateT.run_bind, h1]
  simp only [bind_tc_ok]
  exact h2

/-- Constant-cost bind with a validity predicate established from the original's value. -/
theorem SimCost.bindV {α β : Type} {m : CR α} {A : Result α} {f : α → CR β} {g : α → Result β}
    {V : α → Prop} {N1 N2 N : Nat}
    (hm : SimCost m A N1) (hV : ∀ x, A = Result.ok x → V x)
    (hf : ∀ x, V x → SimCost (f x) (g x) N2) (hN : N1 + N2 ≤ N) :
    SimCost (m >>= f) (A >>= g) N := by
  refine SimCost.bindD (P := fun _ => N1) (Q := fun _ => N2) (V := V) ?_ hf (fun _ _ => hN)
  intro s x hx
  obtain ⟨s1, h1, c1⟩ := hm s x hx
  exact ⟨s1, h1, c1, hV x hx⟩

theorem SimCost.ite' {α : Type} {c : Prop} [Decidable c] {m1 m2 : CR α} {r1 r2 : Result α} {N : Nat}
    (h1 : SimCost m1 r1 N) (h2 : SimCost m2 r2 N) :
    SimCost (if c then m1 else m2) (if c then r1 else r2) N := by
  by_cases hc : c <;> simp [hc, h1, h2]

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

/-- The step function of `loopC`. -/
def loopStep (body : α → CR (ControlFlow α β)) (p : α × Nat) :
    Result (ControlFlow (α × Nat) (β × Nat)) :=
  (body p.1).run p.2 >>= fun q : ControlFlow α β × Nat =>
    match q.1 with
    | ControlFlow.cont a => pure (ControlFlow.cont (a, q.2))
    | ControlFlow.done b => pure (ControlFlow.done (b, q.2))

theorem loopC_run (body : α → CR (ControlFlow α β)) (x : α) (s : Nat) :
    (loopC body x).run s = Aeneas.Std.loop (loopStep body) (x, s) := rfl

theorem loopC_step_cont {body : α → CR (ControlFlow α β)} {x x' : α} {s s1 : Nat}
    (h : (body x).run s = Result.ok (ControlFlow.cont x', s1)) :
    (loopC body x).run s = (loopC body x').run s1 := by
  rw [loopC_run, loopC_run, loop.eq_1]
  have : loopStep body (x, s) = Result.ok (ControlFlow.cont (x', s1)) := by
    unfold loopStep
    simp only [h]
    simp [bind_tc_ok]
    rfl
  rw [this]
  simp only [bind_ok]

theorem loopC_step_done {body : α → CR (ControlFlow α β)} {x : α} {b : β} {s s1 : Nat}
    (h : (body x).run s = Result.ok (ControlFlow.done b, s1)) :
    (loopC body x).run s = Result.ok (b, s1) := by
  rw [loopC_run, loop.eq_1]
  have : loopStep body (x, s) = Result.ok (ControlFlow.done (b, s1)) := by
    unfold loopStep
    simp only [h]
    simp [bind_tc_ok]
    rfl
  rw [this]
  simp only [bind_ok]

/-- Inversion of a successful run of `loopC`. -/
theorem loopC_run_ok_inv {body : α → CR (ControlFlow α β)} {x : α} {s : Nat} {b : β} {s' : Nat}
    (h : (loopC body x).run s = Result.ok (b, s')) :
    (body x).run s = Result.ok (ControlFlow.done b, s') ∨
    ∃ (x' : α) (s1 : Nat), (body x).run s = Result.ok (ControlFlow.cont x', s1) ∧
      (loopC body x').run s1 = Result.ok (b, s') := by
  rw [loopC_run, loop.eq_1] at h
  obtain ⟨cf, hcf, hk⟩ := bind_ok_inv' _ _ _ h
  unfold loopStep at hcf
  obtain ⟨⟨c, s1⟩, hb, hr⟩ := bind_ok_inv' _ _ _ hcf
  cases c with
  | cont x' =>
    right
    have : cf = ControlFlow.cont (x', s1) := (Result.ok_injective hr).symm
    subst this
    exact ⟨x', s1, hb, hk⟩
  | done b' =>
    left
    have : cf = ControlFlow.done (b', s1) := (Result.ok_injective hr).symm
    subst this
    have := Result.ok_injective hk
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact hb

/-- Simulation of a loop by induction on a measure. -/
theorem loopC_sim (body' : α → CR (ControlFlow α β)) (body : α → Result (ControlFlow α β))
    (μ : α → Nat) (P : α → Prop)
    (hstep : ∀ x, P x → ∀ (s : Nat) (a : ControlFlow α β), body x = Result.ok a →
      ∃ s', (body' x).run s = Result.ok (a, s') ∧
        ∀ x', a = ControlFlow.cont x' → P x' ∧ μ x' < μ x) :
    ∀ (n : Nat) (x : α), μ x = n → P x → ∀ (b : β), Aeneas.Std.loop body x = Result.ok b →
      ∀ s, ∃ s', (loopC body' x).run s = Result.ok (b, s') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hP b hl s
    rw [loop.eq_1] at hl
    obtain ⟨cf, hcf, hk⟩ := bind_ok_inv' _ _ _ hl
    obtain ⟨s1, hb, hdec⟩ := hstep x hP s cf hcf
    cases cf with
    | cont x' =>
      obtain ⟨hP', hlt⟩ := hdec x' rfl
      have hk' : Aeneas.Std.loop body x' = Result.ok b := hk
      obtain ⟨s2, h2⟩ := ih (μ x') (by omega) x' rfl hP' b hk' s1
      exact ⟨s2, by rw [loopC_step_cont hb]; exact h2⟩
    | done b' =>
      have : b' = b := Result.ok_injective hk
      subst this
      exact ⟨s1, loopC_step_done hb⟩

/-- Cost of a loop by induction on a measure. -/
theorem loopC_cost (body' : α → CR (ControlFlow α β)) (μ : α → Nat) (P : α → Prop) (c d : Nat)
    (hstep : ∀ x, P x → ∀ (s : Nat) (a : ControlFlow α β) (s' : Nat),
      (body' x).run s = Result.ok (a, s') →
        (∀ x', a = ControlFlow.cont x' → P x' ∧ μ x' < μ x ∧ s' ≤ s + c) ∧
        (∀ b, a = ControlFlow.done b → s' ≤ s + d)) :
    ∀ (n : Nat) (x : α), μ x = n → P x → ∀ (s : Nat) (b : β) (s' : Nat),
      (loopC body' x).run s = Result.ok (b, s') → s' ≤ s + c * μ x + d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hP s b s' h
    rcases loopC_run_ok_inv h with hd | ⟨x', s1, hb, hr⟩
    · have := (hstep x hP s _ _ hd).2 b rfl
      omega
    · obtain ⟨hP', hlt, hc⟩ := (hstep x hP s _ _ hb).1 x' rfl
      have := ih (μ x') (by omega) x' rfl hP' s1 b s' hr
      have h3 : c * μ x' + c ≤ c * μ x := by
        calc c * μ x' + c = c * (μ x' + 1) := by ring
          _ ≤ c * μ x := Nat.mul_le_mul_left c (by omega)
      omega


/-- Combined simulation and cost of a loop, by induction on a measure.  `hstep` gives, for each
original step that returns `ok a`, a mirror step with the same value, cost `≤ c` on `cont`
(decreasing the measure) and `≤ d` on `done`. -/
theorem loopC_simcost (body' : α → CR (ControlFlow α β)) (body : α → Result (ControlFlow α β))
    (μ : α → Nat) (P : α → Prop) (c d : Nat)
    (hstep : ∀ x, P x → ∀ (a : ControlFlow α β), body x = Result.ok a → ∀ s : Nat,
      ∃ s', (body' x).run s = Result.ok (a, s') ∧
        (∀ x', a = ControlFlow.cont x' → P x' ∧ μ x' < μ x ∧ s' ≤ s + c) ∧
        (∀ b, a = ControlFlow.done b → s' ≤ s + d)) :
    ∀ (n : Nat) (x : α), μ x = n → P x → ∀ (b : β), Aeneas.Std.loop body x = Result.ok b →
      ∀ s, ∃ s', (loopC body' x).run s = Result.ok (b, s') ∧ s' ≤ s + c * μ x + d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hP b hl s
    rw [loop.eq_1] at hl
    obtain ⟨cf, hcf, hk⟩ := bind_ok_inv' _ _ _ hl
    obtain ⟨s1, hb, hc, hd⟩ := hstep x hP cf hcf s
    cases cf with
    | cont x' =>
      obtain ⟨hP', hlt, hcost⟩ := hc x' rfl
      have hk' : Aeneas.Std.loop body x' = Result.ok b := hk
      obtain ⟨s2, h2, c2⟩ := ih (μ x') (by omega) x' rfl hP' b hk' s1
      refine ⟨s2, by rw [loopC_step_cont hb]; exact h2, ?_⟩
      have h3 : c * μ x' + c ≤ c * μ x := by
        calc c * μ x' + c = c * (μ x' + 1) := by ring
          _ ≤ c * μ x := Nat.mul_le_mul_left c (by omega)
      omega
    | done b' =>
      have : b' = b := Result.ok_injective hk
      subst this
      exact ⟨s1, loopC_step_done hb, by have := hd b' rfl; omega⟩

end Loops
/-- Straight-line combined simulation and cost: closes `SimCost mirror original N`, `ts` are the
lemmas of the mirrored callees.  Numeric side goals `n1 ≤ N - ..` are closed by `omega`. -/
syntax "simcost_steps" " [" term,* "] " : tactic
macro_rules
  | `(tactic| simcost_steps [$ts,*]) =>
    `(tactic| (repeat' (first
      | (with_reducible first
          | apply SimCost.lift | apply SimCost.pure'
          | refine SimCost.mono (SimCost.lift _) ?_ | refine SimCost.mono (SimCost.pure' _) ?_)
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

/-! ### Mirror-only cost bounds (used for loop-body exit analysis) -/

theorem CostLE.mono {α : Type} {m : CR α} {N N' : Nat} (h : CostLE m N) (hN : N ≤ N') :
    CostLE m N' := fun s a s' hr => le_trans (h s a s' hr) (by omega)

theorem CostLE.lift {α : Type} (r : Result α) : CostLE (monadLift r : CR α) 0 := by
  intro s a s' h
  have := (run_lift_ok_inv h).2
  omega

theorem CostLE.pure' {α : Type} (a : α) : CostLE (pure a : CR α) 0 := by
  intro s b s' h
  have h' : (Result.ok (a, s) : Result (α × Nat)) = Result.ok (b, s') := h
  have := Result.ok_injective h'
  simp only [Prod.mk.injEq] at this
  omega

theorem CostLE.tick : CostLE tick 1 := by
  intro s a s' h
  have h' : (Result.ok ((), s + 1) : Result (Unit × Nat)) = Result.ok (a, s') := h
  have := Result.ok_injective h'
  simp only [Prod.mk.injEq] at this
  omega

theorem CostLE.bind {α β : Type} {m : CR α} {f : α → CR β} {N1 N2 N : Nat}
    (h1 : CostLE m N1) (h2 : ∀ a, CostLE (f a) N2) (hN : N1 + N2 ≤ N) : CostLE (m >>= f) N := by
  intro s b s' h
  obtain ⟨a, s1, hm, hf⟩ := run_bind_ok_inv h
  have := h1 s a s1 hm
  have := h2 a s1 b s' hf
  omega

theorem CostLE.bindS {α β : Type} {m : CR α} {f : α → CR β} {N1 N : Nat}
    (h1 : CostLE m N1) (h2 : ∀ a, CostLE (f a) (N - N1)) (hN : N1 ≤ N) : CostLE (m >>= f) N :=
  CostLE.bind h1 h2 (by omega)

theorem CostLE.ite' {α : Type} {c : Prop} [Decidable c] {m1 m2 : CR α} {N : Nat}
    (h1 : CostLE m1 N) (h2 : CostLE m2 N) : CostLE (if c then m1 else m2) N := by
  by_cases hc : c <;> simp [hc, h1, h2]

/-- Inversion of a successful run of a bind whose head has a known bound. -/
theorem inv_bind {α β : Type} {m : CR α} {f : α → CR β} {N s : Nat} {b : β} {s' : Nat}
    (hm : CostLE m N) (h : (m >>= f).run s = Result.ok (b, s')) :
    ∃ (a : α) (s1 : Nat), s1 ≤ s + N ∧ (f a).run s1 = Result.ok (b, s') := by
  obtain ⟨a, s1, h1, h2⟩ := run_bind_ok_inv h
  exact ⟨a, s1, hm s a s1 h1, h2⟩

syntax "cost_auto" " [" term,* "] " : tactic
macro_rules
  | `(tactic| cost_auto [$ts,*]) =>
    `(tactic| (repeat' (first
      | (with_reducible first
          | apply CostLE.lift | apply CostLE.pure' | apply CostLE.tick
          | refine CostLE.mono (CostLE.lift _) ?_ | refine CostLE.mono (CostLE.pure' _) ?_
          | refine CostLE.mono CostLE.tick ?_)
      | (with_reducible first $[| apply $ts]*)
      | (with_reducible refine CostLE.mono (by first $[| apply $ts]*) ?_)
      | (apply CostLE.ite')
      | (apply CostLE.bindS)
      | (with_reducible intro x; try (obtain ⟨_, _⟩ := (x : _ × _); simp only [Aeneas.Std.uncurry_apply_pair]))
      | (split <;> try simp only [])))
      <;> omega)


end AspisE2E.PoolCost
