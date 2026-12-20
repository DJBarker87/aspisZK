import E2EPortHNightQueryFormTactic

/-!
# E2EPortHNightQueryFormLoopFacts — progress facts for the four oracle-calling loops of the verifier

Small lemmas about Aeneas library primitives used to show that every `cont` step of the four
digest-calling loops strictly decreases a measure: `Range` and slice iterators, `Array.update`
bounds, and `I32` successor without wrap-around.  Also `night_post_walk`, which decomposes a hypothesis
`body … = ok v` bind by bind.

No `sorry`, no `native_decide`, no new axioms.
-/

set_option autoImplicit false

noncomputable section
namespace AspisE2E.PortH.Night.QueryForm

open Aeneas Aeneas.Std

theorem bind_eq_ok_iff' {α β : Type} (m : Result α) (f : α → Result β) (y : β) :
    Aeneas.Std.bind m f = .ok y ↔ ∃ x, m = .ok x ∧ f x = .ok y := by
  cases h : m <;> simp

theorem lift_ok {α : Type} (x y : α) (h : lift x = .ok y) : y = x := by
  have h' : (Result.ok x : Result α) = .ok y := h
  exact (Result.ok_injective h').symm

theorem range_next_some (it it' : core.ops.range.Range Std.Usize) (b : Std.Usize)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize it = .ok (some b, it')) :
    it'.end.val - it'.start.val < it.end.val - it.start.val ∧ it'.end = it.end := by
  unfold core.iter.range.IteratorRange.next at h
  simp only [core.iter.range.StepUsize, core.iter.range.UScalarStep,
    core.iter.range.UScalarStep.forward_checked, liftFun1, liftFun2, bind_tc_ok, bind_ok] at h
  split at h
  · rename_i hlt
    obtain ⟨n, hn, h⟩ := (bind_eq_ok_iff' _ _ _).mp h
    split at hn
    · simp only [Result.ok.injEq] at hn
      subst hn
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      refine ⟨?_, rfl⟩
      have h1 : it.start.val < it.end.val := by
        revert hlt
        simp [core.cmp.impls.PartialOrdUsize.lt]
      simp only [core.clone.impls.CloneUsize.clone, UScalar.ofNatCore_val_eq] at *
      omega
    · simp only [Result.ok.injEq] at hn
      subst hn
      simp at h
  · simp at h

theorem slice_next_lt {T : Type} (it : core.slice.iter.Iter T) (hlt : it.i < it.slice.len) :
    core.slice.iter.IteratorSliceIter.next it =
      .ok (some (it.slice[it.i]'(by simpa using hlt)), { it with i := it.i + 1 }) := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rfl
  · contradiction

theorem slice_next_ge {T : Type} (it : core.slice.iter.Iter T) (hge : ¬ it.i < it.slice.len) :
    core.slice.iter.IteratorSliceIter.next it = .ok (none, it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · contradiction
  · rfl

theorem slice_next_some {T : Type} (it it' : core.slice.iter.Iter T) (x : T)
    (h : core.slice.iter.IteratorSliceIter.next it = .ok (some x, it')) :
    it.i < it.slice.len ∧ it' = { it with i := it.i + 1 } := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact ⟨by assumption, h.2.symm⟩
  · simp at h

theorem update_ok_lt {α : Type} {n : Std.Usize} (v : Aeneas.Std.Array α n) (i : Std.Usize) (x : α)
    (v' : Aeneas.Std.Array α n) (h : v.update i x = .ok v') : i.val < n.val := by
  unfold Aeneas.Std.Array.update at h
  split at h
  · simp at h
  · rename_i hs
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hs
    have hp : (v.val).length = n.val := v.property
    omega

theorem i32_succ (p : Std.I32) (h : p.val < 9) :
    (Std.I32.wrapping_add p 1#i32).val = p.val + 1 := by
  rw [Std.I32.wrapping_add_val_eq]
  have hmin : -2147483648 ≤ p.val := by scalar_tac
  rw [Int.bmod_def]
  simp
  split <;> omega

/-- Loop rule with a state-dependent per-iteration budget `c a` and a potential `Φ`: every
reachable `cont` step decreases `μ` and pays its own budget out of the potential. -/
theorem qf_loop_pot {α β : Type} (body : AspisRefine.Oracle → α → Result (ControlFlow α β))
    (μ c Φ : α → Nat)
    (hb : ∀ a, QF (c a) (fun O => body O a))
    (hprog : ∀ O a a', body O a = .ok (.cont a') → μ a' < μ a ∧ c a + Φ a' ≤ Φ a)
    (hdone : ∀ a, c a ≤ Φ a) :
    ∀ x, QF (Φ x) (fun O => loop (body O) x) := by
  intro x
  induction hx : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hx
    refine qf_congr (G := fun O => loop (body O) x) ?_ (fun O => (loop_unfold (body O) x).symm)
    refine qf_mono (qf_bind (B2 := Φ x - c x) (hb x) (fun r hr => ?_)) (by have := hdone x; omega)
    obtain ⟨O0, hO0⟩ := hr
    cases r with
    | cont x' =>
      have hp := hprog O0 x x' hO0
      exact qf_mono (ih (μ x') hp.1 x' rfl) (by omega)
    | done y => exact qf_pure _ _

theorem into_iter_len {T : Type} {N : Std.Usize} (a : Aeneas.Std.Array T N) (it : core.slice.iter.Iter T)
    (h : SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a = .ok it) :
    it.slice.len.val - it.i ≤ N.val := by
  unfold SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  have h' := (Result.ok_injective h).symm
  subst h'
  have hp : (a.val).length = N.val := a.property
  simp [hp]

open Lean Elab Tactic Meta in
/-- One step of decomposing `h : lhs = ok v`, chosen by the syntactic head of `lhs`: a bind is
split by `bind_eq_ok_iff'`; an `uncurry` pattern on a pair, an `if`, or a `match` on
constructors is reduced (by a definitional `change`, or by `if_pos`/`if_neg`); a `match` or
`uncurry` on a local variable case-splits that variable. -/
elab "night_post_step" h:ident : tactic => withMainContext do
  let ldecl ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars ldecl.type
  let some (_, lhs, rhs) := ty.consumeMData.eq? | throwError "post: not an equation"
  let lhs := lhs.consumeMData
  let changeTo (e : Expr) : TacticM Unit := do
    let newTy ← mkEq e rhs
    liftMetaTactic1 fun g => g.changeLocalDecl ldecl.fvarId newTy
  let casesOn (d : Expr) : TacticM Unit :=
    liftMetaTactic fun g => do
      let gs ← g.cases d.fvarId!
      return gs.toList.map (·.mvarId)
  if lhs.isAppOfArity ``Aeneas.Std.bind 4 || lhs.isAppOfArity ``Bind.bind 6 then
    evalTactic (← `(tactic| obtain ⟨_, _, $h:ident⟩ := (bind_eq_ok_iff' _ _ _).mp $h))
  else if lhs.isAppOfArity ``Aeneas.Std.uncurry 5 then
    let d := (lhs.getArg! 4).consumeMData
    if d.isFVar then casesOn d
    else if d.isAppOfArity ``Prod.mk 4 then
      changeTo ((lhs.getArg! 3).beta #[d.getArg! 2, d.getArg! 3])
    else throwError "post: uncurry"
  else if lhs.isAppOfArity ``ite 5 then
    let c ← Term.exprToSyntax (lhs.getArg! 1)
    evalTactic (← `(tactic| ((by_cases hc_post : $c) <;> first
      | replace $h:ident := (if_pos hc_post).symm.trans $h
      | replace $h:ident := (if_neg hc_post).symm.trans $h)))
  else if lhs.isAppOfArity ``dite 5 then
    let c ← Term.exprToSyntax (lhs.getArg! 1)
    evalTactic (← `(tactic| ((by_cases hc_post : $c) <;> first
      | replace $h:ident := (dif_pos hc_post).symm.trans $h
      | replace $h:ident := (dif_neg hc_post).symm.trans $h)))
  else if let some app ← matchMatcherApp? lhs then
    match ← reduceMatcher? lhs with
    | ReduceMatcherResult.reduced e => changeTo e
    | _ =>
      for d in app.discrs do
        let d := d.consumeMData
        if d.isFVar then
          casesOn d
          return
      throwError "post: match"
  else throwError "post: no step"

theorem usize_succ_measure (w : Std.Usize) (hu : w.val < 22) :
    22 - (Std.Usize.wrapping_add w 1#usize).val < 22 - w.val := by
  rw [Std.Usize.wrapping_add_val_eq]
  have hs : w.val + (1#usize).val < UScalar.size UScalarTy.Usize := by
    have : (1#usize).val = 1 := by simp
    rw [this]
    rw [UScalar.size_def]
    have hb : UScalarTy.numBits UScalarTy.Usize = System.Platform.numBits := rfl
    rw [hb]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> first | omega | (norm_num; omega)
  rw [Nat.mod_eq_of_lt hs]
  have : (1#usize).val = 1 := by simp
  omega

theorem ok_cont_inj {α β : Type} {x y : α}
    (h : (Result.ok (ControlFlow.cont x) : Result (ControlFlow α β)) = Result.ok (ControlFlow.cont y)) :
    x = y := by
  have := Result.ok_injective h
  cases this
  rfl

theorem ok_done_ne_cont {α β : Type} (x : β) (y : α) :
    (Result.ok (ControlFlow.done x) : Result (ControlFlow α β)) ≠ Result.ok (ControlFlow.cont y) := by
  intro h
  have := Result.ok_injective h
  cases this

theorem fail_ne_ok {γ : Type} (e : Error) (y : γ) : (Result.fail e : Result γ) ≠ Result.ok y := by
  intro h
  have := congrArg Result.match h
  simp at this

theorem div_ne_ok {γ : Type} (y : γ) : (Result.div : Result γ) ≠ Result.ok y := by
  intro h
  have := congrArg Result.match h
  simp at this

/-- Close the contradictory leaves of a walked `h : … = ok (cont a')` and substitute `a'` in the
remaining ones. -/
syntax "night_post_close" ident : tactic
macro_rules
  | `(tactic| night_post_close $h) => `(tactic| all_goals (first
      | exact absurd $h (ok_done_ne_cont _ _)
      | exact absurd $h (fail_ne_ok _ _)
      | exact absurd $h (div_ne_ok _)
      | (have hx_post := ok_cont_inj $h; subst hx_post)))

/-- Decompose `h : body = ok v` bind by bind and through every `match`/`if`. -/
syntax "night_post_walk" ident : tactic
macro_rules
  | `(tactic| night_post_walk $h) => `(tactic| repeat' (night_post_step $h))

end AspisE2E.PortH.Night.QueryForm
