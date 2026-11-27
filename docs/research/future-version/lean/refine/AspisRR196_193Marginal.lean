import AspisRR196_193Seed
import AspisRR123SeedGuessBound

/-! Round 193, item 2 (product law): for the uniform product `Fin a → A` of seed
coordinates, any function `V` of the tape that does not depend on coordinate `i`
is independent of coordinate `i`: for every `G`,
`mean_t G (V t) (t i) = mean_t mean_s G (V t) s`.
Proved from the product structure by induction on `a` (`Round102.mean_fin_succ`),
for every finite nonempty carrier. With `seed_independent_view` (the view up to
call `m` is invariant under `Function.update tape m s`) this is the statement
that call `m`'s seed is drawn fresh and uniform given the adversary's view up to
call `m`. No probability bound on any event is derived here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

theorem mean_split_coord {A α : Type} [Fintype A] [Nonempty A] :
    ∀ {a : Nat} (i : Fin a) (V : (Fin a → A) → α)
      (inv : ∀ t s, V (Function.update t i s) = V t) (G : α → A → ℚ),
      mean (fun t : Fin a → A => G (V t) (t i)) =
        mean (fun t : Fin a → A => mean (fun s : A => G (V t) s)) := by
  intro a
  induction a with
  | zero => intro i; exact Fin.elim0 i
  | succ a ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro V inv G
      have base : ∀ (s0 : A) (r : Fin a → A),
          V (Fin.cons s0 r) = V (Fin.cons (Classical.arbitrary A) r) := by
        intro s0 r
        have := inv (Fin.cons (Classical.arbitrary A) r) s0
        rw [Fin.update_cons_zero] at this
        exact this
      rw [Round102.mean_fin_succ (fun t : Fin (a+1) → A => G (V t) (t 0)),
        Round102.mean_fin_succ (fun t : Fin (a+1) → A => mean (fun s : A => G (V t) s))]
      simp only [Fin.cons_zero, base]
      rw [mean_const]
      exact mean_comm (fun s0 r => G (V (Fin.cons (Classical.arbitrary A) r)) s0) |>.trans
        (mean_congr (fun r => rfl))
    · intro V inv G
      rw [Round102.mean_fin_succ (fun t : Fin (a+1) → A => G (V t) (t j.succ)),
        Round102.mean_fin_succ (fun t : Fin (a+1) → A => mean (fun s : A => G (V t) s))]
      apply mean_congr
      intro s0
      simp only [Fin.cons_succ]
      exact ih j (fun r => V (Fin.cons s0 r))
        (fun r s => by
          show V (Fin.cons s0 (Function.update r j s)) = V (Fin.cons s0 r)
          rw [Fin.cons_update]
          exact inv _ s) G

#print axioms mean_split_coord
end AspisRR.Round196
end
