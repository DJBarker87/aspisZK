import Operations
import Remaining
namespace I1
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem list_set_preserves {α : Type} (P : α → Prop) (l : List α)
    (hl : ∀ x ∈ l, P x) (i : Nat) (x : α) (hx : P x) :
    ∀ y ∈ l.set i x, P y := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simpa using (show ∀ y ∈ x :: l, P y from by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hl y (List.mem_cons_of_mem a hy))
    | succ i =>
      intro y hy
      rcases List.mem_cons.mp hy with he | hy
      · rw [he]
        exact hl a (by simp)
      · exact ih (fun z hz => hl z (List.mem_cons_of_mem a hz)) i y hy

theorem array_set_canonical {n : Usize} (a : Array U32 n) (ha : CanonArray a)
    (i : Usize) (x : U32) (hx : CanonM x) : CanonArray (a.set i x) := by
  simpa only [CanonArray, Array.set_val_eq] using
    list_set_preserves CanonM a.val ha i.val x hx

theorem array_repeat_canonical (n : Usize) (x : U32) (hx : CanonM x) :
    CanonArray (Array.repeat n x) := by
  intro y hy
  have he : y = x := List.eq_of_mem_replicate (by simpa using hy)
  rwa [he]

/-- A counted array transformer: the step supplies only a local canonical result.
No round is unfolded, and no arithmetic expression grows with the loop count. -/
theorem canonical_array_loop (platform : PlatformWord64) {n : Usize}
    (limit : Usize) (hlimit : limit.val < 65536)
    (step : Array U32 n → Usize → Result (Array U32 n))
    (hstep : ∀ a i, CanonArray a → i.val < limit.val → step a i ⦃ CanonArray ⦄)
    (a : Array U32 n) (ha : CanonArray a) (i : Usize) (hi : i.val ≤ limit.val) :
    loop (fun (p : Array U32 n × Usize) => if p.2 < limit then do
      let a' ← step p.1 p.2
      ok (.cont (a', Usize.wrapping_add p.2 1#usize))
      else ok (.done p.1)) (a, i) ⦃ CanonArray ⦄ := by
  apply loop.spec_decr_nat (fun p => limit.val - p.2.val)
    (fun p => CanonArray p.1 ∧ p.2.val ≤ limit.val)
  · rintro ⟨a, i⟩ ⟨ha, hi⟩
    dsimp only at *
    by_cases hlt : i < limit
    · have hv : i.val < limit.val := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt, ite_true]
      apply spec_bind (hstep a i ha hv)
      intro a' ha'
      simp only [spec_ok]
      have hs := succ_val platform i (by omega)
      exact ⟨⟨ha', by omega⟩, by omega⟩
    · simp only [hlt, ite_false, spec_ok]
      exact ha
  · exact ⟨ha, hi⟩

#print axioms array_set_canonical
#print axioms array_repeat_canonical
#print axioms canonical_array_loop
end I1
