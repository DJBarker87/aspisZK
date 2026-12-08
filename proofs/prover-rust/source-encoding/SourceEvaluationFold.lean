import SourceBase
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Authored helper; the pinned emission is only imported. -/
namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow

/-- A prefix fold with an arbitrary (possibly noncommutative) update. -/
def evaluationPrefix {A : Type} (update : Nat → A → A) (initial : A) : Nat → A
  | 0 => initial
  | n+1 => update n (evaluationPrefix update initial n)

/-- Reusable source-loop rule. The premises describe one emitted step and
its exit, rather than assuming a whole evaluation identity. -/
theorem evaluation_loop {S A : Type} (word64 : PlatformWord64)
    (body : S × Usize → Result (ControlFlow (S × Usize) S))
    (decode : S → A) (valid : S → Prop) (update : Nat → A → A)
    (initial : S) (n : Usize) (hn : n.val < 2^64) (hv : valid initial)
    (step : ∀ s i, valid s → i.val < n.val →
      ∃ out, body (s,i) = ok (.cont (out,Usize.wrapping_add i 1#usize)) ∧
        valid out ∧ decode out = update i.val (decode s))
    (finish : ∀ s i, valid s → ¬ i < n → body (s,i) = ok (.done s)) :
    ∃ out, loop body (initial,0#usize) = ok out ∧ valid out ∧
      decode out = evaluationPrefix update (decode initial) n.val := by
  let Inv : S × Usize → Prop := fun s => valid s.1 ∧ s.2.val ≤ n.val ∧
    decode s.1 = evaluationPrefix update (decode initial) s.2.val
  apply loop_total body Inv (fun s => n.val-s.2.val)
    (fun out => valid out ∧ decode out = evaluationPrefix update (decode initial) n.val)
    ?_ (initial,0#usize) ?_
  · rintro ⟨s,i⟩ ⟨hs,hi,he⟩
    dsimp only at hs hi he
    by_cases hit : i.val < n.val
    · obtain ⟨out,hbody,hvalid,hdecode⟩ := step s i hs hit
      have hnext : (Usize.wrapping_add i 1#usize).val = i.val+1 := by
        rw [Usize.wrapping_add_val_eq, show (1#usize).val = 1 from rfl]
        exact Nat.mod_eq_of_lt (by have := PlatformWord.usize_val_lt_uscalar_size n; omega)
      refine ⟨.cont (out,Usize.wrapping_add i 1#usize),hbody,?_,?_⟩
      · refine ⟨hvalid,?_,?_⟩
        · change (Usize.wrapping_add i 1#usize).val ≤ n.val
          rw [hnext]; omega
        · change decode out = evaluationPrefix update (decode initial)
            (Usize.wrapping_add i 1#usize).val
          rw [hnext,evaluationPrefix,hdecode,he]
      · change n.val-(Usize.wrapping_add i 1#usize).val < n.val-i.val
        rw [hnext]; omega
    · have hstop : ¬ i < n := by scalar_tac
      have hie : i.val = n.val := by omega
      exact ⟨.done s,finish s i hs hstop,hs,by simpa only [hie] using he⟩
  · exact ⟨hv,by change 0 ≤ n.val; omega, rfl⟩

/-- The accumulator shape shared by the evaluation inner products. -/
theorem evaluationPrefix_inner_product {A : Type} [AddCommMonoid A]
    (term : Nat → A) (initial : A) (n : Nat) :
    evaluationPrefix (fun i s => s + term i) initial n =
      initial + ∑ i ∈ Finset.range n, term i := by
  induction n with
  | zero => simp [evaluationPrefix]
  | succ n ih => rw [evaluationPrefix,ih,Finset.sum_range_succ,add_assoc]

#print axioms evaluation_loop
#print axioms evaluationPrefix_inner_product
end PVSim.SourceGuard
