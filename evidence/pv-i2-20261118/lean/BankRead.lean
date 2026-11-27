import BankStepRead
import BankRange
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Bank-wide transport for a single physical address, from this successful loop. -/
theorem merged_loop_read pt stable late stableOut lateOut (k : Usize) isLate x
    (hk : k.val < 16384)
    (hb : late_row k = ok isLate) (hx : physicalSource pt k isLate = ok x)
    (h : merged_banks_loop { start := 0#usize, «end» := 16384#usize }
      pt stable late = ok (stableOut, lateOut)) :
    (if isLate then lateOut else stableOut)[k.val]! = x := by
  apply I1.loop_return_invariant
    (fun p => merged_banks_loop.body p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => p.2.1 = pt ∧ p.1.end.val = 16384 ∧ p.1.start.val ≤ 16384 ∧
      (k.val < p.1.start.val → (if isLate then p.2.2.2 else p.2.2.1)[k.val]! = x))
    (fun p => (if isLate then p.2 else p.1)[k.val]! = x) ?_
    ({ start := 0#usize, «end» := 16384#usize }, pt, stable, late)
    ⟨rfl, by simp, by simp, by intro hh; simp at hh⟩ (stableOut, lateOut) h
  rintro ⟨iter, pt0, st, lt⟩ ⟨hp, he, hs, hi⟩ res hh
  dsimp only at hp he hs hi
  subst pt0
  have original := hh
  unfold merged_banks_loop.body at hh
  obtain ⟨⟨o, iter1⟩, hn, hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    cases Result.ok_injective hh
    exact hi (by rw [bank_next_none iter iter1 he hs hn]; exact hk)
  | some i =>
    obtain ⟨b, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨st1, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨⟨pt1, y⟩, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨lt1, _, hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    change pt1 = pt ∧ iter1.end.val = 16384 ∧ iter1.start.val ≤ 16384 ∧
      (k.val < iter1.start.val → (if isLate then lt1 else st1)[k.val]! = x)
    obtain ⟨ei, en, ee, elt⟩ := bank_next_some iter iter1 i he hs hn
    have frame := merged_step_frame iter pt st lt iter1 i pt1 st1 lt1
      (i.val + 1) hn (by omega) original
    refine ⟨frame.1, by simpa [ee] using he, by omega, ?_⟩
    intro hpassed
    by_cases hik : i = k
    · exact (merged_step_read iter pt st lt iter1 k pt1 st1 lt1 isLate x hk
        (by simpa only [hik] using hn) hb hx original).2
    · have hne : i.val ≠ k.val := by intro heq; exact hik (UScalar.eq_of_val_eq heq)
      have f := merged_step_frame iter pt st lt iter1 i pt1 st1 lt1 k.val hn hne original
      have old := hi (by have ev := congrArg UScalar.val ei; omega)
      cases isLate <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
      · exact f.2.1.trans old
      · exact f.2.2.trans old

#print axioms merged_loop_read
end I2
